# Roadmap for the soundness proof

The goal is a mechanized proof of VarJ's progress and subject reduction theorems (dissertation, Appendix B, Theorems 4–5), in `theories/`. That folder is a rewrite: it uses de Bruijn indices with parallel substitution and replaces the old locally nameless development in the repository root, which will be deleted once `theories/` covers it. This page says what's done, what's next, and how to work on it. Read [`references.md`](references.md) for the paper lemmas and the gaps found so far, and [`rules.md`](rules.md) for how each paper rule is encoded.

## Done

- All definitions (`Syntax.v` to `Reduction.v`), with the theorem statements in `Soundness.v`.
- Renaming and substitution preserve subtyping (`SubtypingFacts.v`: weakening, Diss Lemma 25).
- Renaming preserves well-formedness (`WellformFacts.v`) and typing (`TypingFacts.v`, TameFJ Lemma 11).
- ub refines subtyping (`UBound.v`, TameFJ Lemma 17).
- Substitution preserves well-formedness (`WellformSubst.v`, TameFJ Lemma 19).
- The restated typing substitution lemma is stated, not proved (`TypingSubst.v`, gap 5).

The only axiom is the class table `CT`. Nothing is `Admitted`; a statement that isn't proved yet is a `Definition` of a `Prop`.

## Next steps, in order

1. **Substitution preserves typing** (`typing_subst` in `TypingSubst.v`, TameFJ Lemma 21 restated). Plan below.
2. **The class-table facts from `CT_ok`.** The lemmas so far take `super_closed`, `params_closed`, `fields_closed` and `methods_closed` as hypotheses. Prove each from `CT_ok`, starting with a lemma that `ok_t G T` implies `closed_at (size G) T`.
3. **Lookup under subtyping**: field lookup (Diss Lemma 18, with the case plan in `references.md` under Chapter 7) and method lookup (Diss Lemma 20), using subtype lifting (Diss 15–17) and the variance algebra (Diss 11–14).
4. **Match and sift** (Diss Lemmas 26–29, TameFJ 2–4, 29): the type arguments that match computes at run time are the ones the typing derivation chose, up to the variables it opened.
5. **Inversion, expression substitution, method bodies** (TameFJ 25–26, 31–33, 38–40).
6. **Subject reduction and progress**, replacing the `Definition`s in `Soundness.v` with theorems.
7. **Build and clean-up.** Add `theories/` to the top-level build, `make check` and CI, then delete the old `VarJ_*.v` files and update `README.md`, `QUICKSTART.md`, `CLAUDE.md`, the `/walkthrough` skill and `docs/stepping-through-proofs.md`, which all describe the old files.

## Plan for Lemma 21

Statement: if `typing G Γ e T Ds` and `σ` is a well-formed substitution from `G` to `G'` (`wfs` in `WellformSubst.v` gives the conditions), then `etsubst σ e` types to some `T'` with output `Ds'`, and a substitution `τ` from `Ds ++ G` to `Ds' ++ G'` agrees with `σ` on `G`, keeps variables within their bounds, and gives `T' <: τ T`. If `Ds = []`, then `Ds' = []` and `T' = subst σ T`.

Prove it by induction on the typing derivation. Each case needs Lemma 19 for its well-formedness premises.

- **T-Var, T-New:** output stays empty and the type is exactly `subst σ T`. T-New uses `ftype` under substitution, the analog of `ftype_ren`.
- **T-Field:** the receiver's group `D` becomes `map (esubst (up |D| σ)) D`; τ is `up |D| σ`.
- **T-Subs:** from the IH's `τ`, `sub_subst` moves the subtyping premise across, and transitivity with `T' <: τ U` gives the new premise. The output becomes empty again, so the result is exactly `subst σ T`.
- **T-Invk:** the hard case.
  - Each argument is typed with an empty output, so by the IH its new type is exactly `subst σ Ti`. If `Ti` is `TVar x` and `σ x` is an existential `∃Δ'.N`, the argument gains the group `Δ'`, so the new output `out D' Tas'` has more variables than the old one.
  - Build `τ`:
    - receiver-group and argument-group variables go to their new positions, found by a function that walks `Tas` and `Tas'` together;
    - a variable `x` of `G` goes to `ren (shift (osize D' Tas')) (σ x)`.
  - Choose the new method type arguments `Tms' = map (subst τ) Tms`, and prove the analogue of `ren_minst`: `subst τ (minst D Tas Tms i) = minst D' Tas' Tms' (up |Tms| (up |D| σ) i)`.
  - Argument subtyping: for an argument that was `TVar x` and became `∃Δ'.N`, the new body `N` (placed) is a subtype of `τ` of the old body by SE-Pack, packing `Δ'`'s opened variables back. Otherwise the new body equals `τ` of the old one.
  - Sift selects the same arguments: substitution by `up |Dm| ...` changes neither the occurrence nor the variance of the method's own variables. This is the substitution analogue of `var_occurs_ren`; it also needs "a variable that doesn't occur has variance *".
  - Match, first two premises: like `matches_ren`.
  - Match, third premise: if the argument body `R` is a class type, `sub_subst` in the empty context carries `R ≺: ...` across. If `R` is a variable, it is a variable of `G`, because argument types live in `G`. The declared argument type is then a receiver-scope variable, never one of the method's own: sift drops an argument whose declared type is a bare method variable, since that variable is covariant there. After substitution, either both sides are the same variable (SD-X) or both are the class type `N`. In the second case, instantiate `Δ'` with its placed opened variables and use reflexivity of ≺: (SD-Var, which needs the arity from `σ x`'s well-formedness).
  - The result type is exactly `subst τ` of the old one, so its subtyping premise is reflexivity.
- `smorph` for `τ` needs `lookup` in `out D' Tas'` expressed through `lookup` in `out D Tas`, the substitution analogue of `gren_out` and `rmorph_groups`.

## Working on the proofs

- Rocq isn't installed on the host. Compile with Docker, from `theories/`:

      docker run --rm --platform linux/amd64 -v "$PWD":/w -w /w rocq/rocq-prover:9.2 \
        sh -c 'rocq makefile -f _CoqProject -o Makefile.rocq && make -f Makefile.rocq'

  To see the goals at line N of a file, run its first N lines followed by `Show.` through `rocq repl -Q . VarJ` in the same image.
- Check assumptions with `Print Assumptions` on the main lemmas. Only `CT` should appear.
- **A hidden implicit-type mismatch.** A range is `rng = list entry` with `entry = bnd * bnd`, and Rocq sometimes elaborates the same `length D` with type argument `entry` in one place and `bnd * bnd` in another. They print the same, but `lia`, `rewrite`, `replace`, `set` and `congruence` treat them as different. When one of those fails for no visible reason:
  - run `unfold rng, entry, bnd in *` before `lia` or `congruence`;
  - use `apply` or `exact`, which compare up to conversion, instead of `rewrite`;
  - state the index through a lemma's own terms, for example `replace x with (length D + (x - length D)) in H by lia` followed by `rewrite lookup_there in H`, rather than `lookup_ge` with a side condition.
- Lemmas inside a `Section` with hypotheses (`Hsc` and the other class-table facts) take those hypotheses as their first arguments afterwards, but only the ones the proof actually used. If an application fails with "expected type super_closed", add or drop that argument.
- Write nested premises so Rocq's induction principle sees them: a premise like `exists U, ftype ... /\ typing ...` gets no induction hypothesis, so name the list instead (as T-New does) and put each judgment in its own `forall ... ->` premise.
- `repeat split` also splits definitions that unfold to conjunctions, such as `smorph`. Split only as far as you mean to.
- Commit and push only when the user asks.
