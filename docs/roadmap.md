# Roadmap for the soundness proof

The goal is a mechanized proof of VarJ's progress and subject reduction theorems (dissertation, Appendix B, Theorems 4–5), in `theories/`. That folder is a rewrite: it uses de Bruijn indices with parallel substitution and replaces the old locally nameless development in the repository root, which will be deleted once `theories/` covers it. This page says what's done, what's next, and how to work on it. Read [`references.md`](references.md) for the paper lemmas and the gaps found so far, and [`rules.md`](rules.md) for how each paper rule is encoded.

## Done

- All definitions (`Syntax.v` to `Reduction.v`), with the theorem statements in `Soundness.v`.
- Renaming and substitution preserve subtyping (`SubtypingFacts.v`: weakening, Diss Lemma 25).
- Renaming preserves well-formedness (`WellformFacts.v`) and typing (`TypingFacts.v`, TameFJ Lemma 11).
- ub refines subtyping (`UBound.v`, TameFJ Lemma 17).
- Substitution preserves well-formedness (`WellformSubst.v`, TameFJ Lemma 19).
- The class-table facts the lemmas assume follow from `CT_ok` (`ClassTableFacts.v`).
- Substitution preserves typing (`TypingSubst.v`, TameFJ Lemma 21 restated for gap 5; `typing_subst_ok` assumes only `CT_ok`). It needed the transform entry o ⊗ * = * (gap 6, deviation 8 in [`rules.md`](rules.md)).
- Lookup under subtyping (`LookupFacts.v`): subtype lifting (Diss 11–17), field lookup (`sd_ftype`, Diss 18) and method lookup (`sd_mtype`, Diss 19–20). Each assumes only `CT_ok`.
- Match and sift (`MatchFacts.v`): transitivity of ≺: (`sd_trans`, Diss 22) and matching as a function up to equivalence (`matches_equiv`). Diss Lemma 26 is false (gap 7 in `references.md`); sift now keeps an argument only if each method type variable in it is pinned (deviation 9 in `rules.md`).

The only axiom is the class table `CT`. Nothing is `Admitted`; a statement that isn't proved yet is a `Definition` of a `Prop`. Lemmas inside a section take the class-table facts (`super_closed` and the others) as hypotheses; supply them from `ClassTableFacts.v` (`CT_super_closed Hct` and so on, for `Hct : CT_ok`).

## Next steps, in order

1. **Inversion, expression substitution, method bodies** (TameFJ 25–26, 31–33, 38–40). In particular, inverting a value's typing: from ∃∅.C<T̄> <: ∃Δ.N, find witnesses Ū for Δ within its bounds with C<T̄> ≺: [Ū/Δ]N (Diss 23–24, TameFJ 35). Subject reduction's R-Invk case uses them to close T-Invk's output context with a substitution ρ, so that the static match becomes a closed one that `matches_equiv` can compare with R-Invk's.
2. **Subject reduction and progress**, replacing the `Definition`s in `Soundness.v` with theorems. Subject reduction's R-Invk case instantiates the method body's class and method variables with `typing_subst_ok`, for a body typed with an empty output context, so the result type is exactly the substituted one. `matches_equiv` gives R-Invk's inferred type arguments equivalent to the static ones (after ρ); explicit ones are equal. Lifting with variance o (`lift_ok`) then makes the result types equivalent.
3. **Build and clean-up.** Add `theories/` to the top-level build, `make check` and CI, then delete the old `VarJ_*.v` files and update `README.md`, `QUICKSTART.md`, `CLAUDE.md`, the `/walkthrough` skill and `docs/stepping-through-proofs.md`, which all describe the old files.

## How Lemma 21 was proved

For reference when a later proof meets T-Invk's output context. The substitution τ on the old output's scope is `otau` in `TypingSubst.v`: an argument group's variable goes to the same variable of the argument's new group (`amap`), and a variable of the receiver's scope goes to `up |D| σ` of it, moved past the new argument groups. Its facts:

- `subst_place_arg`, `minst_subst`: τ commutes with placing an argument's types and with T-Invk's `minst`, so the new result type is exactly τ of the old one.
- `arg_sub`: an argument's new body is τ of its old body, except when the argument had type ∃∅.y and `σ y` is ∃Δ.N; then SE-Pack packs Δ's opened variables back.
- `smorph_otau`: τ keeps variables within their bounds, through `lookup_out_arg` and `lookup_out_ge` (lookup in `out D Tas ++ G`).
- `ok_pg_subst`: the new output context is well formed, one argument group at a time.
- `matches_subst`: sift keeps the same pairs (`keep_subst`), and match's ≺: premise moves across, by SD-X or SD-Var's reflexivity for an argument of type ∃∅.y.

## How lookup under subtyping was proved

- The dissertation lifts one variable at a time (Lemma 16) and composes (Lemma 17). With parallel substitution, one induction lifts all variables at once: `lifts t` says that if `σ x` and `σ' x` are related by var(X; t) for every `x`, then `subst σ t <: subst σ' t`. `lift_ok` proves it for every well-formed type, by induction on `ok_t` (which also gives the arities SD-Var needs). An existential ∃Δ.N goes in two steps, as in the dissertation's case Var-T: SE-Pack with the identity widens Δσ to Δσ', then SE-SD with SD-Var relates the arguments. `lifts_w` is Lemma 15.
- `lift_inst`, `lift_ninst` and `up_inst_vsub` instantiate the lifting for a class's parameters, under a method's group if there is one; W-Cls's and W-Meth's `mono` premises give the hypothesis.
- No field shadowing (`CT_ok`'s `NoDup`) handles SD-Super in `sd_ftype`: a field the subclass declares can't also be one of the superclass's.
- `sig_sub G s' s` is Lemma 20's conclusions, in the context of the superclass signature's group. Lemma 19 is the case of `sd_mtype` where the subclass declares the method: override gives the superclass's signature, and `mtype_subst`, `mtype_det` and `mtype_exists_args` move it across the substitution.

## How match and sift were handled

- `sd_trans` (Diss 22): induction on the first derivation. SD-Var then anything uses subtype lifting (`sd_vargs_trans`), and SD-Super into the same class is ruled out by the acyclic class table (`sd_super_rt`, `Acc_clos_trans`).
- `keep` and `pinned` (deviation 9): `keep_ren` and `keep_fixes` show that renaming and substitutions that fix the method's variables keep sift's choice.
- `sd_common`: two ≺: derivations from the same class type to the same class go up the same superclass chain and meet at the same arguments W̄. `pin_equiv`: a pinned Y is instantiated with types equivalent to the same W, through variance o. `matches_equiv` puts these together, with `sdr_trans` for an argument that is a ≺: subtype, and `sig_sub`'s last clause (each pair of declared argument types is one type seen through two instantiations) for the two signatures.

## Working on the proofs

- Compile natively, from `theories/`. Rocq 9.2 is in the opam switch `rocq-9.2` (rocq-core 9.2.0 and rocq-stdlib 9.1.0, the versions pinned in the `rocq/rocq-prover:9.2` image); load it with `eval $(opam env --switch=rocq-9.2 --set-switch)`. Then:

      rocq makefile -f _CoqProject -o Makefile.rocq && make -f Makefile.rocq

  A clean build of `theories/` takes a few seconds. `rocq compile -Q . VarJ -w -register-all File.v` checks one file whose dependencies are built. To see the goals at line N of a file, copy its first N lines to a scratch file in `theories/`, append `Show. Abort.` (and `End` for each open section), and compile it. Without the opam switch, the same commands work in Docker (`docker run --rm --platform linux/amd64 -v "$PWD":/w -w /w rocq/rocq-prover:9.2 sh -c '…'`), but it runs emulated on Apple Silicon and is much slower.
- Check assumptions with `Print Assumptions` on the main lemmas. Only `CT` should appear.
- **A hidden implicit-type mismatch.** A range is `rng = list entry` with `entry = bnd * bnd`, and Rocq sometimes elaborates the same `length D` with type argument `entry` in one place and `bnd * bnd` in another. They print the same, but `lia`, `rewrite`, `replace`, `set` and `congruence` treat them as different. When one of those fails for no visible reason:
  - run `unfold rng, entry, bnd in *` before `lia` or `congruence`;
  - use `apply` or `exact`, which compare up to conversion, instead of `rewrite`;
  - state the index through a lemma's own terms, for example `replace x with (length D + (x - length D)) in H by lia` followed by `rewrite lookup_there in H`, rather than `lookup_ge` with a side condition.
- Lemmas inside a `Section` with hypotheses (`Hsc` and the other class-table facts) take those hypotheses as their first arguments afterwards, but only the ones the proof actually used. If an application fails with "expected type super_closed", add or drop that argument.
  - a `destruct` or `match` can miss the hypothesis's copy of a term, for the same reason; capture the implicit argument too, as in `match type of H with context [@nth_error ?A ?L j] => destruct (@nth_error A L j) ... end`.
- `cbn` with no list of constants unfolds `x <? n` into a `match`, which `ltb_split` no longer sees; give `cbn` the constants to unfold, such as `cbn [option_map]`. `cbn [glen grp]` doesn't reduce `glen (TEx D C Ts)`; use `change (glen (TEx D C Ts)) with (length D)`. `cbn [skipn] in *` also rewrites induction hypotheses, and reduces `skipn` further than wanted; use `change (skipn (S (S i)) (T :: Ts)) with (skipn (S i) Ts)`.
- A section's `Let` is a constant that lemmas from outside the section don't match until it's unfolded. For shorthand that must match other lemmas syntactically, use `Local Abbreviation` (as in `Section Invk` of `TypingSubst.v`).
- `rewrite !(lemma _ f)` fixes the lemma's remaining arguments at the first rewrite; to rewrite two instances, give each one explicitly.
- Write nested premises so Rocq's induction principle sees them: a premise like `exists U, ftype ... /\ typing ...` gets no induction hypothesis, so name the list instead (as T-New does) and put each judgment in its own `forall ... ->` premise.
- `repeat split` also splits definitions that unfold to conjunctions, such as `smorph`. Split only as far as you mean to.
- Commit and push only when the user asks.
