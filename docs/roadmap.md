# Roadmap for the soundness proof

The goal was a mechanized proof of VarJ's progress and subject reduction theorems (dissertation, Appendix B, Theorems 4–5), in `theories/`. It is done. `theories/` is a rewrite with de Bruijn indices and parallel substitution; it replaced the first, locally nameless development (`VarJ_*.v`, last present in commit `594931d`). This page says how each part was proved and how to work on the proofs. Read [`references.md`](references.md) for the paper lemmas and the gaps found in the paper proofs, and [`rules.md`](rules.md) for how each paper rule is encoded.

## Done

- **Progress and subject reduction** (`Soundness.v`: `progress_holds`, `subject_reduction_holds`), and type soundness over any number of steps, which follows from them (`type_soundness`). They assume only the class table `CT`.
- `CT_ok` holds for a class table with a covariant class, an invariant one and a method with a wildcard in its parameter type (`examples/box/`, checked by `make example`), so the theorems aren't vacuous.
- `theories/` is the build: `make`, `make check` and CI cover it, and the first encoding's `VarJ_*.v` files are deleted. The tutorial material (`docs/stepping-through-proofs.md`, `/walkthrough`, `QUICKSTART.md`) uses `value_new_cons` in `Syntax.v`, `inv_field` in `Inversion.v`, `vsub_trans` in `MatchFacts.v` and `all_or_step` in `Soundness.v`. `/walkthrough` also goes through the Box program (`examples/box/BoxRun.v`), and `docs/encoding.md` explains how to read the types in the proof states.
- All definitions (`Syntax.v` to `Reduction.v`), with the theorem statements in `Soundness.v`.
- Renaming and substitution preserve subtyping (`SubtypingFacts.v`: weakening, Diss Lemma 25).
- Renaming preserves well-formedness (`WellformFacts.v`) and typing (`TypingFacts.v`, TameFJ Lemma 11).
- ub refines subtyping (`UBound.v`, TameFJ Lemma 17).
- Substitution preserves well-formedness (`WellformSubst.v`, TameFJ Lemma 19).
- The class-table facts the lemmas assume follow from `CT_ok` (`ClassTableFacts.v`).
- Substitution preserves typing (`TypingSubst.v`, TameFJ Lemma 21 restated for gap 5; `typing_subst_ok` assumes only `CT_ok`). It needed the transform entry o ⊗ * = * (gap 6, deviation 8 in [`rules.md`](rules.md)).
- Lookup under subtyping (`LookupFacts.v`): subtype lifting (Diss 11–17), field lookup (`sd_ftype`, Diss 18) and method lookup (`sd_mtype`, Diss 19–20). Each assumes only `CT_ok`.
- R-Invk requires well-formed type arguments (deviation 10 in `rules.md`, for gap 8 in `references.md`).
- Match and sift (`MatchFacts.v`): transitivity of ≺: (`sd_trans`, Diss 22) and matching as a function up to equivalence (`matches_equiv`). Diss Lemma 26 is false (gap 7 in `references.md`); sift now keeps an argument only if each method type variable in it is pinned (deviation 9 in `rules.md`).
- Inversion (`Inversion.v`): typing inversion for each expression form (`inv_var`, `inv_new`, `inv_field`, `inv_invk`; TameFJ 31–33), ⊏: gives ≺: with witnesses (`se_sd`, Diss 23), and with ub refining subtyping (Diss 24) the inversion of a value's typing (`st_value`, `value_typing`; TameFJ 35).
- Closing T-Invk's output context (`Closing.v`): `close_out` sends the receiver's and arguments' opened variables to their witnesses. It is a substitution to the empty context (`smorph_close`), turns T-Invk's types into closed ones (`close_minst`, `close_arg_body`), and turns the static match into a closed one in the form `matches_equiv` takes (`close_matches`).
- Method calls on values (`InvkFacts.v`): R-Invk's reduct is well typed, with a subtype of T-Invk's closed result type (`invk_sr`), and a call on values reduces (`invk_progress`).
- Expression substitution and method bodies (`MethodBody.v`): `typing_evsubst` and `typing_evsubst_st` (TameFJ 25), `typing_narrow` (TameFJ 26), `mtype_ok` (TameFJ 28), `mbody_typing` (TameFJ 38), `mtype_mbody` (TameFJ 39), and `ftype_det`, `fields_det`, `typing_nil_ok` (TameFJ 30 for an empty output) and `field_reduct` (subject reduction's R-Field case).

The only axiom is the class table `CT`. Nothing is `Admitted`. Lemmas inside a section take the class-table facts (`super_closed` and the others) as hypotheses; supply them from `ClassTableFacts.v` (`CT_super_closed Hct` and so on, for `Hct : CT_ok`).

## What could come next

- **Review the deviations.** The theorems hold for the rules as encoded; [`rules.md`](rules.md) lists where those differ from the paper's (deviations 8–10 were needed to make the theorems true).
- **Relax pinning** so that sift infers `Y` from `List<List<Y>>`: [`relaxing-pinning.md`](relaxing-pinning.md) has the rule, what each proof needs, and the open lemma (E) that blocks progress. Decided against for now (2026-12-20): the current rule stays, with the capture-helper workaround.
- **Field writes.** Chapter 7.3 of the dissertation sketches what assignment would need (field types in contravariant positions too); see [`references.md`](references.md).
- **Tidy the proofs.** Some long proofs (in `TypingSubst.v` and `InvkFacts.v`) could be split, and several section lemmas take more hypotheses than they need because `lia` or `eauto` used them.

## How subject reduction and progress were proved

- **Subject reduction** is generalized to any output context, in the shape of `typing_subst` (`sr_res`, `sr_gen` in `Soundness.v`), and proved by induction on `step`. Each case inverts the typing (`Inversion.v`) down to the rule's own premises plus a `subsumes` for the uses of T-Subs that follow; `sr_res_subs` puts those back. The congruence cases retype the subterm at its own type (`sr_res_nil`, with T-Subs and `typing_nil_ok`) and rebuild the same rule.
- **R-Invk** (`InvkFacts.v`). `invk_wits` finds the witnesses of the receiver and each argument (`value_typing`), and `close_out` closes T-Invk's output context with them. Inside `Section Invk`, `static_*` lemmas give the closed static call: R-Invk's signature specializes the closed static one (`static_sig`, from `mtype_subst` and `sd_mtype`), each argument's runtime type is a subtype of its closed declared type (`static_arg`), and the closed type arguments are within the closed bounds (`static_bnd`). `tms_equiv` (from `matches_equiv`) makes R-Invk's inferred type arguments equivalent to the closed static ones, and `dyn_*` lemmas carry everything to R-Invk's signature through `sig_sub` and lifting with equivalent arguments (`equiv_lift`). `invk_reduct` then types the body with `mbody_typing`, instantiates it with `typing_subst_ok` and substitutes the values with `typing_evsubst_st`.
- **Progress** is by induction on the typing (`progress_gen`). R-Field: the runtime class's fields include the static class's (`sd_fields`, with `ftype_subst` for the witnesses). R-Invk (`invk_progress`) has to choose type arguments that are well formed (deviation 10): an explicit one as given, and an inferred one from the argument that pins it (`static_pin`, `infer_wit`). Its runtime class reaches the pinning class at well-formed arguments (`sd_wit`, by `ok_super` along the superclass chain), and at an invariant parameter ≺: forces each to be equivalent to the closed static type argument. Sift's choice and pinning carry over to the runtime signature because `sig_sub` relates the declared types through substitutions that fix the method's variables (`keep_subst`, `pinned_subst_up`; `dyn_match1`), and match's ≺: premise comes from `dyn_arg` and `st_value` (`dyn_match3`).

## How inversion and method bodies were proved

- **Inversion** peels off T-Subs: `subsumes G Ds0 T0 Ds T` says a derivation ending in type `T0` and output `Ds0` gives `T` and `Ds` after the uses of T-Subs that follow it; two uses compose (`subsumes_subs`) by weakening the second's subtyping past `Ds0` (`rmorph_app`).
- **⊏: gives ≺:** (`se_sd`) is by induction on ⊏:, for an opened left-hand side ∃Δ₁.N₁: it finds witnesses W̄ (in Δ₁'s scope) for the right-hand group with N₁ ≺: [W̄/Δ₂]N₂ or equal (`sdq`: SE-Refl doesn't check arities, so ≺: may not hold). SE-SD and SE-Refl use the group's own variables (`idws`); SE-Pack its witnesses; SE-Tran composes, substituting the second derivation's witnesses by the first's (`smorph_pack`, `pack_pack`) and using `sd_trans`.
- **A value's typing** (`value_typing`): T-New and T-Subs give ∃∅.C<T̄> <: T; ub refining subtyping (`ubound_st`) makes it ⊏:, and `se_sd` with an empty Δ₁ gives the witnesses. In the empty context, nothing but ⊥ and ∃∅.X is a subtype of ∃∅.X (`st_nil_var`), so T is existential.
- **Expression substitution** keeps the exact type and output: a variable is replaced by an expression of the variable's own type (T-Subs raises a value's type first). Narrowing is proved directly, by the same induction.
- **Method bodies** (`mbody_typing`): MB-Class instantiates W-Meth's typing of the body with `typing_subst_ok` and the substitution `up |Dm| (inst T̄)` (`wfs_inst`, `self_ok`, `subst_self`); MB-Super narrows `this` from the superclass to the class (`sd_super_inst`, which uses the acyclic class table).
- **Closing** (`Closing.v`): `close_out` agrees with `pack Wsᵢ 0` on each argument's placed scope and with `pack Ws 0` on the receiver's (`close_arg`, `close_rcv`), so it commutes with placing types; `close_minst` shows that closing T-Invk's instantiation is instantiating the closed signature with the closed type arguments. In `close_matches`, a kept pair whose declared type is a type variable can't match an argument of class type, so each kept type is existential and `cons_n_up` moves the witnesses across.

## How Lemma 21 was proved

For reference when a later proof meets T-Invk's output context. The substitution τ on the old output's scope is `otau` in `TypingSubst.v`: an argument group's variable goes to the same variable of the argument's new group (`amap`), and a variable of the receiver's scope goes to `up |D| σ` of it, moved past the new argument groups. Its facts:

- `subst_place_arg`, `minst_subst`: τ commutes with placing an argument's types and with T-Invk's `minst`, so the new result type is exactly τ of the old one.
- `arg_sub`: an argument's new body is τ of its old body, except when the argument had type ∃∅.y and `σ y` is ∃Δ.N; then SE-Pack packs Δ's opened variables back.
- `smorph_otau`: τ keeps variables within their bounds, through `lookup_out_arg` and `lookup_out_ge` (lookup in `out_ctx D Tas ++ G`).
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

- Compile natively, from the repository's root. Rocq 9.2 is in the opam switch `rocq-9.2` (rocq-core 9.2.0 and rocq-stdlib 9.1.0, the versions pinned in the `rocq/rocq-prover:9.2` image); load it with `eval $(opam env --switch=rocq-9.2 --set-switch)`, then run `make` (or `make check`).

  A clean build takes about ten seconds. `rocq compile -Q theories VarJ -w -register-all theories/File.v` checks one file whose dependencies are built. To see the goals at line N of a file, copy its first N lines to a scratch file in `theories/`, append `Show. Abort.` (and `End` for each open section), and compile it; or run `scripts/proof-states.sh theories/File.v LEMMA` for every state of a proof. Without the opam switch, the same commands work in Docker (`docker run --rm --platform linux/amd64 -v "$PWD":/w -w /w rocq/rocq-prover:9.2 sh -c '…'`), but it runs emulated on Apple Silicon and is much slower.
- `make check` runs `Print Assumptions` on every lemma. Only `CT` may appear.
- **A hidden implicit-type mismatch.** A range is `rng = list entry` with `entry = bnd * bnd`, and Rocq sometimes elaborates the same `length D` with type argument `entry` in one place and `bnd * bnd` in another. They print the same, but `lia`, `rewrite`, `replace`, `set` and `congruence` treat them as different. When one of those fails for no visible reason:
  - run `unfold rng, entry, bnd in *` before `lia` or `congruence`;
  - use `apply` or `exact`, which compare up to conversion, instead of `rewrite`;
  - state the index through a lemma's own terms, for example `replace x with (length D + (x - length D)) in H by lia` followed by `rewrite lookup_there in H`, rather than `lookup_ge` with a side condition.
  - a `destruct` or `match` can miss the hypothesis's copy of a term, for the same reason; capture the implicit argument too, as in `match type of H with context [@nth_error ?A ?L j] => destruct (@nth_error A L j) ... end`.
- Lemmas inside a `Section` with hypotheses (`Hsc` and the other class-table facts) take those hypotheses as their first arguments afterwards, but only the ones the proof actually used. If an application fails with "expected type super_closed", add or drop that argument.
- `cbn` with no list of constants unfolds `x <? n` into a `match`, which `ltb_split` no longer sees; give `cbn` the constants to unfold, such as `cbn [option_map]`. `cbn [grp_len grp]` doesn't reduce `grp_len (TEx D C Ts)`; use `change (grp_len (TEx D C Ts)) with (length D)`. `cbn [skipn] in *` also rewrites induction hypotheses, and reduces `skipn` further than wanted; use `change (skipn (S (S i)) (T :: Ts)) with (skipn (S i) Ts)`.
- A section's `Let` is a constant that lemmas from outside the section don't match until it's unfolded. For shorthand that must match other lemmas syntactically, use `Local Abbreviation` (as in `Section Invk` of `InvkFacts.v`, and in `Closing.v` and `Section Tau` of `TypingSubst.v`). An abbreviation is already expanded, so don't `unfold` it: `unfold τ` would unfold the head of its expansion instead (`otau`, or `map` for `Tas'`).
- `rewrite !(lemma _ f)` fixes the lemma's remaining arguments at the first rewrite; to rewrite two instances, give each one explicitly.
- Write nested premises so Rocq's induction principle sees them: a premise like `exists U, ftype ... /\ typing ...` gets no induction hypothesis, so name the list instead (as T-New does) and put each judgment in its own `forall ... ->` premise.
- `repeat split` also splits definitions that unfold to conjunctions, such as `smorph` and `matches`. Split only as far as you mean to, or build the conjunction with `conj`.
- `class_ok` and `method_ok` are records. Prove one with `constructor` and a bullet per premise, as `examples/box/BoxOk.v` does; use one through its fields (`class_fields_mono (CT_class_ok Hct C cd HC)`, `meth_override (CT_method_ok Hct C cd m md HC Hin)`). Their parameters are implicit in the fields. For a mutual lemma, use its per-part corollaries (`st_subst`, `ok_rng_ren`, ...) rather than projecting the conjunction.
- Inside a section, `lia`, `auto` and `eauto` can use any section hypothesis in scope, which then becomes an argument of the lemma even if its statement doesn't mention it (in `InvkFacts.v`, `choose_tms` takes `HlT'` this way). Check the arguments with `About`. Calling such a lemma with `eapply ...; eauto` can unify its section variables wrongly when two sets of hypotheses have the same shape (the static and the runtime signature, for example); pass the arguments explicitly then.
