# References for the soundness proof

The goal of this mechanization is to prove VarJ's **progress** and **subject reduction** theorems. No published proof covers VarJ on its own. Two hand proofs together do:

1. **TameFJ's soundness proof.** VarJ extends TameFJ, and most of the proof carries over.
2. **Appendix B of the dissertation**, which proves VarJ's soundness. It covers what TameFJ lacks, mainly reasoning about definition-site variance, and otherwise points back to TameFJ.

Both extend Featherweight Java and its generic version FGJ, whose short proofs show the overall shape (see [FJ] below). This page lists the sources and maps the TameFJ and dissertation lemmas to this repository. Run `scripts/fetch-references.sh` to download the PDFs into `references/`. That folder is in `.gitignore`: the PDFs aren't ours to redistribute, so they stay out of the repository.

## The sources

**[TameFJ]** Nicholas Cameron, Sophia Drossopoulou, and Erik Ernst. *A Model for Java with Wildcards.* ECOOP 2008, LNCS 5142. The full version, with the proofs, is 79 pages:
- <https://ncameron.org/papers/cameron_ecoop08_full.pdf>
- Archived copy: <https://web.archive.org/web/20260213042056/https://www.ncameron.org/papers/cameron_ecoop08_full.pdf>
- Appendix A, "Proofs in Detail", runs from p. 25 to p. 79. The printed page numbers match the PDF's.

**[Diss]** John G. Altidor. *Subtyping with Generics: A Unified Approach.* PhD dissertation, University of Massachusetts Amherst, 2014.
- <https://jgaltidor.github.io/dissertation.pdf>
- Archived copy: <https://web.archive.org/web/20251101204640/http://jgaltidor.github.io/dissertation.pdf>
- Appendix B, "Proof of VarJ Soundness", runs from p. 178 to p. 210. **Printed page = PDF page − 15**, so p. 178 is PDF page 193.
- Chapter 7, "Variance Soundness" (pp. 85–94), explains why the variance reasoning is sound and walks through the variance cases of Lemma 18. See [Dissertation, Chapter 7](#dissertation-chapter-7-variance-soundness) below. Its LaTeX source is `variance_soundness.tex`.
- The LaTeX source is in the author's private `dissertation` repository. If you have it checked out next to this one, Appendix B is `../dissertation/varj_proof.tex`, and the `\label` names given below find each lemma in it.

**[FJ]** Atsushi Igarashi, Benjamin C. Pierce, and Philip Wadler. *Featherweight Java: A Minimal Core Calculus for Java and GJ.* ACM TOPLAS 23(3), 2001.
- <https://www.cis.upenn.edu/~bcpierce/papers/fj-toplas.pdf>
- Archived copy: <https://web.archive.org/web/20251101200300/https://www.cis.upenn.edu/~bcpierce/papers/fj-toplas.pdf>
- Page numbers below are the PDF's (55 pages), not the journal's.
- Appendix A.2 (PDF pp. 33–41) proves FGJ's subject reduction. TameFJ follows the same structure, so it's the shortest overview of the plan:
  - weakening (A.2.1)
  - type substitution preserves subtyping, well-formedness and typing (A.2.5, A.2.6, A.2.10)
  - field and method lookup under subtyping (A.2.8, A.2.9)
  - term substitution (A.2.11)
  - method bodies are well typed (A.2.12)
- Progress is Theorem 3.4.2 (p. 20), proved "similar to" FJ's Theorem 2.4.2.

The paper that defines VarJ is Altidor, Reichenbach and Smaragdakis, [*Java Wildcards Meet Definition-Site Variance*](https://doi.org/10.1007/978-3-642-31057-7_23), ECOOP 2012 (see `CITATION.cff`). It states the main lemmas but not their proofs. The dissertation's VarJ chapter is the expanded version of that paper.

## Notation: paper to Rocq

[`rules.md`](rules.md) pairs each of VarJ's rules with its definition in `theories/` and lists every deviation. The main correspondences, with TameFJ's notation where it differs from VarJ's (TameFJ's appendix uses its own names, so its lemmas mention ⊏⊏: and XS-Env where the dissertation would write ≺: and SE-Pack):

| TameFJ | VarJ (dissertation) | Meaning | Rocq (`theories/`) |
|---|---|---|---|
| X, ∃Δ.N | same | type variable, existential type | `TVar x` (a de Bruijn index), `TEx D C Ts` (binds the group `D` at once) (`Syntax.v`) |
| ⊥, ⋆ | same | the bottom bound; the marker for an inferred type argument | `None` (bounds are `option typ`, so a type T used as a bound is `Some T`), `PInfer` |
| X→[B_l B_u] | X→[B_L-B_U] | a range entry; TameFJ's class and method parameters have lower bound ⊥, VarJ's may have any | `(l, u)`, an entry of a range `rng` |
| Δ | same | type-variable context, with bounds | `ctx`, a list of groups (ranges `rng`), innermost first (`Subtyping.v`) |
| Γ | same | expression-variable context | `list typ`; variables are positions, and in a method body `this` is last |
| Δ; Γ ⊢ e : T \| Δ' | same | typing, which also outputs the opened existential variables Δ' | `typing G Γ e T Ds` (`Typing.v`); T lives in the scope `Ds ++ G` |
| ⊢ R ⊏⊏: R' (subclassing; SC-Sub-Class, SC-Reflex, SC-Trans), no context | Δ ⊢ R ≺: R' (definition-site subtyping; SD-Super, SD-Var, SD-X); transitivity is a lemma (Diss Lemma 22), not a rule | subclassing, plus variance in VarJ | `sd` (`SD_Super`, `SD_Var`), and `sdr` for R ::= N \| X (deviation 3) |
| — | Δ ⊢ v(T, T') | T and T' related as variance v allows | `vsub G v T T'` |
| Δ ⊢ B ⊏: B' (extended subclassing; XS-Sub-Class, XS-Bottom, XS-Reflex, XS-Trans, XS-Env) | Δ ⊢ B ⊏: B' (existential subtyping; SE-SD, SE-Bot, SE-Refl, SE-Tran, SE-Pack) | XS-Env and SE-Pack pack witnesses into an existential type | `se` (`SE_SD`, `SE_Bot`, `SE_Refl`, `SE_Tran`, `SE_Pack`) |
| Δ ⊢ B <: B' (S-SC, S-Trans, S-Bound) | Δ ⊢ B <: B' (ST-SE, ST-Tran, ST-Lbound, ST-Ubound: S-Bound split in two) | full subtyping | `st` (on bounds `option typ`) |
| — | +, −, *, o | covariant, contravariant, bivariant, invariant | `Co`, `Contra`, `Bi`, `Inv` (`Variance.v`) |
| — | var(X; B), v ≤ w, v ⊗ w, v ⊓ w, ¬v, mono(v̄X̄; φ) | variance of X in B, and the operators | `var_t`, `var_b`, `var_rng`, `vle`, `transform` (deviation 8), `meet`, `neg`, `mono_t`, `mono_n`, `mono_rng` |
| uBound_Δ(B) | ubound_Δ(B) | non-variable upper bound | `ubound` (`Wellform.v`; deviation 2) |
| F-Var, F-Bottom, F-Object, F-Star, F-Class, F-Exist | W-X, W-B, W-Obj, W-I, W-N, W-T | Δ ⊢ T ok | `ok_t`, `ok_n`, `ok_b`, `ok_p` (`Wellform.v`) |
| F-Env-Empty, F-Env (for Δ) | W-Rng-empty, W-Rng | Δ ⊢ Δ' ok | `ok_rng` (deviation 1), `ok_ctx` for an output context |
| — | W-Env-Empty, W-Env (for Γ; TameFJ's F-Env is for Δ) | Δ ⊢ Γ ok | `ok_env` |
| fType, mType, mBody, fields | same | lookup | `ftype`, `mtype`, `mbody`, `fields` (`Lookup.v`): relations, so "undefined" means "no derivation" |
| T-Method, T-Override, T-OverrideUndef, T-Class | W-Meth, Over-Def, Over-Undef, W-Cls | method and class typing | `method_ok`, `override`, `class_ok`; `CT_ok` for the whole table (deviation 4) |
| sift drops a pair whose U is ∃∅.X with X ∈ Ȳ | sift keeps a pair whose Ȳ in U are invariant | which arguments match infers from | `sift`, `keep`, `pinned` (deviation 9) |
| match | same, with ≺: in place of ⊏⊏: | wildcard capture | `matches` (`Typing.v`; deviation 6) |
| [T/X] | same | substitution | `subst σ`, with `inst`, `pack`, `cons_n` building σ, and `up n σ` lifting it under a group of `n` variables (`Syntax.v`) |
| e ↦ e' | same | reduction | `step` (`Reduction.v`; deviations 7 and 10) |

Some things look different only because of the encoding:

- **Indices shift under binders.** Under an existential's group `D`, the variable that is index `x` outside is index `x + length D`. T-Subs's `ren (shift (size Ds)) T` moves a type from the scope `G` into `Ds ++ G`.
- **Judgments over lists are indexed by position.** A premise "Δ ⊢ T̄ ok" is written `forall i T, nth_error Ts i = Some T -> ok_t G T`, and the lengths of related lists are stated separately (deviation 5). The next section covers the rest of the over-bar notation.
- **Freshness conditions** such as X ∉ dom(Δ) don't appear: they hold automatically with de Bruijn indices.

### Sequences: the over-bar notation

Both papers write a sequence with a bar: T̄ is T₁, …, Tₙ, and a judgment or operation on barred things applies to each element. In Rocq a sequence is a list, and elements are matched by position, so the paper's implicit "for each i" and "of the same length" become explicit.

| Paper | Rocq |
|---|---|
| T̄, Ū, ē, v̄, P̄ | a list, whose name ends in `s`: `Ts`, `Us`, `es`, `vs`, `Ps` |
| Δ ⊢ T̄ ok (a judgment on each element) | `forall i T, nth_error Ts i = Some T -> ok_t G T`, one premise indexed by position; `nth_error Ts i = Some T` says T is element i of `Ts`, counting from 0 |
| Δ ⊢ T̄ <: Ū (a relation between two sequences, element by element) | `forall i T U, nth_error Ts i = Some T -> nth_error Us i = Some U -> st G (Some T) (Some U)`, plus a premise `length Ts = length Us` (deviation 5) |
| X̄→[B̄_L-B̄_U] (a range) | `rng`, a list of `entry` = (lower bound, upper bound); the names X̄ aren't stored, since a variable is its position (a de Bruijn index) |
| v̄X̄→[B̄_L-B̄_U] (a class's parameters) | `cparams : list (variance * entry)`; `VT C` takes out the variances v̄ and `crng` the range |
| T̄ f̄ (fields), M̄ (methods) | association lists `list (fname * typ)` and `list (mname * mdef)`, searched by name with `find` |
| [T̄/X̄] (substituting a sequence for a group of variables) | `inst Ts` or `cons_n Ts σ`: the i-th variable of the group goes to the i-th element of `Ts`, all at once (parallel substitution) |
| [T̄/X̄]Ū (an operation on each element) | `map (subst σ) Us` |
| pairs (R̄, Ū), as in sift | `combine Rs Us`, a list of pairs |
| a sequence of sequences, such as T-Invk's argument groups Δ̄ or their witnesses | `list rng`, `list (list typ)`: for example `out D Tas` (the receiver's group and the arguments' groups) and `Wss` |
| var(X̄; φ) = v̄ (Var-Seq), mono(v̄X̄; φ) | `mono_t k vs t`: for each position i, the condition on element i of `vs` and the variable at index `k + i` |
| ⊓ᵢ (vᵢ ⊗ var(X; Tᵢ)) (Var-N's meet over i) | `zipvar` and `meets`, folds over the lists |

Where a barred sequence hides structure, the Rocq lists show it: Match's single T̄' becomes one instantiation per argument (deviation 6), and T-Invk's Δ̄ is a list with one group per argument.

The tables below are older than `theories/`: their "Rocq" column names the definitions of the first, locally nameless encoding (the `VarJ_*.v` files, deleted after commit `594931d`). The last column gives the lemma's name in `theories/`.

## Status in Rocq

`theories/` proves the soundness theorems, and on the way these paper lemmas (or their replacements), all assuming only the class table. The tables below give each lemma's name in `theories/` where it has one; lemmas the de Bruijn encoding doesn't need have none.
- **Progress and subject reduction** (TameFJ Theorems 41–42, Diss Theorems 4–5: `progress_holds`, `subject_reduction_holds` in `Soundness.v`).
- Renaming preserves the three subtyping relations (`sub_ren`, `SubtypingFacts.v`), which gives weakening (TameFJ Lemma 9) as `st_weaken`.
- Substitution preserves them (`sub_subst`, Diss Lemma 25, including SE-Pack).
- Renaming preserves well-formedness (`ok_ren`, `ok_ctx_ren`, `WellformFacts.v`).
- Renaming preserves typing (`typing_ren`, TameFJ Lemma 11, `TypingFacts.v`), for all five typing rules, including sift and match.
- ub refines subtyping (`ubound_st`, TameFJ Lemma 17, `UBound.v`), stated backward: given ub(T'), it finds ub(T) with ub(T) ⊏: ub(T').
- Substitution preserves well-formedness (`ok_subst`, TameFJ Lemma 19, `WellformSubst.v`), for a substitution that keeps variables within their bounds and sends them to well-formed types in a well-formed context.
- Substitution preserves typing (TameFJ Lemma 21, `typing_subst` in `TypingSubst.v`), restated for gap 5, and proved with the transform fix for gap 6. It also assumes the variable environment is well formed (`ok_env`), which places each argument of type ∃∅.X in the context.
- Subtype lifting (Diss Lemmas 11–17, `lift_ok` in `LookupFacts.v`), for all variables at once rather than one at a time.
- Subtyping specializes field and method types (Diss Lemmas 18–20, `sd_ftype` and `sd_mtype` in `LookupFacts.v`).
- Transitivity of ≺: (Diss Lemma 22, `sd_trans` in `MatchFacts.v`), which the dissertation only cites.
- Matching is a function up to equivalence (`matches_equiv` in `MatchFacts.v`), with sift's pinning (deviation 9 in `docs/rules.md`) in place of Diss Lemmas 26–29 (gap 7).
- Typing inversion (TameFJ Lemmas 31–33: `inv_new`, `inv_field`, `inv_invk` in `Inversion.v`), ⊏: gives ≺: (Diss Lemma 23, `se_sd`), and the inversion of a value's typing (TameFJ Lemma 35 with Diss Lemma 24: `st_value`, `value_typing`).
- Closing T-Invk's output context with the values' witnesses (`close_out`, `smorph_close`, `close_matches` in `Closing.v`), for subject reduction's R-Invk case.
- The R-Invk cases of both (`invk_sr`, `invk_progress` in `InvkFacts.v`).
- Expression substitution (TameFJ Lemmas 25–26: `typing_evsubst`, `typing_narrow` in `MethodBody.v`), mtype gives well-formed types (Lemma 28, `mtype_ok`), method bodies are well typed (Lemma 38, `mbody_typing`), mtype defined gives mbody defined (Lemma 39, `mtype_mbody`), typing with an empty output gives a well-formed type (Lemma 30 in that case, `typing_nil_ok`), and subject reduction's R-Field case (`field_reduct`).

Each lemma takes as hypotheses facts about the class table: superclasses, parameter bounds, field types and method signatures mention only their own type parameters (`super_closed`, `params_closed`, `fields_closed`, `methods_closed`), and Object is not declared. `ClassTableFacts.v` proves each from `CT_ok` (`CT_super_closed` and the others), and `typing_subst_ok` states Lemma 21 under `CT_ok` alone. `trial/debruijn/` holds the earlier trial of the encoding.

## TameFJ, Appendix A

The page numbers point to the lemma's statement. The last column says where the VarJ version of the lemma lives.

| # | Lemma | p. | Rocq | For VarJ |
|---|---|---|---|---|
| 1 | Substitution preserves subclassing | 25 | `subtype_n`, `subst_n` | as is |
| 2 | Substitution preserves matching | 26 | `matching`, `sift` | as is |
| 3 | Substitution on U preserves sift | 26 | `sift` | needs o ⊗ * = * (gap 6); `keep_subst` in `theories/` |
| 4 | Substitution on R preserves sift | 28 | `sift` | as is |
| 5 | Substitution preserves field type | 29 | `ftype` | as is |
| 6 | Substitution preserves method type | 30 | `mtype` | as is |
| 7 | Alpha renaming of guarding environments | 30 | `typing` (its output context) | becomes a renaming lemma for fresh names |
| 8 | Weakening of uBound | 32 | `ubound_t` | as is |
| 9 | Weakening of subtyping | 33 | `weakening_subtyping` | as is; `st_weaken` (from `sub_ren`) in `theories/` |
| 10 | Weakening of well-formedness | 34 | `ok_t`, `ok_cxt_t` | as is |
| 11 | Weakening of typing | 35 | `typing` | as is |
| 12 | Well-formed type environments are disjoint | 37 | `ok_cxt_t` | as is |
| 13 | Extension of type environments preserves well-formedness | 37 | `ok_cxt_t`, see `context_movement` | as is |
| 14 | Concatenation of type environments preserves well-formedness | 38 | `ok_cxt_t` | as is |
| 15 | Limited commutativity of substitution | 39 | `subst_t`, `open_t` | becomes open/subst lemmas |
| 16 | Subclassing preserves class type | 40 | `subtype_n` | as is |
| 17 | uBound refines subtyping (and its Corollary, p. 41) | 40 | `ubound_t`, `subtype_t` | Diss Lemma 24 |
| 18 | Substitution preserves subtyping | 41 | `subtype_t` | **replaced by Diss Lemma 25** |
| 19 | Substitution preserves well-formedness | 44 | `ok_t` | as is |
| 20 | Corollary to Lemma 19 | 46 | `ok_t` | as is |
| 21 | Substitution preserves typing | 47 | `typing` | restated (gap 5); proved as `typing_subst` in `theories/` |
| 22 | Superclasses are well-formed | 49 | `class_typing`, `CT_isOK` | as is |
| 23 | Subclassing preserves field types | 50 | `ftype` | **replaced by Diss Lemma 18** |
| 24 | Subclassing preserves method return type | 51 | `mtype` | **replaced by Diss Lemmas 19–20** |
| 25 | Expression substitution preserves typing | 52 | `typing`, `subst_e` | as is; `typing_evsubst` in `theories/` |
| 26 | Corollary to Lemma 25 | 54 | `typing` | as is; `typing_narrow` in `theories/` |
| 27 | fType gives well-formed types | 55 | `ftype`, `ok_t` | as is |
| 28 | mType gives well-formed types | 56 | `mtype`, `ok_t` | as is; `mtype_ok` in `theories/` |
| 29 | match gives well-formed types | 57 | `matching`, `ok_t` | as is |
| 30 | Typing gives well-formed types | 58 | `typing`, `ok_t` | as is; for an empty output, `typing_nil_ok` in `theories/` |
| 31 | Inversion (object creation) | 60 | `typing_new` | as is; `inv_new` in `theories/` |
| 32 | Inversion (field access) | 61 | `inversion_field` | as is; `inv_field` in `theories/` |
| 33 | Inversion (method invocation) | 62 | `typing_invk` | as is; `inv_invk` in `theories/` |
| 34 | Subclassing gives extended subclassing | 63 | `subtype_n` → `subtype_t` | as is |
| 35 | Extended subclassing gives subclassing | 64 | `subtype_t` → `subtype_n` | **replaced by Diss Lemma 23**; `se_sd`, `value_typing` in `theories/` |
| 36 | Subclassing preserves matching (receiver) | 66 | `mtype`, `sift`, `matching` | **replaced by Diss Lemma 28** |
| 37 | Subclassing preserves matching (arguments) | 67 | `sift`, `matching` | **replaced by Diss Lemma 29** |
| 38 | Method body is well typed | 68 | `method_typing`, `mbody` | as is; `mbody_typing` in `theories/` |
| 39 | mType defined gives mBody defined | 70 | `mtype`, `mbody` | as is; `mtype_mbody` in `theories/` |
| 40 | fType and fields related | 70 | `ftype`, `fields` | as is; `ftype_fields` in `theories/` |
| 41 | **Subject Reduction** (Theorem 2 in the main text) | 71 | `typing`, `step` | Diss Theorem 5; false for VarJ without a fix to R-Invk (gap 8); proved as `subject_reduction_holds` in `theories/` |
| 42 | **Progress** (Theorem 1 in the main text) | 76 | `typing`, `step`, `value` | Diss Theorem 4; proved as `progress_holds` in `theories/` |

The Subject Reduction proof goes case by case over `step`'s rules: `r_field`, `r_invk`, and the congruence rules `rc_*`. Progress goes case by case over `typing`'s rules.

## Dissertation, Appendix B

Appendix B numbers its lemmas 9–29 and its theorems 4–5, separately from the main text. If a lemma also appears in the main text, both numbers are given. Proofs marked "by inspection" check every combination of the four variances, which in Rocq is `destruct` on each variance followed by `reflexivity` or `auto`.

| # | Lemma | p. | `\label{appendix:…}` | Rocq | Proof in the dissertation |
|---|---|---|---|---|---|
| 9 | Widening range gives supertype: wider bounds on ∃X.N give a supertype | 178 | `lem:Widening_Range_Gives_Supertype` | `subtype_t_pack`, `subtype_t_n_*` | uses weakening (TameFJ 9) |
| Def. 4 | Subrange: Δ₁ <: Δ₂ on bound lists | 179 | `def:subrange` (no `appendix:`) | `t_bounds`, `wide_subtype_b`/`_t` | definition |
| 10 | Corollary of Lemma 9, for any R | 179 | `lem:Widening_Range_Gives_Supertype_2` | | from Lemma 9 |
| 11 | Variance ordering implies subtyping: v ≤ w and v(B, B') give w(B, B') | 179 | `lem:variance_ordering_implies_subtyping` | `var_leq`, `var_subtype` | by definition; `vsub_mono` in `theories/` |
| 12 | Negation reverses subtyping: v(B, B') ⟺ (¬v)(B', B) | 180 | `lem:negation_reverses_subtyping` | `negateVar`, `var_subtype` | by inspection; `vsub_neg`, `vsub_neg'` in `theories/` |
| 13 | Negation preserves inequality: v ≤ −⊗w ⟺ −⊗v ≤ w | 180 | `lem:negation_preserves_inequality` | `negateVar`, `var_transform_op`, `var_leq` | by inspection; `vle_neg` in `theories/` |
| 14 | Monotonicity of ⊗ | 180 | `lem:transform_mono` | `var_transform_op`, `var_leq` | by inspection; `transform_Inv_le` (the cases used) in `theories/` |
| 15 | Subtype lifting, transform: v ≤ w ⊗ var(X; B) | 181 | `lem:sl_transform` | `var_t`, `subst_*` | cases on w; `lifts_w` in `theories/` |
| 16 | Subtype lifting, single variable, for B, R and Δ | 183 | `lem:subtype_lifting_single` | `var_t`, `var_n`, `var_t_bounds`, `subtype_*` | **the core variance lemma**; in `theories/`, `lift_ok` lifts all variables at once |
| 17 | Subtype lifting (main text Lemma 1, p. 60) | 186 | `lem:subtype_lifting` | `wide_var_t`, `subst_*` | from Lemma 16, one variable at a time; `lift_ok`, `lift_inst`, `lift_ninst` in `theories/` |
| 18 | Subtyping specializes fType (main text Lemma 2, p. 66) | 187 | `lem:subtyping_specializes_ftype` | `ftype`, `subtype_n` | induction; `sd_ftype` in `theories/` |
| 19 | Subclassing preserves method type | 190 | `lem:subclassing_preserves_mtype` | `mtype` | cases on the method; inside `sd_mtype` in `theories/` |
| 20 | Subtyping specializes mType (main text Lemma 3, p. 67) | 192 | `lem:subtyping_specializes_mtype` | `mtype`, `subtype_n`, `var_t` | induction; `sd_mtype` in `theories/` |
| 21 | Reflexivity of ≺: | 196 | `lem:refl_subdtyp` | `subtype_n` | easy |
| 22 | Transitivity of ≺: | 196 | `lem:tran_subdtyp` | `subtype_n` | **only cited**: "similar reasoning" to Appendix B of Kennedy and Pierce, *On Decidability of Nominal Subtyping with Variance*, FOOL/WOOD 2007; proved as `sd_trans` in `theories/`, by induction, using subtype lifting and the acyclic class table |
| 23 | ⊏: gives ≺: (main text Lemma 4, p. 69) | 197 | `lem:subutyp_to_subdtyp` | `subtype_t` → `subtype_n` | replaces TameFJ 35; `se_sd` in `theories/`, for an opened left-hand side |
| 24 | <: gives ⊏: on uBounds (main text Lemma 5, p. 69) | 198 | `lem:subtype_to_subutyp` | `subtype_t`, `ubound_t` | "similar to" TameFJ 17; `ubound_st` in `theories/`, used by `st_value` |
| 25 | Substitution preserves subtyping, for ≺:, ⊏: and <: | 198 | `lem:substitution_preserves_subtyping` | `subtype_n`, `subtype_t`, `subst_*` | replaces TameFJ 18; 8 pages |
| 26 | Invariance fixes type instantiations | 206 | `lem:invariance_fixes_instantiations` | `var_n` (`invar`), `subtype_n` | induction; **false** (gap 7); in `theories/`, sift pins the variable instead, and `pin_equiv` replaces this lemma |
| 27 | Invariance fixes type unification position | 206 | `lem:invariance_fixes_unifications` | `var_n`, `subtype_n` | from Lemmas 25, 22 and 26. The conclusion is o(V, [T/X]U); the published PDF may misprint it as o(V, [U/X]U); not needed in `theories/`: `matches_equiv` compares the two matches directly |
| 28 | Receiver subtyping preserves match (main text Lemma 7, p. 79) | 207 | `lem:rec_subtyping_preserves_match` | `mtype`, `sift`, `matching` | replaces TameFJ 36; in `theories/`, `matches_equiv` with `sd_mtype`'s `sig_sub` |
| 29 | Argument subtyping preserves match | 208 | `lem:arg_subtyping_preserves_match` | `sift`, `matching` | replaces TameFJ 37; in `theories/`, `sdr_trans` inside `matches_equiv` |
| Thm. 4 | **Progress** | 208 | `thm:progress` | `typing`, `step`, `value` | "similar to" TameFJ; proved as `progress_holds` in `theories/`, which must also choose well-formed type arguments for R-Invk (gap 8) |
| Thm. 5 | **Subject Reduction** | 209 | `thm:subject_reduction` | `typing`, `step` | TameFJ's, plus a fix for `match` (below); false without a fix to R-Invk (gap 8); proved as `subject_reduction_holds` in `theories/` |

### Gaps found while mechanizing

Gaps 1 and 5 are in TameFJ's proof, and neither affects TameFJ's theorems; the others are in the dissertation. [`findings.md`](findings.md#which-paper-each-gap-is-in) explains which paper each gap is in.

1. **`match` is assumed to be a function.** TameFJ's subject reduction proof assumes it (see below).
2. **Transitivity of ≺: (Diss Lemma 22)** is only cited, not proved.
3. **Diss Lemma 27's statement had a typo:** [U/X]U for [T/X]U. It's now fixed in the dissertation source and the published PDF.
4. **SD-X under substitution.** The substitution lemma (Diss 25) skips rule SD-X (X ≺: X): substituting a type T for X gives T ≺: T, and T is an existential type, which ≺: doesn't relate. The trial leaves SD-X out of ≺:, since no derivation of N ≺: N' uses it. The one rule that does need it, `match`, will have to treat a type variable separately.
5. **Substitution preserves typing (TameFJ Lemma 21), T-Invk case, step 15.** The proof rewrites [T/X]∃∅.R as ∃∅.[T/X]R. When R is the variable X itself, [T/X]X = T = ∃Δ.N, so the argument's type gains a non-empty group Δ. Typing the substituted method call then opens Δ too, and the output context is larger than [T/X]Δ'', so the lemma is false as stated. Renaming avoids this, since it maps variables to variables. The restated lemma (`typing_subst` in `theories/TypingSubst.v`) lets the output context change: the substituted expression types to some T' with output Δ''', and a substitution τ from the old output's scope to the new one, agreeing with the original substitution outside it and keeping variables within their bounds, gives Δ''' ⊢ T' <: τ(T). Derivations with an empty output context end in T-Var, T-New or T-Subs, which substitution preserves exactly, so for them T' is the substituted type itself. That is the case subject reduction uses, since method bodies are typed with an empty output context.

6. **The transform table, and sift under substitution.** The dissertation's table gives o ⊗ * = o, so var(X; C<T>) = o for an invariant C even when X doesn't occur in T. Then substituting a type for one variable can change another variable's variance: var(Y; D<Y, Z>) = + for a covariant D, but substituting C<String> for Z makes it + ⊓ (+ ⊗ (o ⊗ *)) = o. Sift would then keep a pair it dropped before, and match would need a check that the original derivation never made, so TameFJ's Lemma 3 (substitution preserves sift) fails. The same entry makes W-Cls reject a covariant class with a field of type List<String>. The Rocq table takes o ⊗ * = * (deviation 8 in `docs/rules.md`); then var(X; T) = * whenever X doesn't occur in T, and substitution preserves sift (`keep_subst` in `TypingSubst.v`).

7. **Invariance doesn't fix type instantiations (Diss Lemma 26 is false).** Sift keeps a pair (R, U) when var(Y; U) = o for each Y that occurs in U, and Var-N combines positions with ⊓, so + ⊓ − = o counts as invariant. Counterexample: `class C<+X1, -X2> { X1 f; }`, `A extends B`, and the methods `<Y> Y id(Y z) { return z; }` and `<Y> Y m(C<Y,Y> x) { return this.<Y>id(x.f); }`. For `m<⋆>(new C<A,B>(new A()))`, var(Y; C<Y,Y>) = + ⊓ − = o, so sift keeps the argument, and match accepts any T with A <: T <: B. Typing can choose Y = A (the call has type A) while R-Invk chooses Y = B, and the result `this.<B>id(…)` has type B, which isn't a subtype of A. So Lemma 26 fails (from C<A,B> ≺: C<T,T> and C<A,B> ≺: C<T',T'> nothing makes T and T' equivalent), and subject reduction fails with it. Execution doesn't get stuck, since values carry their types, but the theorem as stated is false. Section 6.5.3 of [Diss] says sift should allow inference only in "fixed" positions; the ⊓-based check doesn't capture that. The Rocq `keep` requires each such Y to be pinned: a direct type argument of U's class at an invariant parameter (deviation 9 in `docs/rules.md`). Then the two derivations reach the same argument W of that class (`sd_common`), and both instantiations of Y are equivalent to W (`pin_equiv`, `matches_equiv` in `theories/MatchFacts.v`).

8. **R-Invk can infer ill-formed type arguments, and subject reduction fails.** Neither T-Invk, R-Invk nor Match checks that the type arguments T̄ are well formed. In TameFJ, Match's ≺: is subclassing, which doesn't change type arguments, so an inferred Tⱼ is part of a well-formed runtime type. With variance, Match only fixes Tⱼ up to equivalence (gap 7), and an equivalent type may be ill formed. Counterexample: `class Foo<X→[⊥-Number]>`, an invariant `class Box<oX>`, and the method `<Y> Box<Y> mk(Box<Y> b) { return new Box<Y>(); }`. The call `.<★>mk(new Box<Object>())` types with Y = Object. R-Invk needs ∅ ⊢ Box<Object> ≺: Box<T>, so T ≡ Object, and T = ∃X→[⊥-Foo<String>].Object qualifies: Object <: T by SE-Pack with witness Foo<String> (⊥ <: Foo<String> <: Foo<String>), and T <: Object by SE-Pack with no witnesses. T isn't well formed (Foo<String> breaks Foo's bound), so the reduct `new Box<T>()` has no type: T-New needs ∅ ⊢ Box<T> OK. Subject reduction fails, though execution doesn't get stuck. The Rocq R-Invk requires ∅ ⊢ T̄ OK (deviation 10 in `docs/rules.md`); progress then has to show that a well-formed choice exists, which pinning gives: an inferred Y is equivalent to a type argument of a superclass of a value's runtime type, and that is well formed.

### The `match` gap in TameFJ's subject reduction proof

The proof of Theorem 5 (pp. 209–210) points out a step that TameFJ's proof takes for granted. In the `R-Invk` case, judgment 54 on p. 73 of [TameFJ] concludes that two sets of inferred type arguments are equal. One set is used to type the call and the other to reduce it. The step assumes `match` is a function, with its fifth argument determined by the other four, but TameFJ never proves this. With variant type constructors, `match` is not a function in VarJ. VarJ only needs the possible outputs to be *equivalent* (subtypes of each other), and Lemmas 26–27 are meant to prove that, but Lemma 26 is false (gap 7). With sift's pinning (deviation 9), `matches_equiv` in `theories/MatchFacts.v` proves the equivalence. The `r_invk` case of a mechanized subject reduction proof has to make this argument explicitly. Section 6.5.3 of [Diss] (p. 74) gives the background, about sifting for wildcard capture.

## Dissertation, Chapter 7: Variance Soundness

Chapter 7 (pp. 85–94) doesn't add lemmas. It explains which parts of the soundness proof depend on variance, which are hard to pick out in Appendix B. Read it before starting Lemmas 15–20. Its sections are 7.1 "Proving Subsumption in VarJ" (p. 87), 7.2 "High-Level Proof of Lemma 2" (p. 89), and 7.3 "Supporting Field Writes" (p. 93).

**The argument.** Variance soundness means that every subtyping relationship the variance analysis allows is safe at run time. Figure 7.1 (p. 88) breaks it into two implications:

1. **Variance gives subtyping.** If X's declared variance is at most var(X; B), then substituting related types for X gives related types. This is subtype lifting, Diss Lemmas 15–17 (main text Lemma 1). Section 6.2 (p. 57) gives the intuition.
2. **Subtyping gives subsumption.** A subtype supports every operation its supertype supports. VarJ has only three operations on an object:
   - **Passing it directly as an argument.** This is preserved by transitivity of subtyping. In Rocq, `subtype_t_trans` is a constructor, so it comes free for `subtype_t`. `subtype_n` has no such constructor, so the corresponding argument needs Diss Lemma 22.
   - **Reading a field.** This is Diss Lemma 18 (main text Lemma 2).
   - **Invoking a method.** This is Diss Lemma 20 (main text Lemma 3). Its argument has the same shape as Lemma 18's, so Chapter 7 only covers Lemma 18.

**Proof skeleton for Lemma 18**, by induction on the derivations of the subtyping and the field lookup. The paper's rules correspond to these Rocq constructors: SD-Var is `subtype_n_var`, SD-Super is `subtype_n_super`, FT-Class is `ftype_class`, and FT-Super is `ftype_super`.

| Case | Uses | Argument |
|---|---|---|
| `subtype_n_var` with `ftype_class` (the only base case) | **Field types are in covariant positions**: `w_cls`'s premise `mono_t_wide clsVars Xs Ts_open` gives v ≤ var(X; Sᵢ) | apply subtype lifting to that and to the premise v(T, U) of `subtype_n_var`; this gives [T/X]Sᵢ <: [U/X]Sᵢ, which are the two field types |
| `subtype_n_var` with `ftype_super` | **The parent type is in a covariant position**: `w_cls`'s premise `mono_n clsVars Xs N_open` gives v ≤ var(X; N) | subtype lifting gives [T/X]N <: [U/X]N; then apply the induction hypothesis to the parent class |
| `subtype_n_super` | **No field shadowing**: since C ≠ D, f isn't declared in C | induction hypothesis on the premise of `subtype_n_super`, then `ftype_super`; no variance reasoning |

**Two gaps in the first Rocq encoding that this skeleton exposes.** Both concern the deleted locally nameless encoding, whose names this section uses; `theories/` rules out field shadowing in `CT_ok` (a `NoDup` on each class's fields), and with de Bruijn indices there are no fresh names to choose.

- **Field shadowing isn't ruled out.** The `subtype_n_super` case relies on VarJ forbidding a subclass from redeclaring an inherited field (footnote, p. 92), as FGJ and TameFJ also do. In Rocq, `class_typing`, `CT_isOK` and `fields` don't check this. `ftype_class` would then find the subclass's field, possibly at an unrelated type, and Lemma 18 would be false. Before proving Lemma 18, add the check, for example as a premise of `w_cls` that `fieldefs_names fds` is disjoint from the names its superclass's `fields` returns.
- **`w_cls` checks one choice of fresh names.** Its `distinct L (length tvbnds) Xs` premise is satisfied by a single choice of names Xs. It doesn't quantify over all fresh names, the cofinite style that `typing`'s rules use. The base cases above need the variance facts after the class's type parameters are replaced by arbitrary types T. So they need a lemma that `mono_t`/`var_t` are preserved by renaming fresh names, or `w_cls` rewritten in the cofinite style.

**Field writes (Section 7.3).** VarJ has no field assignment. If it did, a field's type would also be in a contravariant position, `w_cls` would need the premise mono(¬v X; T), and Lemma 18 would gain the converse conclusion fType(f; N') <: fType(f; C<T>). That case uses Diss Lemma 15 with the transform −⊗. This doesn't apply to the current calculus. It would matter if the encoding were extended with assignment.

## Suggested order

See [`roadmap.md`](roadmap.md) for what's done in `theories/` and the order of the remaining steps.
