# VarJ's rules in Rocq

The rewrite in `theories/` transcribes the rule figures of the dissertation's VarJ chapter (LaTeX source: `figures/*.tex` in the dissertation repository). This page pairs each paper rule with its Rocq definition and lists every place where the Rocq version differs. Review this page, and the definitions it points to, before relying on the theorems: they mean what these definitions say.

## Encoding

- **Type variables are de Bruijn indices** (`Syntax.v`). An existential type ∃Δ.C<T̄> is `TEx D C Ts` and binds the `length D` variables of `D` at once. The paper's ∃∅.X is `TVar x`. The paper's freshness side conditions (X ∉ dom(Δ), dom(Δ') ∩ fv(...) = ∅, and Match's fv(T̄, T̄') ∩ Ȳ, X̄ = ∅) hold automatically and don't appear.
- **A context Δ is a list of groups**, innermost first (`Subtyping.v`). Each group is one range: an opened existential's, a class's or a method's type parameters.
- **A bound** is `option typ`, with `None` for ⊥.
- **Expression variables are positions** in Γ. In a method body, the parameters come first and `this` last.
- **A typing judgment's output context** Δ' is a list of groups, and the result type lives in the output groups followed by Δ.
- **Lookup functions are relations** (`Lookup.v`), so "undefined" means "no derivation".

## Rule table

| Paper | Rocq | File |
|---|---|---|
| Syntax: e, v, P, T, B, Δ, Q, M | `exp`, `value`, `ptyp`, `typ`, `bnd`, `rng`, `classdef`, `mdef` | `Syntax.v`, `ClassTable.v` |
| CT, VT | `CT` (a `Parameter`), `VT` | `ClassTable.v` |
| ⊗, ⊓, ≤, ¬ | `transform`, `meet`, `vle`, `neg` | `Variance.v` |
| Var-XX, Var-XY, Var-N, Var-T, Var-R | `var_t` (one case per rule) | `Variance.v` |
| Var-B | `var_b` | `Variance.v` |
| var(X; Δ) for a method's range | `var_rng` | `Variance.v` |
| mono(v̄X̄; φ) | `mono_t`, `mono_n`, `mono_rng` | `Variance.v` |
| SD-Super, SD-Var | `SD_Super`, `SD_Var` | `Subtyping.v` |
| SD-X | `SDR_X` in `sdr` (see deviation 3) | `Subtyping.v` |
| v(T, U) | `vsub` | `Subtyping.v` |
| SE-SD, SE-Refl, SE-Tran, SE-Bot, SE-Pack | `SE_SD`, `SE_Refl`, `SE_Tran`, `SE_Bot`, `SE_Pack` | `Subtyping.v` |
| ST-SE, ST-Tran, ST-Lbound, ST-Ubound | `ST_SE`, `ST_Tran`, `ST_LBound`, `ST_UBound` | `Subtyping.v` |
| F-Obj, F-Super | `F_Obj`, `F_Super` | `Lookup.v` |
| FT-Class, FT-Super | `FT_Class`, `FT_Super` | `Lookup.v` |
| MT-Class, MT-Super | `MT_Class`, `MT_Super` | `Lookup.v` |
| MB-Class, MB-Super | `MB_Class`, `MB_Super` | `Lookup.v` |
| ub_Δ(B) | `ubound` | `Wellform.v` |
| W-Rng-empty, W-Rng | `W_Rng` (all entries at once; deviation 1) | `Wellform.v` |
| W-X, W-T | `W_X`, `W_T` | `Wellform.v` |
| W-Obj, W-N | `W_Obj`, `W_N` | `Wellform.v` |
| W-B, W-I | `W_B`, `ok_p` | `Wellform.v` |
| W-Env-Empty, W-Env | `ok_env` | `Wellform.v` |
| Δ ⊢ Δ' ok for an output context | `ok_ctx` | `Wellform.v` |
| T-Var, T-New, T-Field, T-Subs, T-Invk | `T_Var`, `T_New`, `T_Field`, `T_Subs`, `T_Invk` | `Typing.v` |
| Sift-Empty, Sift-Add, Sift-Skip | `sift` (a function) | `Typing.v` |
| Match | `matches` | `Typing.v` |
| Over-Def, Over-Undef | `override` | `Typing.v` |
| W-Meth | `method_ok` | `Typing.v` |
| W-Cls | `class_ok` | `Typing.v` |
| (class table assumptions) | `CT_ok` (deviation 4) | `Typing.v` |
| R-Field, R-Invk | `R_Field`, `R_Invk` | `Reduction.v` |
| RC-Field, RC-New-Arg, RC-Inv-Recv, RC-Inv-Arg | `RC_Field`, `RC_New_Arg`, `RC_Inv_Recv`, `RC_Inv_Arg` | `Reduction.v` |
| Theorem 4 (Progress), Theorem 5 (Subject Reduction) | `progress`, `subject_reduction` (statements only) | `Soundness.v` |

## Deviations from the paper

1. **W-Rng checks a range's bounds in a context that includes the whole range.** The paper adds a range's variables one at a time and checks each variable's ub(B_L) ⊏: ub(B_U) and B_L <: B_U in the context *before* that variable, even though the bounds may mention it (F-bounds). With de Bruijn indices the bounds can't be read outside their group's scope, so `W_Rng` checks every entry in the context with the whole group pushed. This is more permissive: a bound check may use the bounds of the group's own variables. A cycle of upper bounds is still rejected, since `ubound` then has no derivation. If the proofs need the paper's version, the alternative is to check in a context where the group's variables have only trivial bounds.
2. **ub(⊥) = ⊥.** The paper defines ub_Δ only on types, so W-Rng's premise ub(B_L) ⊏: ub(B_U) would be undefined for the common lower bound ⊥. `ubound` adds `UB_Bot`.
3. **SD-X is not a rule of ≺: on class types** (gap 4 in `docs/references.md`). `sd` relates class types only. Match, the one rule that applies ≺: to a type variable, uses `sdr`, which adds X ≺: X.
4. **`CT_ok` states what the paper assumes of the class table**, as FJ does, in addition to W-Cls for every class:
   - Object is not declared.
   - The class hierarchy has no cycles.
   - No class redeclares an inherited field or declares a field twice (gap 1 in `docs/references.md`; the dissertation forbids this in a footnote on p. 92).
5. **Arity premises.** Lookup rules, SD-Super, SD-Var and W-N require the type arguments' count to match the class's parameters. The paper leaves this implicit.
6. **Match's T̄' is chosen per argument.** The paper writes one sequence T̄' for all of X̄; since each Uᵢ = ∃Δᵢ.R'ᵢ binds its own Δᵢ, `matches` chooses an instantiation for each argument separately. This is the same condition.
7. **R-Invk's arguments are values, each with its runtime type ∃∅.C<T̄>** (`rtype`). The paper's figure writes v̄ = new N̄(v̄''), which says the same.

## Open questions for review

- Deviation 1: is checking in the extended context acceptable, or should the group's variables be hidden?
- Should methods in a class have distinct names? The paper doesn't say, and FJ requires it. `find` takes the first method with a name, and `mtype` and `mbody` agree, so duplicates are harmless but odd.
