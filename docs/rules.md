# VarJ's rules in Rocq

The rewrite in `theories/` transcribes the rule figures of the dissertation's VarJ chapter (LaTeX source: `figures/*.tex` in the dissertation repository). This page pairs each paper rule with its Rocq definition and lists every place where the Rocq version differs. Review this page, and the definitions it points to, before relying on the theorems: they mean what these definitions say.

## Encoding

- **Type variables are de Bruijn indices** (`Syntax.v`). An existential type ∃Δ.C<T̄> is `TEx D C Ts` and binds the `length D` variables of `D` at once. The paper's ∃∅.X is `TVar x`. The paper's freshness side conditions (X ∉ dom(Δ), dom(Δ') ∩ fv(...) = ∅, and Match's fv(T̄, T̄') ∩ Ȳ, X̄ = ∅) hold automatically and don't appear. SE-Pack's scope premise fv(T̄) ⊆ dom(Δ, Δ') is dropped too (deviation 11).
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
| ⊗, ⊓, ≤, ¬ | `transform` (see deviation 8), `meet`, `vle`, `neg` | `Variance.v` |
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
| W-Rng-empty, W-Rng | `W_Rng` (all entries at once, later ones masked) | `Wellform.v` |
| W-X, W-T | `W_X`, `W_T` | `Wellform.v` |
| W-Obj, W-N | `W_Obj`, `W_N` | `Wellform.v` |
| W-B, W-I | `W_B`, `ok_p` | `Wellform.v` |
| W-Env-Empty, W-Env | `ok_env` | `Wellform.v` |
| Δ ⊢ Δ' ok for an output context | `ok_ctx` | `Wellform.v` |
| T-Var, T-New, T-Field, T-Subs, T-Invk | `T_Var`, `T_New`, `T_Field`, `T_Subs`, `T_Invk` | `Typing.v` |
| Sift-Empty, Sift-Add, Sift-Skip | `sift` (a function; see deviation 9) | `Typing.v` |
| Match | `matches` | `Typing.v` |
| Over-Def, Over-Undef | `override` | `Typing.v` |
| W-Meth | `method_ok` | `Typing.v` |
| W-Cls | `class_ok` | `Typing.v` |
| (class table assumptions) | `CT_ok` (deviation 4) | `Typing.v` |
| R-Field, R-Invk | `R_Field`, `R_Invk` | `Reduction.v` |
| RC-Field, RC-New-Arg, RC-Inv-Recv, RC-Inv-Arg | `RC_Field`, `RC_New_Arg`, `RC_Inv_Recv`, `RC_Inv_Arg` | `Reduction.v` |
| Theorem 4 (Progress), Theorem 5 (Subject Reduction) | `progress`, `subject_reduction`, proved as `progress_holds`, `subject_reduction_holds` | `Soundness.v` |

## Deviations from the paper

Deviations 8–10, and the method-name condition of deviation 4, change which programs type check or run. [`findings.md`](findings.md#the-three-rule-changes) shows each of deviations 8–10 as a rule, next to the paper's.

1. **W-Rng's subtyping premises use a masked context.** The paper adds a range's variables one at a time and checks each variable's ub(B_L) ⊏: ub(B_U) and B_L <: B_U in the context before that variable, though the bounds may mention it (F-bounds). With de Bruijn indices a range is one group and can't be split, so for entry i, `mask i D` keeps the entries before i and gives X_i itself and each later variable X_j the bounds [⊥-X_j]. Those add nothing (⊥ <: X_j and X_j <: X_j hold anyway) and leave ub(X_j) undefined, as for a variable outside the paper's context, so this is the paper's check. An earlier version checked every entry with the whole range in scope; that broke the proof of TameFJ's Lemma 19.
2. **ub(⊥) = ⊥.** The paper defines ub_Δ only on types, so W-Rng's premise ub(B_L) ⊏: ub(B_U) would be undefined for the common lower bound ⊥. `ubound` adds `UB_Bot`. This also defines ub(X) = ⊥ for a variable whose upper bound is ⊥, which the paper leaves undefined too.
3. **SD-X is not a rule of ≺: on class types** (gap 4 in `docs/references.md`). `sd` relates class types only. Match, the one rule that applies ≺: to a type variable, uses `sdr`, which adds X ≺: X.
4. **`CT_ok` states what the paper assumes of the class table**, as FJ does, in addition to W-Cls for every class:
   - Object is not declared.
   - The class hierarchy has no cycles.
   - No class redeclares an inherited field or declares a field twice (the dissertation forbids this in a footnote on p. 92).
   - No class declares two methods with the same name, as in FJ. The paper doesn't say; the proofs don't need it, since `find` takes the first method with a name and `mtype` and `mbody` agree, but it rules out declarations no Java compiler accepts. Unlike the other conditions, it narrows the class tables the paper accepts.
5. **Arity premises.** Every rule over sequences requires their lengths to match: the lookup rules, SD-Super, SD-Var and W-N require the type arguments' count to match the class's parameters, SE-Pack the witnesses' count to match the group's, T-New the arguments' and field types' counts to match the fields', and T-Invk and R-Invk the counts of arguments, type arguments and explicit type arguments to match the method's. The paper's sequence notation leaves this implicit.
6. **Match's T̄' is chosen per argument.** The paper writes one sequence T̄' for all of X̄; since each Uᵢ = ∃Δᵢ.R'ᵢ binds its own Δᵢ, `matches` chooses an instantiation for each argument separately. This is the same condition.
7. **R-Invk's arguments are values, each with its runtime type ∃∅.C<T̄>** (`rtype`). The paper's figure writes v̄ = new N̄(v̄''), which says the same.
8. **o ⊗ * = \*.** The dissertation's transform table (Figure "Variance transform operator") gives o ⊗ * = o; `transform` takes o ⊗ * = \*, so that var(X; T) = \* whenever X doesn't occur in T. With the paper's entry, var(X; List\<String>) = o for an invariant List, so W-Cls would reject `class F<+X> { List<String> f; }`, whose field doesn't mention X; and sift isn't preserved by substitution (gap 6 in `docs/references.md`). The author confirmed that var(X; T) = \* when X is absent from T. The other fifteen entries are the paper's.
9. **Sift keeps a pair only if each method type variable in it is pinned.** The paper's Sift-Add keeps (R, U) when every Y̅ that occurs in U has var(Y; U) = o. Because Var-N combines positions with ⊓ and + ⊓ − = o, a Y that occurs once covariantly and once contravariantly passes, though nothing fixes it, and typing and R-Invk can then infer non-equivalent type arguments (gap 7 in `docs/references.md`). `keep` instead requires each method type variable that occurs in U = ∃Δ.C<T̄> to be one of the Tₖ, at a parameter where C is invariant (`pinned`). It keeps fewer pairs than the paper intends: List<List\<Y>> is dropped, so for an argument of type List<List\<String>> the type argument must be given explicitly. The author chose this fix. [Relaxing pinning](relaxing-pinning.md) works out a relaxation to nested invariant positions: subject reduction would carry over, but progress needs an unproved lemma, and the author decided to keep pinning.
10. **R-Invk requires its type arguments to be well formed** (∅ ⊢ T̄ OK). The paper's R-Invk and Match don't check it, and Match fixes an inferred type argument only up to equivalence, so R-Invk could infer an ill-formed type equivalent to the intended one; the reduct then has no type, and subject reduction fails (gap 8 in `docs/references.md`). The author chose this fix.
11. **SE-Pack doesn't check that its witnesses are in scope.** The paper's SE-Pack requires fv(T̄) ⊆ dom(Δ, Δ'); `SE_Pack` has no such premise, so a witness may mention a variable outside the context. Dropping a premise only adds derivations of ⊏:, and the soundness theorems are proved for the larger relation.
