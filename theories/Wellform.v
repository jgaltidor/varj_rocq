(** * Well-formedness (Figure "Wellformedness Judgments" of the dissertation) *)

From Stdlib Require Import List Arith.
Import ListNotations.
From VarJ Require Import Syntax ClassTable Subtyping.

(** ** ub_Δ(B), the non-variable upper bound

    A relation, so that a cycle of upper bounds (X→[⊥-Y], Y→[⊥-X]) has no
    upper bound rather than an infinite one.  The paper leaves ub(⊥)
    undefined, which would make W-Rng reject every range whose lower bound
    is ⊥; we take ub(⊥) = ⊥ (deviation 2 in [docs/rules.md]). *)

Inductive ubound : ctx -> bnd -> bnd -> Prop :=
| UB_Var G x l u B : lookup G x = Some (l, u) -> ubound G u B -> ubound G (Some (TVar x)) B
| UB_Ex G D C Ts : ubound G (Some (TEx D C Ts)) (Some (TEx D C Ts))
| UB_Bot G : ubound G None None.

(** ** Masking the later entries of a range

    W-Rng checks each variable's bounds in the context before that
    variable: the paper's Δ ⊢ X→[B_L-B_U], Δ' ok has premises in Δ.  A
    range's variables are one de Bruijn group, so they can't be removed
    from the scope; instead, [mask i D] keeps the entries before [i] and
    gives X_i itself and each later variable X_j the bounds [⊥-X_j].  Those add nothing
    (⊥ <: X_j and X_j <: X_j hold anyway), and ub(X_j) is undefined, as
    for a variable outside the paper's Δ. *)

Definition noinfo (j : nat) : entry := (None, Some (TVar j)).

Definition mask (i : nat) (D : rng) : rng :=
  firstn i D ++ map noinfo (seq i (length D - i)).

(** ** Well-formed types and ranges

    [ok_t G T] is Δ ⊢ T ok.  [ok_rng G D] is Δ ⊢ D ok for a range [D] that
    will be pushed onto [G] as one group.  The bounds themselves must be
    well formed with the whole group in scope; the subtyping premises of
    entry [i] are checked with the later entries masked. *)

Inductive ok_t : ctx -> typ -> Prop :=
| W_X G x : lookup G x <> None -> ok_t G (TVar x)
| W_T G D C Ts : ok_rng G D -> ok_n (D :: G) C Ts -> ok_t G (TEx D C Ts)

with ok_n : ctx -> cname -> list typ -> Prop :=
| W_Obj G : ok_n G Object []
| W_N G C Ts cd :
    CT C = Some cd -> length Ts = length (cparams cd) ->
    (forall i T, nth_error Ts i = Some T -> ok_t G T) ->
    (forall i l u T, nth_error (crng cd) i = Some (l, u) -> nth_error Ts i = Some T ->
       st G (bsubst (inst Ts) l) (Some T) /\ st G (Some T) (bsubst (inst Ts) u)) ->
    ok_n G C Ts

with ok_rng : ctx -> rng -> Prop :=
| W_Rng G D :
    (forall i l u, nth_error D i = Some (l, u) -> ok_b (D :: G) l) ->
    (forall i l u, nth_error D i = Some (l, u) -> ok_b (D :: G) u) ->
    (forall i l u, nth_error D i = Some (l, u) ->
       exists L U, ubound (mask i D :: G) l L /\ ubound (mask i D :: G) u U /\
                   se (mask i D :: G) L U) ->
    (forall i l u, nth_error D i = Some (l, u) -> st (mask i D :: G) l u) ->
    ok_rng G D

with ok_b : ctx -> bnd -> Prop :=
| W_B G : ok_b G None
| W_Some G T : ok_t G T -> ok_b G (Some T).

Scheme ok_t_mut := Induction for ok_t Sort Prop
with ok_n_mut := Induction for ok_n Sort Prop
with ok_rng_mut := Induction for ok_rng Sort Prop
with ok_b_mut := Induction for ok_b Sort Prop.

Combined Scheme ok_mutind from ok_t_mut, ok_n_mut, ok_rng_mut, ok_b_mut.

(** Δ ⊢ P ok; W-I makes ★ well formed. *)
Definition ok_p (G : ctx) (P : ptyp) : Prop :=
  match P with PInfer => True | PTyp T => ok_t G T end.

(** Δ ⊢ Γ ok.  Variables are positions, so W-Env's x ∉ dom(Γ) is automatic. *)
Definition ok_env (G : ctx) (Γ : list typ) : Prop :=
  forall n T, nth_error Γ n = Some T -> ok_t G T.

(** Δ ⊢ Δ' ok for an output context [Ds], a list of groups innermost first. *)
Fixpoint ok_ctx (G : ctx) (Ds : list rng) : Prop :=
  match Ds with
  | [] => True
  | D :: Ds' => ok_ctx G Ds' /\ ok_rng (Ds' ++ G) D
  end.
