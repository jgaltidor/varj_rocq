(** * Reduction (Figure "Reduction Rules" of the dissertation) *)

From Stdlib Require Import List.
Import ListNotations.
From VarJ Require Import Syntax ClassTable Lookup Wellform Typing.

(** R-Invk requires its type arguments to be well formed (deviation 10 in
    [docs/rules.md]): Match fixes an inferred one only up to equivalence,
    and an equivalent type may be ill formed (gap 8 in
    [docs/references.md]). *)

(** The runtime type ∃∅.C<Ts> of a value new C<Ts>(...). *)
Definition rtype (e : exp) : typ :=
  match e with ENew C Ts _ => TEx [] C Ts | _ => TVar 0 end.

Inductive step : exp -> exp -> Prop :=
| R_Field C Ts vs fs i f v :
    (forall j v', nth_error vs j = Some v' -> value v') ->
    fields C fs ->
    nth_error fs i = Some f -> nth_error vs i = Some v ->
    step (EField (ENew C Ts vs) f) v
| R_Invk C Ts vs' vs m Ps e0 Dm Us U Tms :
    (forall j v', nth_error vs' j = Some v' -> value v') ->
    (forall j v, nth_error vs j = Some v -> value v) ->
    mbody m (C, Ts) e0 ->
    mtype m (C, Ts) (Dm, Us, U) ->
    length vs = length Us -> length Ps = length Dm -> length Tms = length Dm ->
    (forall j T, nth_error Tms j = Some T -> ok_t [] T) ->
    matches Ps Tms (fun P => P) (cons_n Tms TVar)
            (sift (length Dm) (combine (map rtype vs) Us)) ->
    step (EInvk (ENew C Ts vs') m Ps vs)
         (evsubst (vs ++ [ENew C Ts vs']) (etsubst (cons_n Tms TVar) e0))
| RC_Field e e' f :
    step e e' -> step (EField e f) (EField e' f)
| RC_New_Arg C Ts es1 e e' es2 :
    step e e' -> step (ENew C Ts (es1 ++ e :: es2)) (ENew C Ts (es1 ++ e' :: es2))
| RC_Inv_Recv e e' m Ps es :
    step e e' -> step (EInvk e m Ps es) (EInvk e' m Ps es)
| RC_Inv_Arg e m Ps es1 ei ei' es2 :
    step ei ei' -> step (EInvk e m Ps (es1 ++ ei :: es2)) (EInvk e m Ps (es1 ++ ei' :: es2)).

(** Zero or more steps: the reflexive, transitive closure of [step]. *)
Inductive steps : exp -> exp -> Prop :=
| Steps_Refl e : steps e e
| Steps_Step e e' e'' : step e e' -> steps e' e'' -> steps e e''.
