(** * Class declarations and the class table

    Q ::= class C<v̄ X̄→[B_L-B_U]> ◁ N { T̄ f̄; M̄ }
    M ::= <Ȳ→[B_L-B_U]> T m(T̄ x̄) { return e; }

    A class's type parameters form one group of variables, and its
    superclass, field types and parameter bounds live in the scope of that
    group alone.  A method's type parameters form a second group, inside
    the class's: the method's bounds, argument and result types, and body
    live in the scope [method group :: [class group]]. *)

From Stdlib Require Import List.
Import ListNotations.
From VarJ Require Import Syntax.

Record mdef : Type := {
  mtparams : rng;          (* the method's type parameters Ȳ→[B_L-B_U] *)
  mret : typ;              (* result type T *)
  margs : list typ;        (* parameter types T̄ *)
  mexp : exp               (* body e; variable i < length margs is the
                              i-th parameter, variable length margs is this *)
}.

Record classdef : Type := {
  cparams : list (variance * entry);   (* v̄ X̄→[B_L-B_U] *)
  csuper : ntyp;                       (* N *)
  cfields : list (fname * typ);        (* T̄ f̄ *)
  cmethods : list (mname * mdef)       (* M̄, by name *)
}.

(** The class's type parameters as a range, without their variances. *)
Definition crng (cd : classdef) : rng := map snd (cparams cd).

(** The class table.  The soundness theorems assume it is well formed
    ([CT_ok] in [Typing.v]); nothing else is assumed about it. *)
Parameter CT : cname -> option classdef.

(** Object is not declared in the class table: it has no type parameters,
    fields or methods, and no superclass. *)
Definition Object : cname := 0.

(** The variance table: VT(C) = v̄, C's definition-site variances. *)
Definition VT (C : cname) : list variance :=
  match CT C with Some cd => map fst (cparams cd) | None => [] end.

(** Association-list lookup by name. *)
Fixpoint find {A} (x : nat) (l : list (nat * A)) : option A :=
  match l with
  | [] => None
  | (y, a) :: l' => if Nat.eqb x y then Some a else find x l'
  end.
