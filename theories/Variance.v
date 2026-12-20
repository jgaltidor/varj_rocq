(** * Variance (Figures "Variance transform operator" and "Variance of
    types and ranges" of the dissertation) *)

From Stdlib Require Import List Arith.
Import ListNotations.
From VarJ Require Import Syntax ClassTable.

(** ** The variance lattice

    o is the bottom and * the top; + and - are incomparable. *)

Definition vle (v w : variance) : bool :=
  match v, w with
  | Inv, _ => true
  | _, Bi => true
  | Co, Co | Contra, Contra => true
  | _, _ => false
  end.

(** v ⊗ w, the variance transform. *)
Definition transform (v w : variance) : variance :=
  match v, w with
  | Co, _ => w
  | Contra, Co => Contra
  | Contra, Contra => Co
  | Contra, _ => w
  | Bi, _ => Bi
  | Inv, _ => Inv
  end.

(** ¬v = - ⊗ v. *)
Definition neg (v : variance) : variance := transform Contra v.

(** v ⊓ w, the greatest lower bound. *)
Definition meet (v w : variance) : variance :=
  match v, w with
  | Bi, _ => w
  | _, Bi => v
  | Co, Co => Co
  | Contra, Contra => Contra
  | _, _ => Inv
  end.

(** The transform table, checked entry by entry against the dissertation. *)
Example transform_table :
  map (fun '(v, w) => transform v w)
      [(Co, Co); (Contra, Co); (Bi, Co); (Inv, Co);
       (Co, Contra); (Contra, Contra); (Bi, Contra); (Inv, Contra);
       (Co, Bi); (Contra, Bi); (Bi, Bi); (Inv, Bi);
       (Co, Inv); (Contra, Inv); (Bi, Inv); (Inv, Inv)]
  = [Co; Contra; Bi; Inv;
     Contra; Co; Bi; Inv;
     Bi; Bi; Bi; Inv;
     Inv; Inv; Bi; Inv].
Proof. reflexivity. Qed.

(** [meet] is the greatest lower bound for [vle]. *)
Example meet_glb :
  forall v w u, vle u (meet v w) = andb (vle u v) (vle u w).
Proof. intros [] [] []; reflexivity. Qed.

(** ** var(X; φ), the variance of a type variable in a type

    [var_t x t] is var(X; t) for the variable [X] that is index [x] in
    [t]'s scope.  Under an existential's group of [n] variables, the same
    variable is index [x + n]. *)

Fixpoint var_t (x : nat) (t : typ) {struct t} : variance :=
  match t with
  | TVar y => if Nat.eqb x y then Co else Bi                    (* Var-XX, Var-XY *)
  | TEx D C Ts =>                                                (* Var-T *)
      let x' := x + length D in
      meet
        ((fix var_r (D : list entry) : variance :=              (* Var-R *)
            match D with
            | [] => Bi
            | (l, u) :: D' =>
                meet (meet (transform Contra
                              (match l with Some t => var_t x' t | None => Bi end))
                           (transform Co
                              (match u with Some t => var_t x' t | None => Bi end)))
                     (var_r D')
            end) D)
        ((fix var_n (vs : list variance) (Ts : list typ) {struct Ts} : variance :=
            match vs, Ts with                                    (* Var-N *)
            | v :: vs', T :: Ts' => meet (transform v (var_t x' T)) (var_n vs' Ts')
            | _, _ => Bi
            end) (VT C) Ts)
  end.

(** var(X; B); Var-B gives var(X; ⊥) = *. *)
Definition var_b (x : nat) (b : bnd) : variance :=
  match b with Some t => var_t x t | None => Bi end.

(** var(X; Δ) for a range [D] that is not under an existential, such as a
    method's type parameters.  Its bounds live in the scope of [D] itself,
    where [X] is index [x + length D]. *)
Definition var_rng (x : nat) (D : rng) : variance :=
  fold_right (fun e v => meet (meet (transform Contra (var_b (x + length D) (fst e)))
                                    (transform Co (var_b (x + length D) (snd e)))) v)
             Bi D.

(** mono(v̄X̄; φ) ≡ v̄ ≤ var(X̄; φ), for the group of variables X̄ that starts
    at index [k] of φ's scope. *)
Definition mono_t (k : nat) (vs : list variance) (t : typ) : Prop :=
  forall i v, nth_error vs i = Some v -> vle v (var_t (k + i) t) = true.

Definition mono_n (k : nat) (vs : list variance) (N : ntyp) : Prop :=
  mono_t k vs (TEx [] (fst N) (snd N)).

Definition mono_rng (k : nat) (vs : list variance) (D : rng) : Prop :=
  forall i v, nth_error vs i = Some v -> vle v (var_rng (k + i) D) = true.
