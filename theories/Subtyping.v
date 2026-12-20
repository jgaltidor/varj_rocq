(** * Subtyping (Figure "Subtyping Relations" of the dissertation) *)

From Stdlib Require Import List Arith.
Import ListNotations.
From VarJ Require Import Syntax ClassTable.

(** ** Type contexts

    A context Δ is a list of groups, innermost first.  Each group is the
    range of one opened existential type, or of a class's or method's type
    parameters.  A group's bounds live in the context made of that group
    and the groups after it, so bounds may mention every variable of their
    own group: VarJ's bounds are F-bounded. *)

Definition ctx : Type := list rng.

(** Δ(X): the bounds of variable [x], moved into the scope of all of [G]. *)
Fixpoint lookup (G : ctx) (x : nat) : option entry :=
  match G with
  | [] => None
  | D :: G' =>
      if x <? length D then nth_error D x
      else option_map (emap (ren (shift (length D)))) (lookup G' (x - length D))
  end.

(** The number of variables in a list of groups. *)
Fixpoint size (Ds : list rng) : nat :=
  match Ds with [] => 0 | D :: Ds' => length D + size Ds' end.

(** ** The subtyping relations

    [sd] is definition-site subtyping ≺: on class types (SD-Super, SD-Var).
    [vsub G v T U] is v(T, U).  SD-Var applies to Object too, whose VT is
    empty, so N ≺: N holds for every class type N of the right arity.
    [se] is existential subtyping ⊏:, and [st] is subtyping <:.  Bounds are [bnd]s, so ⊥ ([None]) can appear on either
    side.

    Rule SD-X (X ≺: X) is not part of [sd]: substituting a type for X turns
    X ≺: X into a statement about existential types, which ≺: doesn't
    relate (gap 4 in [docs/references.md]).  No derivation of N ≺: N' uses
    it.  The only rule that relates a type variable by ≺: is Match, which
    uses [sdr] below. *)

Inductive sd : ctx -> ntyp -> ntyp -> Prop :=
| SD_Super G C Ts D Us cd :
    CT C = Some cd -> C <> D ->
    length Ts = length (cparams cd) ->
    sd G (nsubst (inst Ts) (csuper cd)) (D, Us) ->
    sd G (C, Ts) (D, Us)
| SD_Var G C Ts Us :
    length Ts = length (VT C) -> length Us = length (VT C) ->
    (forall i v T U, nth_error (VT C) i = Some v ->
       nth_error Ts i = Some T -> nth_error Us i = Some U -> vsub G v T U) ->
    sd G (C, Ts) (C, Us)

with vsub : ctx -> variance -> typ -> typ -> Prop :=
| V_Co G T U : st G (Some T) (Some U) -> vsub G Co T U
| V_Contra G T U : st G (Some U) (Some T) -> vsub G Contra T U
| V_Inv G T U : st G (Some T) (Some U) -> st G (Some U) (Some T) -> vsub G Inv T U
| V_Bi G T U : vsub G Bi T U

with se : ctx -> bnd -> bnd -> Prop :=
| SE_SD G D C Ts C' Us :
    sd (D :: G) (C, Ts) (C', Us) ->
    se G (Some (TEx D C Ts)) (Some (TEx D C' Us))
| SE_Refl G B : se G B B
| SE_Tran G B1 B2 B3 : se G B1 B2 -> se G B2 B3 -> se G B1 B3
| SE_Bot G B : se G None B
| SE_Pack G D D' C Us Ts :
    length Ts = length D ->
    (forall i l u T, nth_error D i = Some (l, u) -> nth_error Ts i = Some T ->
       st (D' :: G) (bsubst (pack Ts (length D')) l) (Some T)) ->
    (forall i l u T, nth_error D i = Some (l, u) -> nth_error Ts i = Some T ->
       st (D' :: G) (Some T) (bsubst (pack Ts (length D')) u)) ->
    se G (Some (TEx D' C (map (subst (pack Ts (length D'))) Us)))
         (Some (TEx D C Us))

with st : ctx -> bnd -> bnd -> Prop :=
| ST_SE G B B' : se G B B' -> st G B B'
| ST_Tran G B1 B2 B3 : st G B1 B2 -> st G B2 B3 -> st G B1 B3
| ST_LBound G x l u : lookup G x = Some (l, u) -> st G l (Some (TVar x))
| ST_UBound G x l u : lookup G x = Some (l, u) -> st G (Some (TVar x)) u.

Scheme sd_mut := Induction for sd Sort Prop
with vsub_mut := Induction for vsub Sort Prop
with se_mut := Induction for se Sort Prop
with st_mut := Induction for st Sort Prop.

Combined Scheme sub_mutind from sd_mut, vsub_mut, se_mut, st_mut.

(** ** ≺: on non-existential types R ::= N | X

    An R is represented by the type ∃∅.R: [TEx [] C Ts] or [TVar x].
    SD-X is the [TVar] case. *)

Inductive sdr : ctx -> typ -> typ -> Prop :=
| SDR_N G C Ts D Us : sd G (C, Ts) (D, Us) -> sdr G (TEx [] C Ts) (TEx [] D Us)
| SDR_X G x : sdr G (TVar x) (TVar x).
