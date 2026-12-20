(** * Typing (Figures "Expression Typing and Auxiliary Functions For
    Wildcard Capture" and "Class and Method Typing" of the dissertation)

    [typing G Γ e T Ds] is Δ; Γ ⊢ e : T | Δ'.  [Ds] lists the groups that
    typing [e] opens, innermost first, and [T] lives in [Ds ++ G]. *)

From Stdlib Require Import List Arith Bool.
Import ListNotations.
From VarJ Require Import Syntax ClassTable Variance Subtyping Lookup Wellform.

(** ** Combining contexts in T-Invk

    T-Invk opens the receiver's group and each argument's group, giving the
    paper's Δ', Δ̄.  In the output, the receiver's group is outermost, then
    the arguments' groups in order, so the last argument's group is
    innermost.  Each group, and each type that lived just inside it, is
    renamed to its new place. *)

(** The group an expression's type opens, and its body ∃∅.R. *)
Definition grp (T : typ) : rng :=
  match T with TEx D _ _ => D | TVar _ => [] end.
Definition body (T : typ) : typ :=
  match T with TEx _ C Ts => TEx [] C Ts | TVar x => TVar x end.
Definition glen (T : typ) : nat := length (grp T).

Fixpoint argsz (Tas : list typ) : nat :=
  match Tas with [] => 0 | T :: Tas' => glen T + argsz Tas' end.

(** The argument groups, each moved past the [base] variables before it. *)
Fixpoint place_groups (base : nat) (Tas : list typ) : list rng :=
  match Tas with
  | [] => []
  | T :: Tas' =>
      place_groups (base + glen T) Tas' ++
      [map (emap (ren (upren (glen T) (shift base)))) (grp T)]
  end.

Definition out (D : rng) (Tas : list typ) : list rng :=
  place_groups (length D) Tas ++ [D].

Definition osize (D : rng) (Tas : list typ) : nat := argsz Tas + length D.

(** Where a variable of the receiver's scope (its group, then [G]) lands. *)
Definition place_rcv (D : rng) (Tas : list typ) (x : nat) : nat :=
  if x <? length D then argsz Tas + x else osize D Tas + (x - length D).

(** Where a variable of argument [i]'s scope lands. *)
Definition place_arg (D : rng) (Tas : list typ) (i x : nat) : nat :=
  let n := glen (nth i Tas (TVar 0)) in
  if x <? n then argsz (skipn (S i) Tas) + x else osize D Tas + (x - n).

(** The arguments' bodies R̄, placed in the output context. *)
Definition arg_bodies (D : rng) (Tas : list typ) : list typ :=
  map (fun i => ren (place_arg D Tas i) (body (nth i Tas (TVar 0)))) (seq 0 (length Tas)).

(** [T̄/Ȳ] for a method signature found in the receiver's scope: the
    method's group is instantiated with [Tms], and the receiver's scope is
    placed in the output context. *)
Definition minst (D : rng) (Tas Tms : list typ) : nat -> typ :=
  cons_n Tms (fun x => TVar (place_rcv D Tas x)).

(** ** Sift and Match

    sift(R̄; Ū; Ȳ) keeps the pairs (Rᵢ, Uᵢ) in which every Y that occurs in
    Uᵢ is pinned: it is a type argument of Uᵢ's class, at an invariant
    parameter.  The paper keeps a pair when every such Y occurs invariantly
    (var(Y; Uᵢ) = o); that lets typing and R-Invk infer type arguments that
    aren't equivalent (deviation 9 in [docs/rules.md], gap 7 in
    [docs/references.md]).  [n] is the number of Ȳ, the innermost group of
    [Uᵢ]'s scope.  A function: exactly one of Sift-Add and Sift-Skip
    applies to each pair. *)

Definition veqb (v w : variance) : bool :=
  match v, w with
  | Co, Co | Contra, Contra | Inv, Inv | Bi, Bi => true
  | _, _ => false
  end.

(** [is_var y T]: [T] is the variable [y]. *)
Definition is_var (y : nat) (T : typ) : bool :=
  match T with TVar x => Nat.eqb x y | TEx _ _ _ => false end.

(** Variable [j] of [U]'s scope is pinned in [U] = ∃Δ.C<T̄>: some Tₖ is [j]
    (index [length Δ + j] under Δ), and C is invariant in its k-th
    parameter. *)
Definition pinned (j : nat) (U : typ) : bool :=
  match U with
  | TEx D C Ts =>
      existsb (fun vT => veqb (fst vT) Inv && is_var (length D + j) (snd vT))
              (combine (VT C) Ts)
  | TVar _ => false
  end.

Definition keep (n : nat) (U : typ) : bool :=
  forallb (fun j => implb (occurs j U) (pinned j U)) (seq 0 n).

Definition sift (n : nat) (RUs : list (typ * typ)) : list (typ * typ) :=
  filter (fun RU => keep n (snd RU)) RUs.

(** match(R̄; ∃Δ̄.R̄'; P̄; Ȳ; T̄) for the sifted pairs [RUs].  [θ] is [T̄/Ȳ]
    on the scope of the Uᵢ minus their own groups, and [lift] moves an
    explicit Pᵢ into the scope of the Tᵢ.  Each Uᵢ = ∃Δᵢ.R'ᵢ gets its own
    instantiation T̄'ᵢ of Δᵢ.  As in the paper, ≺: is checked in the empty
    context.  The paper's freshness condition on T̄, T̄' is automatic. *)
Definition matches (Ps : list ptyp) (Tms : list typ) (lift : typ -> typ)
                   (θ : nat -> typ) (RUs : list (typ * typ)) : Prop :=
  (forall j, nth_error Ps j = Some PInfer ->
     exists R U, In (R, U) RUs /\ occurs (glen U + j) (body U) = true) /\
  (forall i P T, nth_error Ps i = Some (PTyp P) -> nth_error Tms i = Some T -> T = lift P) /\
  (forall R U, In (R, U) RUs ->
     exists Ts', length Ts' = glen U /\ sdr [] R (subst (cons_n Ts' θ) (body U))).

(** ** Expression typing *)

Inductive typing : ctx -> list typ -> exp -> typ -> list rng -> Prop :=
| T_Var G Γ n T :
    nth_error Γ n = Some T ->
    typing G Γ (EVar n) T []
| T_New G Γ C Ts fs Us es :
    ok_t G (TEx [] C Ts) ->
    fields C fs ->
    length Us = length fs -> length es = length fs ->
    (forall i f U, nth_error fs i = Some f -> nth_error Us i = Some U -> ftype f (C, Ts) U) ->
    (forall i e U, nth_error es i = Some e -> nth_error Us i = Some U -> typing G Γ e U []) ->
    typing G Γ (ENew C Ts es) (TEx [] C Ts) []
| T_Field G Γ e f D C Ts T :
    typing G Γ e (TEx D C Ts) [] ->
    ftype f (C, Ts) T ->
    typing G Γ (EField e f) T [D]
| T_Subs G Γ e U T Ds :
    typing G Γ e U Ds ->
    st (Ds ++ G) (Some U) (Some (ren (shift (size Ds)) T)) ->
    ok_ctx G Ds ->
    ok_t G T ->
    typing G Γ e T []
| T_Invk G Γ e D C Ts m Dm Us U Ps es Tas Tms :
    typing G Γ e (TEx D C Ts) [] ->
    mtype m (C, Ts) (Dm, Us, U) ->
    (forall i P, nth_error Ps i = Some P -> ok_p G P) ->
    length Ps = length Dm -> length Tms = length Dm ->
    length Tas = length es -> length Us = length es ->
    (forall i ei Ti, nth_error es i = Some ei -> nth_error Tas i = Some Ti ->
       typing G Γ ei Ti []) ->
    matches Ps Tms (ren (shift (osize D Tas))) (minst D Tas Tms)
            (sift (length Dm) (combine (arg_bodies D Tas) Us)) ->
    (forall i R Ui, nth_error (arg_bodies D Tas) i = Some R -> nth_error Us i = Some Ui ->
       st (out D Tas ++ G) (Some R) (Some (subst (minst D Tas Tms) Ui))) ->
    (forall i l u T, nth_error Dm i = Some (l, u) -> nth_error Tms i = Some T ->
       st (out D Tas ++ G) (bsubst (minst D Tas Tms) l) (Some T) /\
       st (out D Tas ++ G) (Some T) (bsubst (minst D Tas Tms) u)) ->
    typing G Γ (EInvk e m Ps es) (subst (minst D Tas Tms) U) (out D Tas).

(** ** Method and class typing *)

(** The class's own type ∃∅.C<X̄>, for a class with [n] parameters whose
    group starts at index [k]. *)
Definition self_type (C : cname) (k n : nat) : typ :=
  TEx [] C (map (fun i => TVar (k + i)) (seq 0 n)).

(** override(m; N; <Δ>Ūs→U): Over-Def and Over-Undef together. *)
Definition override (m : mname) (N : ntyp) (s : msig) : Prop :=
  forall s', mtype m N s' -> s' = s.

(** M OK IN C (W-Meth).  The class's group is [crng cd]; the method's group
    [Dm] sits inside it, so the class's X̄ start at index [length Dm]. *)
Definition method_ok (C : cname) (cd : classdef) (m : mname) (md : mdef) : Prop :=
  let Dm := mtparams md in
  let G := [Dm; crng cd] in
  let vs := map fst (cparams cd) in
  ok_rng [crng cd] Dm /\
  ok_t G (mret md) /\
  (forall i T, nth_error (margs md) i = Some T -> ok_t G T) /\
  override m (csuper cd) (sig_of md) /\
  (forall i T, nth_error (margs md) i = Some T -> mono_t (length Dm) (map neg vs) T) /\
  mono_rng 0 (map neg vs) Dm /\
  mono_t (length Dm) vs (mret md) /\
  typing G (margs md ++ [self_type C (length Dm) (length (cparams cd))])
         (mexp md) (mret md) [].

(** Q OK (W-Cls). *)
Definition class_ok (C : cname) (cd : classdef) : Prop :=
  let vs := map fst (cparams cd) in
  mono_n 0 vs (csuper cd) /\
  (forall f T, In (f, T) (cfields cd) -> mono_t 0 vs T) /\
  ok_rng [] (crng cd) /\
  ok_n [crng cd] (fst (csuper cd)) (snd (csuper cd)) /\
  (forall f T, In (f, T) (cfields cd) -> ok_t [crng cd] T) /\
  (forall m md, In (m, md) (cmethods cd) -> method_ok C cd m md).

(** The direct-superclass relation, for the acyclicity condition. *)
Definition superclass (D C : cname) : Prop :=
  exists cd, CT C = Some cd /\ fst (csuper cd) = D.

(** The class table is well formed.  Beyond W-Cls for every class, this
    states what the paper assumes of class tables, as FJ does: Object is
    not declared, the class hierarchy has no cycles, and no class declares
    a field with the name of a field it inherits or declares twice (the
    dissertation forbids this in a footnote on p. 92).  As in FJ, a class
    doesn't declare two methods with the same name; it may override an
    inherited one. *)
Definition CT_ok : Prop :=
  CT Object = None /\
  (forall C cd, CT C = Some cd -> class_ok C cd) /\
  (forall C, Acc superclass C) /\
  (forall C fs, fields C fs -> NoDup fs) /\
  (forall C cd, CT C = Some cd -> NoDup (map fst (cmethods cd))).
