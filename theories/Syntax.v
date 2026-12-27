(** * VarJ syntax (Figure "VarJ Syntax" of the dissertation)

    Types use de Bruijn indices and parallel substitution.  A type
    variable is a number.  An existential type
    [TEx D C Ts], written ∃D.C<Ts> in the paper, binds the [length D]
    variables of the range [D] at once: inside [D]'s bounds and inside
    [Ts], index [i < length D] is the [i]-th variable of [D], and index
    [i >= length D] is variable [i - length D] of the enclosing scope.
    The paper's ∃∅.X is [TVar X].  A bound is [option typ], with [None]
    for ⊥. *)

From Stdlib Require Import List Arith Lia.
Import ListNotations.

(** Class, field and method names. *)
Definition cname := nat.
Definition fname := nat.
Definition mname := nat.

(** Variance annotations: +, -, o and * in the paper. *)
Inductive variance : Type := Co | Contra | Inv | Bi.

Inductive typ : Type :=
| TVar (x : nat)
| TEx (D : list (option typ * option typ)) (C : cname) (Ts : list typ).

Definition bnd : Type := option typ.
Definition entry : Type := (bnd * bnd)%type.
Definition rng : Type := list entry.

(** Non-variable types N = C<Ts>. *)
Definition ntyp : Type := (cname * list typ)%type.

(** ** Induction principle

    Rocq's generated principle gives no hypotheses for the types inside
    the lists, so we write our own. *)

(** A property of types, lifted to bounds ([bnd_prop]: ⊥ has it) and to range
    entries ([entry_prop]: both bounds have it). *)
Definition bnd_prop (P : typ -> Prop) (b : bnd) : Prop :=
  match b with None => True | Some t => P t end.

Definition entry_prop (P : typ -> Prop) (e : entry) : Prop :=
  bnd_prop P (fst e) /\ bnd_prop P (snd e).

Section TypInd.
  Variable P : typ -> Prop.
  Hypothesis HVar : forall x, P (TVar x).
  Hypothesis HEx : forall D C Ts,
    Forall (entry_prop P) D -> Forall P Ts -> P (TEx D C Ts).

  Fixpoint typ_ind' (t : typ) : P t :=
    match t with
    | TVar x => HVar x
    | TEx D C Ts =>
        HEx D C Ts
          ((fix goD (D : list entry) : Forall (entry_prop P) D :=
              match D with
              | [] => Forall_nil _
              | (l, u) :: D' =>
                  Forall_cons (l, u)
                    (conj (match l as o return bnd_prop P o with
                           | None => I | Some t => typ_ind' t end)
                          (match u as o return bnd_prop P o with
                           | None => I | Some t => typ_ind' t end))
                    (goD D')
              end) D)
          ((fix goT (Ts : list typ) : Forall P Ts :=
              match Ts with
              | [] => Forall_nil _
              | T :: Ts' => Forall_cons T (typ_ind' T) (goT Ts')
              end) Ts)
    end.
End TypInd.

(** ** Maps over bounds and range entries *)

Definition bmap (f : typ -> typ) (b : bnd) : bnd := option_map f b.

Definition emap (f : typ -> typ) (e : entry) : entry :=
  (bmap f (fst e), bmap f (snd e)).

Lemma bmap_bmap f g b : bmap f (bmap g b) = bmap (fun t => f (g t)) b.
Proof. destruct b; reflexivity. Qed.

Lemma emap_emap f g e : emap f (emap g e) = emap (fun t => f (g t)) e.
Proof. destruct e as [l u]; unfold emap; simpl; rewrite !bmap_bmap; reflexivity. Qed.

Lemma bmap_ext_P (P : typ -> Prop) (f g : typ -> typ) b :
  bnd_prop P b -> (forall t, P t -> f t = g t) -> bmap f b = bmap g b.
Proof. destruct b; simpl; intros; f_equal; auto. Qed.

Lemma map_ext_P (P : typ -> Prop) (f g : typ -> typ) ts :
  Forall P ts -> (forall t, P t -> f t = g t) -> map f ts = map g ts.
Proof.
  intros H Hfg; induction H; simpl; f_equal; auto.
Qed.

Lemma map_emap_ext_P (P : typ -> Prop) (f g : typ -> typ) D :
  Forall (entry_prop P) D -> (forall t, P t -> f t = g t) ->
  map (emap f) D = map (emap g) D.
Proof.
  intros H Hfg; induction H as [|[l u] D [Hl Hu] _ IH]; simpl; f_equal; auto.
  unfold emap; simpl; f_equal; eapply bmap_ext_P; eauto.
Qed.

(** ** Renaming and substitution *)

(** [upren n ξ] is [ξ] lifted under a binder of [n] variables. *)
Definition upren (n : nat) (ξ : nat -> nat) (i : nat) : nat :=
  if i <? n then i else n + ξ (i - n).

Fixpoint ren (ξ : nat -> nat) (t : typ) {struct t} : typ :=
  match t with
  | TVar x => TVar (ξ x)
  | TEx D C Ts =>
      TEx (map (fun e => (option_map (ren (upren (length D) ξ)) (fst e),
                          option_map (ren (upren (length D) ξ)) (snd e))) D)
          C (map (ren (upren (length D) ξ)) Ts)
  end.

Lemma ren_TEx ξ D C Ts :
  ren ξ (TEx D C Ts) =
  TEx (map (emap (ren (upren (length D) ξ))) D) C
      (map (ren (upren (length D) ξ)) Ts).
Proof. reflexivity. Qed.

(** [shift n] adds [n] to every free variable: weakening by [n] variables. *)
Definition shift (n : nat) : nat -> nat := fun i => n + i.

(** [up n σ] is [σ] lifted under a binder of [n] variables. *)
Definition up (n : nat) (σ : nat -> typ) (i : nat) : typ :=
  if i <? n then TVar i else ren (shift n) (σ (i - n)).

Fixpoint subst (σ : nat -> typ) (t : typ) {struct t} : typ :=
  match t with
  | TVar x => σ x
  | TEx D C Ts =>
      TEx (map (fun e => (option_map (subst (up (length D) σ)) (fst e),
                          option_map (subst (up (length D) σ)) (snd e))) D)
          C (map (subst (up (length D) σ)) Ts)
  end.

Lemma subst_TEx σ D C Ts :
  subst σ (TEx D C Ts) =
  TEx (map (emap (subst (up (length D) σ))) D) C
      (map (subst (up (length D) σ)) Ts).
Proof. reflexivity. Qed.

(** ** The σ-calculus equations *)

Ltac ltb_cases :=
  repeat match goal with
  | |- context [?a <? ?b] => destruct (Nat.ltb_spec a b)
  end.

Lemma upren_ext n ξ ζ :
  (forall i, ξ i = ζ i) -> forall i, upren n ξ i = upren n ζ i.
Proof. intros H i; unfold upren; ltb_cases; auto. Qed.

Lemma ren_ext t : forall ξ ζ, (forall i, ξ i = ζ i) -> ren ξ t = ren ζ t.
Proof.
  induction t as [x|D C Ts HD HTs] using typ_ind'; intros ξ ζ H.
  - simpl; f_equal; auto.
  - rewrite !ren_TEx; f_equal.
    + eapply map_emap_ext_P; eauto; intros t Ht; apply Ht, upren_ext, H.
    + eapply map_ext_P; eauto; intros t Ht; apply Ht, upren_ext, H.
Qed.

Lemma up_ext n σ τ :
  (forall i, σ i = τ i) -> forall i, up n σ i = up n τ i.
Proof. intros H i; unfold up; ltb_cases; auto; rewrite H; auto. Qed.

Lemma subst_ext t : forall σ τ, (forall i, σ i = τ i) -> subst σ t = subst τ t.
Proof.
  induction t as [x|D C Ts HD HTs] using typ_ind'; intros σ τ H.
  - simpl; auto.
  - rewrite !subst_TEx; f_equal.
    + eapply map_emap_ext_P; eauto; intros t Ht; apply Ht, up_ext, H.
    + eapply map_ext_P; eauto; intros t Ht; apply Ht, up_ext, H.
Qed.

Lemma upren_upren n ξ ζ i :
  upren n ζ (upren n ξ i) = upren n (fun j => ζ (ξ j)) i.
Proof.
  unfold upren; ltb_cases; try lia; f_equal; f_equal; lia.
Qed.

Lemma ren_ren t : forall ξ ζ, ren ζ (ren ξ t) = ren (fun i => ζ (ξ i)) t.
Proof.
  induction t as [x|D C Ts HD HTs] using typ_ind'; intros ξ ζ.
  - reflexivity.
  - rewrite !ren_TEx, length_map, !map_map; f_equal.
    + erewrite map_ext by (intros; apply emap_emap).
      eapply map_emap_ext_P; eauto; intros t Ht; rewrite Ht; apply ren_ext, upren_upren.
    + eapply map_ext_P; eauto; intros t Ht; rewrite Ht; apply ren_ext, upren_upren.
Qed.

Lemma up_upren n σ ξ i : up n σ (upren n ξ i) = up n (fun j => σ (ξ j)) i.
Proof.
  unfold up, upren; ltb_cases; try lia; auto.
  f_equal; f_equal; lia.
Qed.

Lemma subst_ren t : forall ξ σ, subst σ (ren ξ t) = subst (fun i => σ (ξ i)) t.
Proof.
  induction t as [x|D C Ts HD HTs] using typ_ind'; intros ξ σ.
  - reflexivity.
  - rewrite ren_TEx, !subst_TEx, length_map, !map_map; f_equal.
    + erewrite map_ext by (intros; apply emap_emap).
      eapply map_emap_ext_P; eauto; intros t Ht; rewrite Ht; apply subst_ext, up_upren.
    + eapply map_ext_P; eauto; intros t Ht; rewrite Ht; apply subst_ext, up_upren.
Qed.

Lemma ren_up n σ ξ i :
  ren (upren n ξ) (up n σ i) = up n (fun j => ren ξ (σ j)) i.
Proof.
  unfold up; ltb_cases.
  - simpl; unfold upren; ltb_cases; auto; lia.
  - rewrite !ren_ren; apply ren_ext; intros j; unfold upren, shift; ltb_cases; try lia.
    f_equal; f_equal; lia.
Qed.

Lemma ren_subst t : forall σ ξ, ren ξ (subst σ t) = subst (fun i => ren ξ (σ i)) t.
Proof.
  induction t as [x|D C Ts HD HTs] using typ_ind'; intros σ ξ.
  - reflexivity.
  - rewrite subst_TEx, ren_TEx, subst_TEx, length_map, !map_map; f_equal.
    + erewrite map_ext by (intros; apply emap_emap).
      eapply map_emap_ext_P; eauto; intros t Ht; rewrite Ht; apply subst_ext, ren_up.
    + eapply map_ext_P; eauto; intros t Ht; rewrite Ht; apply subst_ext, ren_up.
Qed.

Lemma subst_up n σ τ i :
  subst (up n τ) (up n σ i) = up n (fun j => subst τ (σ j)) i.
Proof.
  unfold up at 2; ltb_cases.
  - simpl; unfold up; ltb_cases; auto; lia.
  - unfold up at 2; ltb_cases; [lia|].
    rewrite subst_ren, ren_subst; apply subst_ext; intros j.
    unfold up, shift; ltb_cases; try lia.
    f_equal; f_equal; lia.
Qed.

Lemma subst_subst t : forall σ τ,
  subst τ (subst σ t) = subst (fun i => subst τ (σ i)) t.
Proof.
  induction t as [x|D C Ts HD HTs] using typ_ind'; intros σ τ.
  - reflexivity.
  - rewrite !subst_TEx, length_map, !map_map; f_equal.
    + erewrite map_ext by (intros; apply emap_emap).
      eapply map_emap_ext_P; eauto; intros t Ht; rewrite Ht; apply subst_ext, subst_up.
    + eapply map_ext_P; eauto; intros t Ht; rewrite Ht; apply subst_ext, subst_up.
Qed.

Lemma up_var n i : up n TVar i = TVar i.
Proof. unfold up, shift; ltb_cases; simpl; f_equal; lia. Qed.

Lemma up_ren_var n ξ i : up n (fun j => TVar (ξ j)) i = TVar (upren n ξ i).
Proof. unfold up, upren, shift; ltb_cases; reflexivity. Qed.

Lemma ren_as_subst t : forall ξ, ren ξ t = subst (fun i => TVar (ξ i)) t.
Proof.
  induction t as [x|D C Ts HD HTs] using typ_ind'; intros ξ.
  - reflexivity.
  - rewrite ren_TEx, subst_TEx; f_equal.
    + eapply map_emap_ext_P; eauto; intros t Ht; rewrite Ht.
      apply subst_ext; intros; rewrite up_ren_var; reflexivity.
    + eapply map_ext_P; eauto; intros t Ht; rewrite Ht.
      apply subst_ext; intros; rewrite up_ren_var; reflexivity.
Qed.

Lemma subst_var t : subst TVar t = t.
Proof.
  induction t as [x|D C Ts HD HTs] using typ_ind'.
  - reflexivity.
  - rewrite subst_TEx; f_equal.
    + transitivity (map (emap (fun t => t)) D).
      * eapply map_emap_ext_P; eauto; intros t Ht.
        rewrite (subst_ext _ _ TVar) by (intros; apply up_var); exact Ht.
      * rewrite <- (map_id D) at 2; apply map_ext; intros [[l|] [u|]]; reflexivity.
    + rewrite <- (map_id Ts) at 2; eapply map_ext_P; eauto.
      intros t Ht; rewrite (subst_ext _ _ TVar) by (intros; apply up_var); exact Ht.
Qed.

(** ** Lifted to bounds, entries and class types *)

Definition bsubst σ (b : bnd) : bnd := bmap (subst σ) b.
Definition esubst σ (e : entry) : entry := emap (subst σ) e.
Definition nsubst σ (N : ntyp) : ntyp := (fst N, map (subst σ) (snd N)).

Lemma bsubst_bsubst σ τ b :
  bsubst τ (bsubst σ b) = bsubst (fun i => subst τ (σ i)) b.
Proof. destruct b; simpl; f_equal; apply subst_subst. Qed.

Lemma bsubst_ext σ τ b : (forall i, σ i = τ i) -> bsubst σ b = bsubst τ b.
Proof. destruct b; simpl; intros; f_equal; auto using subst_ext. Qed.

(** ** Instantiating a group of bound variables *)

(** [inst Ts] replaces variable [i] by the [i]-th type of [Ts].  Used for
    class type parameters, whose scope is closed. *)
Definition inst (Ts : list typ) (i : nat) : typ := nth i Ts (TVar i).

(** [pack Ts k] replaces the variables of a group of [length Ts] by [Ts],
    and moves the variables outside the group under a new group of [k]
    variables.  It is the substitution [Ts/X] of rule SE-Pack. *)
Definition pack (Ts : list typ) (k : nat) (i : nat) : typ :=
  if i <? length Ts then nth i Ts (TVar 0) else TVar (i - length Ts + k).

(** [closed_at n t]: [t]'s free variables are all below [n]. *)
Definition closed_at (n : nat) (t : typ) : Prop :=
  forall σ τ, (forall i, i < n -> σ i = τ i) -> subst σ t = subst τ t.

Definition closed_b (n : nat) (b : bnd) : Prop :=
  match b with None => True | Some t => closed_at n t end.

Lemma subst_inst_closed n Ts t σ :
  length Ts = n -> closed_at n t ->
  subst σ (subst (inst Ts) t) = subst (inst (map (subst σ) Ts)) t.
Proof.
  intros Hlen Hc; rewrite subst_subst; apply Hc; intros i Hi; unfold inst.
  rewrite (nth_indep (map (subst σ) Ts) _ (subst σ (TVar i))) by (rewrite length_map; lia).
  rewrite map_nth; reflexivity.
Qed.

(** The key commutation for rule SE-Pack: substituting under the new
    group after packing is packing after substituting under the old one. *)
Lemma subst_pack Ts k σ t :
  subst (up k σ) (subst (pack Ts k) t) =
  subst (pack (map (subst (up k σ)) Ts) k) (subst (up (length Ts) σ) t).
Proof.
  rewrite !subst_subst; apply subst_ext; intros i.
  unfold pack at 1; unfold up at 3; ltb_cases.
  - simpl; unfold pack; rewrite length_map; ltb_cases; try lia.
    rewrite (nth_indep (map (subst (up k σ)) Ts) _ (subst (up k σ) (TVar 0)))
      by (rewrite length_map; lia).
    rewrite map_nth; reflexivity.
  - simpl; unfold up at 1; ltb_cases; [lia|].
    replace (i - length Ts + k - k) with (i - length Ts) by lia.
    rewrite subst_ren, ren_as_subst; apply subst_ext; intros j.
    unfold pack, shift; rewrite length_map; ltb_cases; try lia.
    f_equal; lia.
Qed.


(** [cons_n Ts σ] sends variable [i < length Ts] to the [i]-th type of [Ts],
    and variable [length Ts + j] to [σ j]: it instantiates the innermost
    group of variables with [Ts]. *)
Definition cons_n (Ts : list typ) (σ : nat -> typ) (i : nat) : typ :=
  if i <? length Ts then nth i Ts (TVar 0) else σ (i - length Ts).

(** An occurrence test on types, lifted to bounds ([bnd_occurs]: false for ⊥) and
    to range entries ([entry_occurs]: true if it holds for either bound). *)
Definition bnd_occurs (f : typ -> bool) (b : bnd) : bool :=
  match b with Some t => f t | None => false end.

Definition entry_occurs (f : typ -> bool) (e : entry) : bool := orb (bnd_occurs f (fst e)) (bnd_occurs f (snd e)).

(** [occurs x t]: variable [x] is free in [t]. *)
Fixpoint occurs (x : nat) (t : typ) {struct t} : bool :=
  match t with
  | TVar y => Nat.eqb x y
  | TEx D C Ts =>
      let x' := x + length D in
      orb (existsb (entry_occurs (occurs x')) D) (existsb (occurs x') Ts)
  end.

(** ** Method type arguments

    P ::= T | ★, where ★ asks for the argument to be inferred. *)

Inductive ptyp : Type := PInfer | PTyp (T : typ).

Definition pmap (f : typ -> typ) (P : ptyp) : ptyp :=
  match P with PInfer => PInfer | PTyp T => PTyp (f T) end.

(** ** Expressions

    e ::= x | e.f | e.<Ps>m(es) | new C<Ts>(es).  An expression variable is
    an index into the variable environment: in a method body, the method's
    parameters in order, then [this].  Expressions bind no type variables,
    so every type inside an expression lives in the scope the expression
    is typed in. *)

Inductive exp : Type :=
| EVar (n : nat)
| EField (e : exp) (f : fname)
| EInvk (e : exp) (m : mname) (Ps : list ptyp) (es : list exp)
| ENew (C : cname) (Ts : list typ) (es : list exp).

(** Values: v ::= new C<Ts>(vs). *)
Inductive value : exp -> Prop :=
| V_New C Ts vs :
    (forall i v, nth_error vs i = Some v -> value v) ->
    value (ENew C Ts vs).

(** A first proof to step through.  The comments give the goal at each
    point, and say how to read a tactic proof: backward, from the goal
    toward what may be assumed.  [docs/stepping-through-proofs.md] explains
    it further. *)
Lemma value_new_cons
  (* If *)
  (C : cname) (Ts : list typ) (v : exp) (vs : list exp)
  (Hv : value v)
  (Hvs : value (ENew C Ts vs))
  :
  (* Then *)
  value (ENew C Ts (v :: vs)).
Proof.
  (* Goal: value (ENew C Ts (v :: vs)) *)
  apply V_New.
  (* [apply V_New] matched the conclusion of rule [V_New] against the goal
     and left its premise as the goal:
       forall (i : nat) (v0 : exp), nth_error (v :: vs) i = Some v0 -> value v0 *)
  intros i v' Hi.
  (* Take any i and v' (the v0 above), with
     Hi : nth_error (v :: vs) i = Some v'.  Goal: value v' *)
  destruct i as [|i].
  - (* Case i = 0: Hi says the head v is v'. *)
    cbn in Hi.            (* Hi : Some v = Some v' *)
    injection Hi as Hi.   (* Hi : v = v' *)
    rewrite <- Hi.        (* Goal: value v *)
    exact Hv.             (* which is Hv: this goal is done *)
  - (* Case i = S i: Hi says v' is element i of the tail vs. *)
    cbn in Hi.            (* Hi : nth_error vs i = Some v' *)
    inversion Hvs as [C' Ts' vs' Hall].
    (* Hvs could only come from rule V_New, so its premise holds:
         Hall : forall (i : nat) (v : exp), nth_error vs i = Some v -> value v
       inversion also adds the equations it used, H : C' = C,
       H0 : Ts' = Ts and H1 : vs' = vs. *)
    subst.                (* subst uses up those equations *)
    apply (Hall i).       (* Hall reduces the goal to: nth_error vs i = Some v' *)
    exact Hi.             (* which is Hi; no goals are left *)
Qed.

(** Substituting types for the type variables inside an expression. *)
Fixpoint etsubst (σ : nat -> typ) (e : exp) : exp :=
  match e with
  | EVar n => EVar n
  | EField e f => EField (etsubst σ e) f
  | EInvk e m Ps es => EInvk (etsubst σ e) m (map (pmap (subst σ)) Ps) (map (etsubst σ) es)
  | ENew C Ts es => ENew C (map (subst σ) Ts) (map (etsubst σ) es)
  end.

(** Renaming the type variables inside an expression. *)
Fixpoint eren (ξ : nat -> nat) (e : exp) : exp :=
  match e with
  | EVar n => EVar n
  | EField e f => EField (eren ξ e) f
  | EInvk e m Ps es => EInvk (eren ξ e) m (map (pmap (ren ξ)) Ps) (map (eren ξ) es)
  | ENew C Ts es => ENew C (map (ren ξ) Ts) (map (eren ξ) es)
  end.

(** Substituting expressions for expression variables: variable [i] becomes
    the [i]-th expression of [vs].  Used in rule R-Invk with closed values,
    so no variable can be captured. *)
Fixpoint evsubst (vs : list exp) (e : exp) : exp :=
  match e with
  | EVar n => nth n vs (EVar n)
  | EField e f => EField (evsubst vs e) f
  | EInvk e m Ps es => EInvk (evsubst vs e) m Ps (map (evsubst vs) es)
  | ENew C Ts es => ENew C Ts (map (evsubst vs) es)
  end.
