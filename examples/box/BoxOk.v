(** * The example class table is well formed

    Compiled by scripts/check_example.sh, in a copy of [theories/] whose
    class table is the one in [table.v.in]: a covariant class with a field
    and a getter.  It proves [CT_ok] for that table, so the soundness
    theorems hold for it with no assumptions left: [CT_ok] is not a
    hypothesis that only an empty class table meets.

    This file compiles only in a copy of [theories/] that has this class
    table, so an editor shows errors where it is ("Unable to locate library
    ...").  To step through it, run [make example-edit] and open
    [examples/box/build/theories/BoxOk.v] instead. *)

From Stdlib Require Import List Arith Lia.
Import ListNotations.
From VarJ Require Import Syntax ClassTable Variance Subtyping Lookup Wellform Typing
  Reduction Soundness.

Definition objT : typ := TEx [] 0 [].

Lemma ok_obj G : ok_t G objT.
Proof.
  apply W_T.
  - apply W_Rng; intros i l u H; destruct i; discriminate.
  - apply W_Obj.
Qed.

(** X→[⊥-Object] is a well-formed range. *)
Lemma box_rng_ok : ok_rng [] (crng box).
Proof.
  apply W_Rng; intros i l u H; destruct i as [|[|i]]; try discriminate;
    cbn in H; injection H as <- <-.
  - apply W_B.
  - apply W_Some, ok_obj.
  - exists None, (Some objT); split; [apply UB_Bot|split; [apply UB_Ex|apply SE_Bot]].
  - apply ST_SE, SE_Bot.
Qed.

Lemma fields_box : forall fs, fields 1 fs -> fs = [0].
Proof.
  intros fs H; inversion H as [|C cd gs Hc Hf]; subst; cbn in Hc; injection Hc as <-.
  cbn in Hf; inversion Hf; subst; [reflexivity|discriminate].
Qed.

Lemma no_mtype_obj m s : ~ mtype m (Object, []) s.
Proof. intros H; inversion H; discriminate. Qed.

(** get is well typed, and X occurs covariantly in its result type. *)
Lemma box_method_ok : method_ok 1 box 0
  {| mtparams := []; mret := TVar 0; margs := []; mexp := EField (EVar 0) 0 |}.
Proof.
  constructor; cbn.
  - (* the method has no type parameters *)
    apply W_Rng; intros i l u H; destruct i; discriminate.
  - (* its result type X is well formed *)
    apply W_X; discriminate.
  - (* it has no arguments *)
    intros [|i] T H; discriminate.
  - (* Object has no methods, so get overrides nothing *)
    intros s H; exfalso; exact (no_mtype_obj _ _ H).
  - intros [|i] T H; discriminate.
  - intros [|i] v H; cbn in H; [inversion H; reflexivity|destruct i; discriminate].
  - intros [|i] v H; cbn in H; [inversion H; reflexivity|destruct i; discriminate].
  - (* this.f : X.  T-Field opens the empty group of this's type ∃∅.Box<X>,
       and T-Subs closes it again. *)
    apply T_Subs with (U := TVar 0) (Ds := [[]]).
    + eapply T_Field with (D := []) (C := 1) (Ts := [TVar 0]).
      * apply T_Var; reflexivity.
      * exact (FT_Class 0 1 [TVar 0] box (TVar 0) eq_refl eq_refl eq_refl).
    + apply ST_SE, SE_Refl.
    + split; [exact I|apply W_Rng; intros i l u H; destruct i; discriminate].
    + apply W_X; discriminate.
Qed.

Lemma box_ok : class_ok 1 box.
Proof.
  constructor; cbn.
  - (* the parent type Object is in a covariant position *)
    intros [|i] v H; cbn in H; [inversion H; reflexivity|destruct i; discriminate].
  - (* so is the field type X *)
    intros f T [H|[]]; injection H as <- <-; intros [|i] v H;
      cbn in H; [inversion H; reflexivity|destruct i; discriminate].
  - exact box_rng_ok.
  - apply W_Obj.
  - intros f T [H|[]]; injection H as <- <-; apply W_X; discriminate.
  - intros m md [H|[]]; injection H as <- <-; exact box_method_ok.
Qed.

Lemma superclass_inv D C : superclass D C -> C = 1 /\ D = 0.
Proof.
  intros [cd [Hc Hd]]; destruct C as [|[|C]]; try discriminate.
  injection Hc as <-; split; [reflexivity|exact (eq_sym Hd)].
Qed.

Theorem box_CT_ok : CT_ok.
Proof.
  split; [reflexivity|].
  split; [intros [|[|C]] cd H; try discriminate; injection H as <-; exact box_ok|].
  split.
  - assert (H0 : Acc superclass 0)
      by (constructor; intros y Hy; apply superclass_inv in Hy as [Hy _]; discriminate).
    intros C; constructor; intros D HD; apply superclass_inv in HD as [_ ->]; exact H0.
  - split.
    + intros C fs H; destruct C as [|[|C]].
      * inversion H; [constructor|discriminate].
      * rewrite (fields_box _ H); repeat constructor; intros [].
      * inversion H; discriminate.
    + intros [|[|C]] cd H; try discriminate; injection H as <-.
      repeat constructor; intros [].
Qed.

(** The soundness theorems, for this class table. *)
Theorem box_progress e T Ds : typing [] [] e T Ds -> value e \/ exists e', step e e'.
Proof. exact (progress_holds box_CT_ok e T Ds). Qed.

Theorem box_subject_reduction e e' T :
  typing [] [] e T [] -> step e e' -> typing [] [] e' T [].
Proof. exact (subject_reduction_holds box_CT_ok e e' T). Qed.

Print Assumptions box_progress.
Print Assumptions box_subject_reduction.
