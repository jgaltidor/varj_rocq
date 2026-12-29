(** * Running a program with the example class table

    Compiled by scripts/check_example.sh, after [BoxOk.v].  With the class
    [Box] of [table.v.in], the expression

      new Box<Object>(new Object()).get()

    has type Object and reduces to [new Object()] in two steps: R-Invk
    replaces the call by get's body, [this.f], and R-Field reads the field.
    [box_covariant] shows Box's variance at work: Box<Box<Object>> is a
    subtype of Box<Object>.

    This file compiles only in a copy of [theories/] that has this class
    table, so an editor shows errors where it is ("Unable to locate library
    ...").  To step through it, run [make example-edit] and open
    [examples/box/build/theories/BoxRun.v] instead. *)

From Stdlib Require Import List.
Import ListNotations.
From VarJ Require Import Syntax ClassTable Variance Subtyping Lookup Wellform Typing
  Reduction Soundness BoxOk.

(** new Object() *)
Definition obj : exp := ENew 0 [] [].
(** new Box<Object>(new Object()) *)
Definition boxed : exp := ENew 1 [objT] [obj].
(** new Box<Object>(new Object()).get() *)
Definition call : exp := EInvk boxed 0 [] [].

(** ** Typing *)

Lemma ok_nil_group G : ok_rng G [].
Proof. apply W_Rng; intros [|i] l u H; discriminate. Qed.

(** Box<Object> is well formed: Object is within X's bounds. *)
Lemma ok_box : ok_t [] (TEx [] 1 [objT]).
Proof.
  apply W_T; [apply ok_nil_group|].
  apply W_N with box; try reflexivity.
  - intros [|[|i]] T H; try discriminate; injection H as <-; apply ok_obj.
  - intros [|[|i]] l u T Hb H; try discriminate.
    injection Hb as <- <-; injection H as <-.
    split; [apply ST_SE, SE_Bot|apply ST_SE, SE_Refl].
Qed.

Lemma obj_typing : typing [] [] obj objT [].
Proof.
  apply T_New with [] []; try reflexivity.
  - apply ok_obj.
  - apply F_Obj.
  - intros [|i] f U H; discriminate.
  - intros [|i] e U H; discriminate.
Qed.

Lemma boxed_typing : typing [] [] boxed (TEx [] 1 [objT]) [].
Proof.
  apply T_New with [0] [objT]; try reflexivity.
  - exact ok_box.
  - exact (F_Super 1 box [] eq_refl F_Obj).
  - intros [|[|i]] f U Hf HU; try discriminate.
    injection Hf as <-; injection HU as <-.
    exact (FT_Class 0 1 [objT] box (TVar 0) eq_refl eq_refl eq_refl).
  - intros [|[|i]] e U He HU; try discriminate.
    injection He as <-; injection HU as <-; exact obj_typing.
Qed.

(** T-Invk types the call, opening the receiver's empty group, and T-Subs
    closes it again. *)
Theorem call_typing : typing [] [] call objT [].
Proof.
  apply T_Subs with (U := objT) (Ds := [[]]).
  - apply (T_Invk [] [] boxed [] 1 [objT] 0 [] [] objT [] [] [] []); try reflexivity.
    + exact boxed_typing.
    + exact (MT_Class 0 1 [objT] box _ eq_refl eq_refl eq_refl).
    + intros [|i] P H; discriminate.
    + intros [|i] e T H; discriminate.
    + split; [intros [|j] H; discriminate|].
      split; [intros [|j] P T H; discriminate|intros R U []].
    + intros [|i] R U H; discriminate.
    + intros [|i] l u T H; discriminate.
  - apply ST_SE, SE_Refl.
  - split; [exact I|apply ok_nil_group].
  - apply ok_obj.
Qed.

(** ** Reduction *)

Lemma obj_value : value obj.
Proof. apply V_New; intros [|i] v H; discriminate. Qed.

Lemma arg_values j v : nth_error [obj] j = Some v -> value v.
Proof. destruct j as [|[|j]]; intros H; try discriminate; injection H as <-; exact obj_value. Qed.

(** new Box<Object>(new Object()).get() ↦ new Box<Object>(new Object()).f *)
Lemma call_step : step call (EField boxed 0).
Proof.
  apply (R_Invk 1 [objT] [obj] [] 0 [] (EField (EVar 0) 0) [] [] objT []); try reflexivity.
  - exact arg_values.
  - intros [|j] v H; discriminate.
  - exact (MB_Class 0 1 [objT] box _ eq_refl eq_refl eq_refl).
  - exact (MT_Class 0 1 [objT] box _ eq_refl eq_refl eq_refl).
  - intros [|j] T H; discriminate.
  - split; [intros [|j] H; discriminate|].
    split; [intros [|j] P T H; discriminate|intros R U []].
Qed.

(** new Box<Object>(new Object()).f ↦ new Object() *)
Lemma field_step : step (EField boxed 0) obj.
Proof.
  apply (R_Field 1 [objT] [obj] [0] 0 0 obj); try reflexivity.
  - exact arg_values.
  - exact (F_Super 1 box [] eq_refl F_Obj).
Qed.

Theorem call_runs : steps call obj.
Proof.
  (* Goal: steps call obj *)
  apply Steps_Step with (EField boxed 0).
  - exact call_step.
  - (* Goal: steps (EField boxed 0) obj *)
    apply Steps_Step with obj.
    + exact field_step.
    + (* Goal: steps obj obj, no steps left *)
      apply Steps_Refl.
Qed.

(** Type soundness, for this program: it never gets stuck. *)
Theorem call_sound e : steps call e -> value e \/ exists e', step e e'.
Proof. exact (type_soundness box_CT_ok call e objT call_typing). Qed.

(** ** Variance *)

(** Box<Object> <: Object, through Box's parent class, in any context. *)
Lemma box_obj G : st G (Some (TEx [] 1 [objT])) (Some objT).
Proof.
  apply ST_SE, SE_SD, (SD_Super _ 1 [objT] 0 [] box); try reflexivity; try discriminate.
  apply SD_Var; try reflexivity; intros [|i] v T U H; discriminate.
Qed.

(** Box is covariant, so Box<Box<Object>> <: Box<Object>. *)
Theorem box_covariant :
  st [] (Some (TEx [] 1 [TEx [] 1 [objT]])) (Some (TEx [] 1 [objT])).
Proof.
  apply ST_SE, SE_SD, SD_Var; try reflexivity.
  intros [|[|i]] v T U Hv HT HU; try discriminate.
  injection Hv as <-; injection HT as <-; injection HU as <-.
  apply V_Co, box_obj.
Qed.

Print Assumptions call_typing.
Print Assumptions call_runs.
Print Assumptions call_sound.
Print Assumptions box_covariant.
