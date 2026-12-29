(** * The example class table is well formed

    This proves [CT_ok] for the class table in [table.v.in], so the
    soundness theorems hold for it with no assumptions left: [CT_ok] is not
    a hypothesis that only an empty class table meets.  It then applies them
    to the program of [BoxRun.v], which is the file to read first; this one
    is mostly bookkeeping.

    Compiled by scripts/check_example.sh, in a copy of [theories/] that has
    this class table.  It compiles only there, so an editor shows errors
    where it is ("Unable to locate library ...").  To step through it, run
    [make example-edit] and open [examples/box/build/theories/BoxOk.v]
    instead. *)

From Stdlib Require Import List Arith Lia.
Import ListNotations.
From VarJ Require Import Syntax ClassTable Variance Subtyping Lookup Wellform Typing
  Reduction Soundness BoxRun.

(** ** Methods *)

Lemma no_mtype_obj m s : ~ mtype m (0, []) s.
Proof. intros H; inversion H; discriminate. Qed.

(** Box's and Cell's get, for a class with one parameter X whose field [f]
    has type X. *)
Lemma get_ok C cd v f : CT C = Some cd -> cparams cd = [(v, (None, Some objectT))] ->
  csuper cd = (0, []) -> find f (cfields cd) = Some (TVar 0) -> vle v Co = true ->
  method_ok C cd m_get
    {| mtparams := []; mret := TVar 0; margs := []; mexp := EField (EVar 0) f |}.
Proof.
  intros HC Hp Hs Hf Hv.
  assert (HX : ok_t [[]; crng cd] (TVar 0)) by (unfold crng; rewrite Hp; apply W_X; discriminate).
  constructor; cbn [mtparams mret margs mexp].
  - apply ok_nil_group.
  - exact HX.
  - intros [|i] T H; discriminate.
  - rewrite Hs; intros s H; exfalso; exact (no_mtype_obj _ _ H).
  - intros [|i] T H; discriminate.
  - intros i w H; destruct w; reflexivity.
  - rewrite Hp; intros [|[|i]] w H; try discriminate; injection H as <-; exact Hv.
  - (* this.f : X *)
    rewrite Hp; apply T_Subs with (U := TVar 0) (Ds := [[]]).
    + apply (T_Field _ _ _ f [] C [TVar 0] (TVar 0)).
      * apply T_Var; reflexivity.
      * apply (FT_Class f C [TVar 0] cd (TVar 0) HC Hf); rewrite Hp; reflexivity.
    + apply ST_SE, SE_Refl.
    + split; [exact I|apply ok_nil_group].
    + exact HX.
Qed.

(** Cell<X> is well formed in the scope of Cell's methods. *)
Lemma cell_self_ok : ok_t [[]; crng cell] (TEx [] Cell [TVar 0]).
Proof.
  apply W_T; [apply ok_nil_group|].
  apply ok_generic with cell Inv; try reflexivity.
  - apply W_X; discriminate.
  - apply ST_UBound with None; reflexivity.
Qed.

(** Cell's set.  X is the type of a parameter, so it couldn't be covariant. *)
Lemma set_ok : method_ok Cell cell m_set cell_set.
Proof.
  constructor; cbn [mtparams mret margs mexp cell_set].
  - apply ok_nil_group.
  - exact cell_self_ok.
  - intros [|[|i]] T H; try discriminate; injection H as <-; apply W_X; discriminate.
  - intros s H; exfalso; exact (no_mtype_obj _ _ H).
  - intros [|[|i]] T H; try discriminate; injection H as <-.
    intros [|[|i]] v H; try discriminate; injection H as <-; reflexivity.
  - intros i w H; destruct w; reflexivity.
  - intros [|[|i]] v H; try discriminate; injection H as <-; reflexivity.
  - apply T_New with [f_val] [TVar 0]; try reflexivity.
    + exact cell_self_ok.
    + exact fields_cell.
    + intros [|[|i]] f U Hf HU; try discriminate; injection Hf as <-; injection HU as <-.
      exact (FT_Class f_val Cell [TVar 0] cell (TVar 0) eq_refl eq_refl eq_refl).
    + intros [|[|i]] e U He HU; try discriminate; injection He as <-; injection HU as <-.
      apply T_Var; reflexivity.
Qed.

(** open's parameter type is well formed: Box's X is bounded by Object. *)
Lemma ok_param G : ok_t G box_cell_wildT.
Proof.
  apply W_T; [apply ok_nil_group|].
  apply ok_generic with box Co; try reflexivity; [apply ok_cell_wild|].
  (* Cell<? extends Animal> <: ∃X→[⊥-Animal].Object <: Object *)
  eapply ST_Tran; [apply sub_object with cell; try reflexivity; discriminate|].
  apply ST_SE, (SE_Pack _ [] extends_animal 0 [] []); [reflexivity| |];
    intros [|i] l u T H; discriminate.
Qed.

(** Client's open.  Its body is typed in [BoxRun.v]. *)
Lemma open_ok : method_ok Client client m_open client_open.
Proof.
  constructor; cbn [mtparams mret margs mexp client_open].
  - apply ok_nil_group.
  - apply ok_animal.
  - intros [|[|i]] T H; try discriminate; injection H as <-; apply ok_param.
  - intros s H; exfalso; exact (no_mtype_obj _ _ H).
  - intros i T _ [|j] v H; discriminate.
  - intros [|i] v H; discriminate.
  - intros [|i] v H; discriminate.
  - apply open_body_typing; reflexivity.
Qed.

(** ** Classes *)

(** Animal and Dog: no type parameters, fields or methods. *)
Lemma empty_ok C cd : cparams cd = [] -> cfields cd = [] -> cmethods cd = [] ->
  ok_n [[]] (fst (csuper cd)) (snd (csuper cd)) -> class_ok C cd.
Proof.
  intros Hp Hf Hm Hs; constructor; unfold crng; rewrite ?Hp, ?Hf, ?Hm.
  - intros [|i] v H; discriminate.
  - intros f T [].
  - apply ok_nil_group.
  - exact Hs.
  - intros f T [].
  - intros m md [].
Qed.

(** Box and Cell: one parameter X, and one field of type X. *)
Lemma generic_ok C cd v f : cparams cd = [(v, (None, Some objectT))] ->
  csuper cd = (0, []) -> cfields cd = [(f, TVar 0)] -> vle v Co = true ->
  (forall m md, In (m, md) (cmethods cd) -> method_ok C cd m md) -> class_ok C cd.
Proof.
  intros Hp Hs Hf Hv Hm; constructor; [| | | | |exact Hm];
    unfold crng; rewrite ?Hp, ?Hs, ?Hf.
  - intros [|[|i]] w H; try discriminate; injection H as <-; destruct v; reflexivity.
  - (* X is in a covariant position in the field's type *)
    intros g T [H|[]]; injection H as <- <-.
    intros [|[|i]] w H; try discriminate; injection H as <-; exact Hv.
  - apply ok_upper, ok_object.
  - apply W_Obj.
  - intros g T [H|[]]; injection H as <- <-; apply W_X; discriminate.
Qed.

Lemma table_class_ok C cd : CT C = Some cd -> class_ok C cd.
Proof.
  destruct C as [|[|[|[|[|[|C]]]]]]; intros H; try discriminate; injection H as <-.
  - apply empty_ok; try reflexivity; apply W_Obj.
  - apply empty_ok; try reflexivity.
    pose proof (ok_animal [[]]) as H; inversion H; subst.
    apply W_N with animal; try reflexivity; [intros [|i] T HT|intros [|i] l u T HT]; discriminate.
  - apply generic_ok with Co f_item; try reflexivity.
    intros m md [H|[]]; injection H as <- <-.
    exact (get_ok Box box Co f_item eq_refl eq_refl eq_refl eq_refl eq_refl).
  - apply generic_ok with Inv f_val; try reflexivity.
    intros m md [H|[H|[]]]; injection H as <- <-; [|exact set_ok].
    exact (get_ok Cell cell Inv f_val eq_refl eq_refl eq_refl eq_refl eq_refl).
  - constructor; cbn.
    + intros [|i] v H; discriminate.
    + intros f T [].
    + apply ok_nil_group.
    + apply W_Obj.
    + intros f T [].
    + intros m md [H|[]]; injection H as <- <-; exact open_ok.
Qed.

(** ** The class table *)

(** A class's parent has a smaller number, so there are no cycles. *)
Lemma superclass_lt D C : superclass D C -> D < C.
Proof.
  intros [cd [Hc Hd]]; destruct C as [|[|[|[|[|[|C]]]]]]; try discriminate;
    injection Hc as <-; cbn in Hd; subst D; unfold Animal; auto with arith.
Qed.

(** A class has at most one field, its own or an inherited one. *)
Lemma fields_short C fs : fields C fs -> length fs <= 1.
Proof.
  assert (H0 : forall gs, fields 0 gs -> gs = [])
    by (intros gs H; inversion H; [reflexivity|discriminate]).
  assert (H1 : forall gs, fields 1 gs -> gs = []).
  { intros gs H; inversion H as [|C' cd gs' Hc Hf]; subst; injection Hc as <-.
    rewrite (H0 _ Hf); reflexivity. }
  intros H; inversion H as [|C' cd gs Hc Hf]; subst; [auto|].
  destruct C as [|[|[|[|[|[|C]]]]]]; try discriminate; injection Hc as <-; cbn in Hf;
    first [rewrite (H0 _ Hf)|rewrite (H1 _ Hf)]; auto.
Qed.

Theorem box_CT_ok : CT_ok.
Proof.
  split; [reflexivity|].
  split; [exact table_class_ok|].
  split.
  - intros C; induction C as [C IH] using (well_founded_induction lt_wf).
    constructor; intros D HD; exact (IH D (superclass_lt D C HD)).
  - split.
    + intros C fs H; apply fields_short in H.
      destruct fs as [|f [|g fs]]; [constructor| |cbn in H; lia].
      constructor; [intros []|constructor].
    + intros C cd H; destruct C as [|[|[|[|[|[|C]]]]]]; try discriminate; injection H as <-;
        repeat constructor; cbn; intuition discriminate.
Qed.

(** ** Soundness *)

(** The soundness theorems, for this class table. *)
Theorem box_progress e T Ds : typing [] [] e T Ds -> value e \/ exists e', step e e'.
Proof. exact (progress_holds box_CT_ok e T Ds). Qed.

Theorem box_subject_reduction e e' T :
  typing [] [] e T [] -> step e e' -> typing [] [] e' T [].
Proof. exact (subject_reduction_holds box_CT_ok e e' T). Qed.

(** Type soundness, for the program of [BoxRun.v]: it never gets stuck.
    Its type is all this needs, so we'd know it without running it. *)
Theorem call_sound e : steps call e -> value e \/ exists e', step e e'.
Proof. exact (type_soundness box_CT_ok call e animalT call_typing). Qed.

Print Assumptions box_progress.
Print Assumptions box_subject_reduction.
Print Assumptions call_sound.
