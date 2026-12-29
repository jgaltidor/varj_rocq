(** * Two kinds of variance in one program

    VarJ accepts this call, and Java doesn't:

      Animal open(Box<Cell<? extends Animal>> b) { return b.get().get(); }

      new Client().open(new Box<Cell<Dog>>(new Cell<Dog>(new Dog())))

    (The classes are in [table.v.in].)  The argument's type is
    Box<Cell<Dog>>.  A parameter type Box<Cell<Animal>> would be wrong for
    it: a Cell can be written to, so Cell is invariant, and Cell<Dog> is
    not a subtype of Cell<Animal>.  The wildcard says that the cells hold
    some kind of Animal, without saying which.  This file shows

    - why the call is allowed: [cell_sub] (use-site variance: the wildcard)
      and [box_sd] (definition-site variance: Box's +);
    - why [open]'s body returns an Animal: [captured_animal] and
      [open_body_typing] (wildcard capture);
    - that it's safe: [call_runs] runs the program, and it returns
      new Dog(), which is an Animal.  [BoxOk.v] applies the soundness
      theorem to it.

    How to read the types in the proof states:

      cell_dogT = TEx [] Cell [dogT]     ∃∅.Cell<Dog>, that is, Cell<Dog>
      cell_wildT =                       ∃X→[⊥-Animal].Cell<X>, that is,
        TEx extends_animal Cell [TVar 0]   Cell<? extends Animal>
      box_cell_dogT                      Box<Cell<Dog>>
      box_cell_wildT                     Box<Cell<? extends Animal>>

    - [TEx D C Ts] is ∃D.C<Ts>.  [D] lists the bounds of the type's
      wildcards, one pair for each; it's empty when there are none.
    - [TVar 0] is the first variable of the nearest enclosing [D].  It has
      no name: it's the X of [cell_wildT].
    - A bound is an option, because it can be ⊥, which isn't a type: [None]
      is ⊥, and [Some T] is the type T.  So [extends_animal], a list with
      the one pair [(None, Some animalT)], says X→[⊥-Animal].
    - Subtyping relates bounds, so both sides have a [Some]:
      [st G (Some cell_dogT) (Some cell_wildT)] is
      Cell<Dog> <: Cell<? extends Animal>, in the context [G] of type
      variables.

    This file compiles only in a copy of [theories/] that has this class
    table, so an editor shows errors where it is ("Unable to locate library
    ...").  To step through it, run [make example-edit] and open
    [examples/box/build/theories/BoxRun.v] instead. *)

From Stdlib Require Import List.
Import ListNotations.
From VarJ Require Import Syntax ClassTable Variance Subtyping Lookup Wellform Typing
  Reduction.

(** ** Why the call is allowed: subtyping *)

(** Dog <: Animal, because class Dog extends Animal. *)
Lemma dog_animal G : st G (Some dogT) (Some animalT).
Proof.
  apply ST_SE, SE_SD.
  apply SD_Super with dog; try reflexivity; try discriminate.
  apply SD_Var; try reflexivity; intros [|i] v T U H; discriminate.
Qed.

(** Use-site variance: Cell<Dog> <: Cell<? extends Animal>.  The wildcard
    hides the type Dog, which must be within its bounds. *)
Lemma cell_sub G : st G (Some cell_dogT) (Some cell_wildT).
Proof.
  (* Goal: Cell<Dog> <: ∃X→[⊥-Animal].Cell<X> *)
  apply ST_SE.
  (* SE-Pack, with Dog as the type that X hides.  Three goals are left:
     there is one type for one variable, and Dog is above X's lower bound
     and below its upper bound. *)
  apply (SE_Pack G extends_animal [] Cell [TVar 0] [dogT]).
  - reflexivity.
  - (* ⊥ <: Dog *)
    intros [|[|i]] l u T Hb HT; try discriminate.
    injection Hb as <- <-; injection HT as <-.
    (* Putting Dog for X in the bound ⊥ changes nothing. *)
    change (st ([] :: G) None (Some dogT)).
    apply ST_SE, SE_Bot.
  - (* Dog <: Animal *)
    intros [|[|i]] l u T Hb HT; try discriminate.
    injection Hb as <- <-; injection HT as <-.
    (* Nor in the bound Animal. *)
    change (st ([] :: G) (Some dogT) (Some animalT)).
    apply dog_animal.
Qed.

(** Definition-site variance: Box is covariant, so it carries [cell_sub]
    over: Box<Cell<Dog>> ≺: Box<Cell<? extends Animal>>.  This is the step
    that Java rejects: its Box would be invariant. *)
Theorem box_sd G : sd G (Box, [cell_dogT]) (Box, [cell_wildT]).
Proof.
  (* SD-Var: compare the type arguments by Box's variances. *)
  apply SD_Var; try reflexivity.
  intros [|[|i]] v T U Hv HT HU; try discriminate.
  injection Hv as <-; injection HT as <-; injection HU as <-.
  (* Goal: vsub G Co (Cell<Dog>) (Cell<? extends Animal>), Co for Box's + *)
  apply V_Co.
  (* Goal: Cell<Dog> <: Cell<? extends Animal> *)
  apply cell_sub.
Qed.

(** So the argument has the parameter's type:
    Box<Cell<Dog>> <: Box<Cell<? extends Animal>>. *)
Corollary box_sub G :
  st G (Some box_cell_dogT) (Some box_cell_wildT).
Proof. apply ST_SE, SE_SD, box_sd. Qed.

(** ** Why open's body returns an Animal: capture *)

(** T-Invk for a method with no type parameters and no arguments.  It
    opens the receiver's type: its group [D] is in the output context. *)
Lemma typing_get G Γ e D C Ts m U :
  typing G Γ e (TEx D C Ts) [] -> mtype m (C, Ts) ([], [], U) ->
  typing G Γ (EInvk e m [] []) (subst (minst D [] []) U) [D].
Proof.
  intros He Hm.
  apply (T_Invk G Γ e D C Ts m [] [] U [] [] [] []); try reflexivity; auto.
  - intros [|i] P H; discriminate.
  - intros [|i] ei T H; discriminate.
  - split; [intros [|j] H; discriminate|].
    split; [intros [|j] P T H; discriminate|intros R V []].
  - intros [|i] R V H; discriminate.
  - intros [|i] l u T H; discriminate.
Qed.

Lemma ok_nil_group G : ok_rng G [].
Proof. apply W_Rng; intros [|i] l u H; discriminate. Qed.

Lemma ok_object G : ok_t G objectT.
Proof. apply W_T; [apply ok_nil_group|apply W_Obj]. Qed.

(** A class with no type parameters is a well-formed type. *)
Lemma ok_plain G C cd : CT C = Some cd -> cparams cd = [] -> ok_t G (TEx [] C []).
Proof.
  intros HC Hp; apply W_T; [apply ok_nil_group|].
  apply W_N with cd; [exact HC|rewrite Hp; reflexivity| |].
  - intros [|i] T H; discriminate.
  - intros [|i] l u T _ H; discriminate.
Qed.

(** ⊥ to T is a well-formed range, for a class type T = ∃∅.N. *)
Lemma ok_upper G C Ts : (forall G', ok_t G' (TEx [] C Ts)) ->
  ok_rng G [(None, Some (TEx [] C Ts))].
Proof.
  intros HT; apply W_Rng; intros [|[|i]] l u H; try discriminate; injection H as <- <-.
  - apply W_B.
  - apply W_Some, HT.
  - eexists; eexists; split; [apply UB_Bot|split; [apply UB_Ex|apply SE_Bot]].
  - apply ST_SE, SE_Bot.
Qed.

(** C<T> is well formed for Box and Cell, whose parameter is bounded by
    Object, if T is well formed and T <: Object. *)
Lemma ok_generic G C cd v T : CT C = Some cd -> cparams cd = [(v, (None, Some objectT))] ->
  ok_t G T -> st G (Some T) (Some objectT) -> ok_n G C [T].
Proof.
  intros HC Hp HT Hs; apply W_N with cd; [exact HC|rewrite Hp; reflexivity| |].
  - intros [|[|i]] T' H; try discriminate; injection H as <-; exact HT.
  - unfold crng; rewrite Hp; intros [|[|i]] l u T' Hb H; try discriminate.
    injection Hb as <- <-; injection H as <-.
    split; [apply ST_SE, SE_Bot|exact Hs].
Qed.

(** ∃Δ.C<T̄> <: Object, for a class that extends Object. *)
Lemma sub_object G D C Ts cd : CT C = Some cd -> C <> 0 -> csuper cd = (0, []) ->
  length Ts = length (cparams cd) -> st G (Some (TEx D C Ts)) (Some (TEx D 0 [])).
Proof.
  intros HC H0 Hs Hl; apply ST_SE, SE_SD, SD_Super with cd; auto.
  rewrite Hs; apply SD_Var; try reflexivity; intros [|i] v T U H; discriminate.
Qed.

Lemma animal_object G : st G (Some animalT) (Some objectT).
Proof. apply sub_object with animal; try reflexivity; discriminate. Qed.

Lemma ok_animal G : ok_t G animalT.
Proof. apply ok_plain with animal; reflexivity. Qed.

Lemma ok_dog G : ok_t G dogT.
Proof. apply ok_plain with dog; reflexivity. Qed.

(** A captured X→[⊥-Animal] is an Animal: a type variable is a subtype of
    its upper bound. *)
Lemma captured_animal G : st (extends_animal :: G) (Some (TVar 0)) (Some animalT).
Proof. apply ST_UBound with None; reflexivity. Qed.

Lemma ok_cell_wild G : ok_t G cell_wildT.
Proof.
  apply W_T.
  - apply ok_upper, ok_animal.
  - apply ok_generic with cell Inv; try reflexivity.
    + apply W_X; discriminate.
    + eapply ST_Tran; [apply captured_animal|apply animal_object].
Qed.

(** open's body: b.get().get() has type Animal, if b, variable 0, has type
    Box<Cell<? extends Animal>>. *)
Lemma open_body_typing G Γ :
  nth_error Γ 0 = Some box_cell_wildT ->
  typing G Γ open_body animalT [].
Proof.
  intros Hb.
  (* First, b.get() has type Cell<? extends Animal>. *)
  assert (Hget : typing G Γ (EInvk (EVar 0) m_get [] []) cell_wildT []).
  { apply T_Subs with (U := cell_wildT) (Ds := [[]]).
    - apply (typing_get G Γ (EVar 0) [] Box [cell_wildT] m_get cell_wildT).
      + apply T_Var, Hb.
      + exact (MT_Class m_get Box [cell_wildT] box box_get eq_refl eq_refl eq_refl).
    - apply ST_SE, SE_Refl.
    - split; [exact I|apply ok_nil_group].
    - apply ok_cell_wild. }
  (* Calling get on that cell opens its type, ∃X→[⊥-Animal].Cell<X>, and
     captures the unknown X.  The result has type X, variable 0 of the
     opened group. *)
  apply T_Subs with (U := TVar 0) (Ds := [extends_animal]).
  - (* b.get().get() : X *)
    apply (typing_get G Γ _ extends_animal Cell [TVar 0] m_get (TVar 0) Hget).
    exact (MT_Class m_get Cell [TVar 0] cell cell_get eq_refl eq_refl eq_refl).
  - (* X <: Animal *)
    apply captured_animal.
  - split; [exact I|apply ok_upper, ok_animal].
  - (* The result type, Animal, doesn't mention X. *)
    apply ok_animal.
Qed.

(** ** The program *)

(** new Dog() *)
Definition a_dog : exp := ENew Dog [] [].
(** new Cell<Dog>(new Dog()) *)
Definition dog_cell : exp := ENew Cell [dogT] [a_dog].
(** new Box<Cell<Dog>>(new Cell<Dog>(new Dog())) *)
Definition dog_box : exp := ENew Box [cell_dogT] [dog_cell].
(** new Client().open(new Box<Cell<Dog>>(new Cell<Dog>(new Dog()))) *)
Definition call : exp := EInvk (ENew Client [] []) m_open [] [dog_box].

(** T-New for a class with no fields and no type parameters. *)
Lemma typing_new0 C cd : CT C = Some cd -> cparams cd = [] -> fields C [] ->
  typing [] [] (ENew C [] []) (TEx [] C []) [].
Proof.
  intros HC Hp Hf; apply T_New with [] []; try reflexivity; auto.
  - exact (ok_plain [] C cd HC Hp).
  - intros [|i] f U H; discriminate.
  - intros [|i] e U H; discriminate.
Qed.

(** T-New for a class with one field and one type argument. *)
Lemma typing_new1 C T f e : ok_n [[]] C [T] -> fields C [f] -> ftype f (C, [T]) T ->
  typing [] [] e T [] -> typing [] [] (ENew C [T] [e]) (TEx [] C [T]) [].
Proof.
  intros Hok Hf Hft He; apply T_New with [f] [T]; try reflexivity; auto.
  - apply W_T; [apply ok_nil_group|exact Hok].
  - intros [|[|i]] f' U H HU; try discriminate; injection H as <-; injection HU as <-; exact Hft.
  - intros [|[|i]] e' U H HU; try discriminate; injection H as <-; injection HU as <-; exact He.
Qed.

Lemma fields_box : fields Box [f_item].
Proof. exact (F_Super Box box [] eq_refl F_Obj). Qed.

Lemma fields_cell : fields Cell [f_val].
Proof. exact (F_Super Cell cell [] eq_refl F_Obj). Qed.

Lemma fields_animal : fields Animal [].
Proof. exact (F_Super Animal animal [] eq_refl F_Obj). Qed.

Lemma fields_dog : fields Dog [].
Proof. exact (F_Super Dog dog [] eq_refl fields_animal). Qed.

Lemma fields_client : fields Client [].
Proof. exact (F_Super Client client [] eq_refl F_Obj). Qed.

Lemma dog_box_typing : typing [] [] dog_box box_cell_dogT [].
Proof.
  assert (Hdog : forall G, st G (Some dogT) (Some objectT))
    by (intros G; eapply ST_Tran; [apply dog_animal|apply animal_object]).
  assert (Hcell : forall G, ok_t G cell_dogT).
  { intros G; apply W_T; [apply ok_nil_group|].
    apply ok_generic with cell Inv; auto using ok_dog. }
  apply typing_new1 with f_item.
  - apply ok_generic with box Co; auto.
    apply sub_object with cell; try reflexivity; discriminate.
  - exact fields_box.
  - exact (FT_Class f_item Box [_] box (TVar 0) eq_refl eq_refl eq_refl).
  - apply typing_new1 with f_val.
    + apply ok_generic with cell Inv; auto using ok_dog.
    + exact fields_cell.
    + exact (FT_Class f_val Cell [_] cell (TVar 0) eq_refl eq_refl eq_refl).
    + exact (typing_new0 Dog dog eq_refl eq_refl fields_dog).
Qed.

(** The call has type Animal.  T-Invk checks the argument's type against
    open's parameter type, which is where [box_sub] is needed. *)
Theorem call_typing : typing [] [] call animalT [].
Proof.
  apply T_Subs with (U := animalT) (Ds := [[]; []]).
  - apply (T_Invk [] [] (ENew Client [] []) [] Client [] m_open [] [box_cell_wildT]
             animalT [] [dog_box] [box_cell_dogT] []); try reflexivity.
    + exact (typing_new0 Client client eq_refl eq_refl fields_client).
    + exact (MT_Class m_open Client [] client client_open eq_refl eq_refl eq_refl).
    + intros [|i] P H; discriminate.
    + (* the argument: Box<Cell<Dog>> *)
      intros [|[|i]] e T He HT; try discriminate.
      injection He as <-; injection HT as <-; exact dog_box_typing.
    + (* open has no type parameters to infer *)
      split; [intros [|j] H; discriminate|].
      split; [intros [|j] P T H; discriminate|].
      intros R U [H|[]]; injection H as <- <-; exists []; split; [reflexivity|].
      apply SDR_N, box_sd.
    + (* the argument's type is a subtype of the parameter's *)
      intros [|[|i]] R U HR HU; try discriminate.
      injection HR as <-; injection HU as <-; apply box_sub.
    + intros [|i] l u T H; discriminate.
  - apply ST_SE, SE_Refl.
  - split; [split; [exact I|]|]; apply ok_nil_group.
  - apply ok_animal.
Qed.

(** ** Why it's safe: the program runs *)

Lemma dog_value : value a_dog.
Proof. apply V_New; intros [|i] v H; discriminate. Qed.

Lemma value_new1 C Ts v : value v -> value (ENew C Ts [v]).
Proof. intros Hv; apply V_New; intros [|[|i]] v' H; try discriminate; injection H as <-; exact Hv. Qed.

Lemma cell_value : value dog_cell.
Proof. apply value_new1, dog_value. Qed.

Lemma box_value : value dog_box.
Proof. apply value_new1, cell_value. Qed.

(** R-Invk for get, on a Box or a Cell that holds [v]: the call is replaced
    by get's body, with the receiver for this. *)
Lemma step_get C cd md T f v : CT C = Some cd -> length (cparams cd) = 1 ->
  find m_get (cmethods cd) = Some md -> md = {| mtparams := []; mret := TVar 0;
    margs := []; mexp := EField (EVar 0) f |} -> value v ->
  step (EInvk (ENew C [T] [v]) m_get [] []) (EField (ENew C [T] [v]) f).
Proof.
  intros HC Hl Hm -> Hv.
  eapply (R_Invk C [T] [v] [] m_get [] (EField (EVar 0) f) [] [] _ []); try reflexivity.
  - intros [|[|i]] v' H; try discriminate; injection H as <-; exact Hv.
  - intros [|i] v' H; discriminate.
  - exact (MB_Class m_get C [T] cd _ HC Hm (eq_sym Hl)).
  - exact (MT_Class m_get C [T] cd _ HC Hm (eq_sym Hl)).
  - intros [|i] T' H; discriminate.
  - split; [intros [|j] H; discriminate|].
    split; [intros [|j] P T' H; discriminate|intros R U []].
Qed.

(** R-Field, on a Box or a Cell that holds [v]. *)
Lemma step_field C T f v : fields C [f] -> value v ->
  step (EField (ENew C [T] [v]) f) v.
Proof.
  intros Hf Hv; apply (R_Field C [T] [v] [f] 0 f v); try reflexivity; [|exact Hf].
  intros [|[|i]] v' H; try discriminate; injection H as <-; exact Hv.
Qed.

(** Calling open replaces the call by open's body, with the box for b. *)
Lemma step_open : step call (EInvk (EInvk dog_box m_get [] []) m_get [] []).
Proof.
  apply (R_Invk Client [] [] [dog_box] m_open [] open_body [] [box_cell_wildT]
           animalT []); try reflexivity.
  - intros [|i] v H; discriminate.
  - intros [|[|i]] v H; try discriminate; injection H as <-; exact box_value.
  - exact (MB_Class m_open Client [] client client_open eq_refl eq_refl eq_refl).
  - exact (MT_Class m_open Client [] client client_open eq_refl eq_refl eq_refl).
  - intros [|i] T H; discriminate.
  - split; [intros [|j] H; discriminate|].
    split; [intros [|j] P T H; discriminate|].
    intros R U [H|[]]; injection H as <- <-; exists []; split; [reflexivity|].
    apply SDR_N, box_sd.
Qed.

(** The whole run.  The type checker only knew that the result would be
    some Animal; it's new Dog(). *)
Theorem call_runs : steps call a_dog.
Proof.
  (* new Client().open(box), where box is
     new Box<Cell<Dog>>(new Cell<Dog>(new Dog())) *)
  eapply Steps_Step.
  { exact step_open. }
  (* box.get().get() *)
  eapply Steps_Step.
  { apply RC_Inv_Recv, (step_get Box box box_get); try reflexivity; exact cell_value. }
  (* box.item.get() *)
  eapply Steps_Step.
  { apply RC_Inv_Recv, step_field; [exact fields_box|exact cell_value]. }
  (* new Cell<Dog>(new Dog()).get() *)
  eapply Steps_Step.
  { apply (step_get Cell cell cell_get); try reflexivity; exact dog_value. }
  (* new Cell<Dog>(new Dog()).val *)
  eapply Steps_Step.
  { apply step_field; [exact fields_cell|exact dog_value]. }
  (* new Dog() *)
  apply Steps_Refl.
Qed.

Print Assumptions box_sub.
Print Assumptions open_body_typing.
Print Assumptions call_typing.
Print Assumptions call_runs.
