(** * Lookup under subtyping

    Subtype lifting (Appendix B, Lemmas 11–17), and field and method lookup
    under subtyping (Lemmas 18–20): if C<T̄> ≺: N' and fType(f; N') = U,
    then fType(f; C<T̄>) = T with T <: U; if mType(m; N') is defined, then
    so is mType(m; C<T̄>), with a signature that specializes it. *)

From Stdlib Require Import List Arith Lia.
Import ListNotations.
From VarJ Require Import Syntax ClassTable Variance Subtyping SubtypingFacts Lookup
  Wellform Typing TypingFacts TypingSubst ClassTableFacts.

(** ** The variance algebra (Lemmas 11–14) *)

Lemma vle_refl v : vle v v = true.
Proof. destruct v; reflexivity. Qed.

Lemma vle_trans u v w : vle u v = true -> vle v w = true -> vle u w = true.
Proof. destruct u, v, w; simpl; congruence. Qed.

Lemma meet_l v w : vle (meet v w) v = true.
Proof. destruct v, w; reflexivity. Qed.

Lemma meet_r v w : vle (meet v w) w = true.
Proof. destruct v, w; reflexivity. Qed.

Lemma meets_In v vs : In v vs -> vle (meets vs) v = true.
Proof.
  induction vs as [|w vs IH]; simpl; [contradiction|]; intros [<-|H].
  - apply meet_l.
  - eapply vle_trans; [apply meet_r | auto].
Qed.

Lemma zipvar_nth vs ws i v w :
  nth_error vs i = Some v -> nth_error ws i = Some w ->
  vle (zipvar vs ws) (transform v w) = true.
Proof.
  revert ws i; induction vs as [|v' vs IH]; intros [|w' ws] [|i]; simpl;
    try discriminate; intros H1 H2.
  - injection H1 as <-; injection H2 as <-; apply meet_l.
  - eapply vle_trans; [apply meet_r | eauto].
Qed.

(** o ⊗ v is below + ⊗ v and - ⊗ v (Lemma 14 for the cases used). *)
Lemma transform_Inv_le w v : vle (transform Inv v) (transform w v) = true.
Proof. destruct w, v; reflexivity. Qed.

(** Lemma 11: a greater variance relates more pairs. *)
Lemma vsub_mono G v w T U : vle v w = true -> vsub G v T U -> vsub G w T U.
Proof.
  intros Hle H; destruct v, w; simpl in Hle; try discriminate;
    inversion H; subst; auto using vsub.
Qed.

(** Lemma 12: v(T, U) ≡ ¬v(U, T). *)
Lemma vsub_neg G v T U : vsub G (neg v) T U -> vsub G v U T.
Proof. intros H; destruct v; simpl in H; inversion H; subst; auto using vsub. Qed.

Lemma neg_neg v : neg (neg v) = v.
Proof. destruct v; reflexivity. Qed.

(** Lemma 13: v ≤ w iff ¬v ≤ ¬w. *)
Lemma vle_neg v w : vle (neg v) (neg w) = vle v w.
Proof. destruct v, w; reflexivity. Qed.

Lemma vsub_neg' G v T U : vsub G v T U -> vsub G (neg v) U T.
Proof. intros H; apply vsub_neg; rewrite neg_neg; exact H. Qed.

Lemma st_refl G B : st G B B.
Proof. apply ST_SE, SE_Refl. Qed.

Lemma vsub_refl G v T : vsub G v T T.
Proof. destruct v; constructor; apply st_refl. Qed.

(** ** Subtype lifting (Lemmas 15–17)

    The dissertation lifts one variable at a time (Lemma 16) and composes
    (Lemma 17).  With parallel substitution, one induction lifts all the
    variables at once: if [σ x] and [σ' x] are related by var(X; t) for
    every variable [x], then [subst σ t <: subst σ' t]. *)

Definition lifts (t : typ) : Prop :=
  forall G σ σ', (forall x, vsub G (var_t x t) (σ x) (σ' x)) ->
    st G (Some (subst σ t)) (Some (subst σ' t)).

Definition liftsb (b : bnd) : Prop :=
  forall G σ σ', (forall x, vsub G (vb (var_t x) b) (σ x) (σ' x)) ->
    st G (bsubst σ b) (bsubst σ' b).

(** Lemma 15 (subtype lifting with a transform), from the case w = +. *)
Lemma lifts_w t : lifts t ->
  forall w G σ σ', (forall x, vsub G (transform w (var_t x t)) (σ x) (σ' x)) ->
    vsub G w (subst σ t) (subst σ' t).
Proof.
  intros Ht [] G σ σ' H.
  - constructor; apply Ht; exact H.
  - constructor; apply Ht; intros x; apply vsub_neg, H.
  - constructor; apply Ht.
    + intros x; eapply vsub_mono; [apply (transform_Inv_le Co) | apply H].
    + intros x; apply vsub_neg; eapply vsub_mono; [apply (transform_Inv_le Contra) | apply H].
  - constructor.
Qed.

Lemma liftsb_lower b : liftsb b ->
  forall G σ σ', (forall x, vsub G (transform Contra (vb (var_t x) b)) (σ x) (σ' x)) ->
    st G (bsubst σ' b) (bsubst σ b).
Proof. intros Hb G σ σ' H; apply Hb; intros x; apply vsub_neg, H. Qed.

Lemma var_TEx y D C Ts :
  var_t y (TEx D C Ts) =
  meet (meets (map (evar (var_t (y + length D))) D))
       (zipvar (VT C) (map (var_t (y + length D)) Ts)).
Proof. reflexivity. Qed.

Lemma bsubst_var b : bsubst TVar b = b.
Proof. destruct b; simpl; rewrite ?subst_var; reflexivity. Qed.

Section Lifting.

Hypothesis Hsc : super_closed.
Hypothesis Hobj : CT Object = None.

(** Moving the hypothesis on [σ] under an existential's group of [n]
    variables, for a variance [f x] that var(X; ∃Δ.R) is below. *)
Lemma up_vsub G D' n D C Ts σ σ' (f : nat -> variance) :
  length D' = n -> length D = n ->
  (forall y, vsub G (var_t y (TEx D C Ts)) (σ y) (σ' y)) ->
  (forall x, n <= x -> vle (var_t (x - n) (TEx D C Ts)) (f x) = true) ->
  forall x, vsub (D' :: G) (f x) (up n σ x) (up n σ' x).
Proof.
  intros HD' HD H Hf x; unfold up; destruct (Nat.ltb_spec x n); [apply vsub_refl|].
  eapply vsub_mono; [apply Hf; lia|].
  rewrite <- HD'; eapply (vsub_ren Hsc); [apply H | apply rmorph_shift].
Qed.

(** The arguments of a class type: SD-Var's premises. *)
Lemma lift_args G C Ts τ τ' :
  length Ts = length (VT C) ->
  (forall i T, nth_error Ts i = Some T -> lifts T) ->
  (forall x, vsub G (zipvar (VT C) (map (var_t x) Ts)) (τ x) (τ' x)) ->
  sd G (C, map (subst τ) Ts) (C, map (subst τ') Ts).
Proof.
  intros Hlen HTs H; apply SD_Var; rewrite ?length_map; auto.
  intros i v T U Hv HT HU.
  apply nth_error_map_inv in HT as [T0 [HT0 ->]].
  rewrite nth_error_map, HT0 in HU; injection HU as <-.
  apply lifts_w; [eapply HTs; eauto|].
  intros x; eapply vsub_mono; [|apply H].
  apply zipvar_nth with (i := i); [exact Hv|]; rewrite nth_error_map, HT0; reflexivity.
Qed.

(** Subtype lifting (Lemmas 16–17; main text Lemma 1): a well-formed type
    t [lifts]: if σ(X) and σ'(X) are related as var(X; t) allows, for each
    variable X, then σ(t) <: σ'(t).  A declared variance v ≤ var(X; t)
    relates fewer pairs, so v(σ(X), σ'(X)) is enough ([vsub_mono]).  The
    first step of Figure 7.1 in the dissertation: variance gives subtyping
    ([docs/references.md], "Dissertation, Chapter 7").  Proved for all
    variables at once, by mutual induction on well-formedness. *)
Lemma lift_ok :
  (forall G0 t, ok_t G0 t -> lifts t) /\
  (forall G0 C Ts, ok_n G0 C Ts ->
     length Ts = length (VT C) /\ forall i T, nth_error Ts i = Some T -> lifts T) /\
  (forall G0 D, ok_rng G0 D -> forall i l u, nth_error D i = Some (l, u) ->
     liftsb l /\ liftsb u) /\
  (forall G0 B, ok_b G0 B -> liftsb B).
Proof.
  apply ok_mutind.
  - (* W-X *)
    intros G0 x _ G σ σ' H; specialize (H x); simpl in H; rewrite Nat.eqb_refl in H.
    inversion H; subst; assumption.
  - (* W-T *)
    intros G0 D C Ts _ IHD _ [Hlen IHN] G σ σ' H; rewrite !subst_TEx.
    set (n := length D) in *.
    set (Dσ := map (emap (subst (up n σ))) D).
    set (Dσ' := map (emap (subst (up n σ'))) D).
    assert (HDσ : length Dσ = n) by (unfold Dσ; rewrite length_map; reflexivity).
    assert (HDσ' : length Dσ' = n) by (unfold Dσ'; rewrite length_map; reflexivity).
    apply ST_Tran with (Some (TEx Dσ' C (map (subst (up n σ)) Ts))).
    + (* widen the range: ∃Δσ.R <: ∃Δσ'.R, by SE-Pack *)
      apply ST_SE.
      assert (Hpack : forall i, pack (map TVar (seq 0 n)) (length Dσ) i = TVar i).
      { intros i; unfold pack; rewrite length_map, length_seq, HDσ.
        destruct (Nat.ltb_spec i n).
        - rewrite (nth_indep _ _ (TVar i)) by (rewrite length_map, length_seq; lia).
          rewrite map_nth, seq_nth by lia; reflexivity.
        - f_equal; lia. }
      apply SE_Pack' with (Ts := map TVar (seq 0 n)) (k := length Dσ).
      * reflexivity.
      * symmetry; rewrite (map_ext _ (fun t => t)); [apply map_id|].
        intros t; rewrite (subst_ext _ _ TVar Hpack); apply subst_var.
      * rewrite length_map, length_seq; auto.
      * intros i l' u' T Hi HT.
        rewrite (bsubst_ext _ TVar _ Hpack).
        apply nth_error_map_inv in Hi as [[l u] [Hi He]]; injection He as -> ->.
        rewrite nth_error_map, nth_error_seq in HT.
        destruct (Nat.ltb_spec i n); [|discriminate]; injection HT as <-.
        rewrite bsubst_var.
        apply ST_Tran with (bsubst (up n σ) l).
        -- apply liftsb_lower; [exact (proj1 (IHD _ _ _ Hi))|].
           apply (up_vsub G Dσ n D C Ts σ σ' (fun x => transform Contra (vb (var_t x) l)));
             auto.
           intros x Hx; rewrite var_TEx; unfold n in *; unfold rng, entry, bnd in *;
             replace (x - length D + length D) with x by lia.
           eapply vle_trans; [apply meet_l|]; eapply vle_trans.
           ++ apply meets_In, in_map_iff; exists (l, u); split; [reflexivity|].
              eapply nth_error_In; eauto.
           ++ apply meet_l.
        -- apply ST_LBound with (bsubst (up n σ) u).
           rewrite lookup_here by (rewrite length_map; lia); unfold Dσ; rewrite nth_error_map, Hi; reflexivity.
      * intros i l' u' T Hi HT.
        rewrite (bsubst_ext _ TVar _ Hpack).
        apply nth_error_map_inv in Hi as [[l u] [Hi He]]; injection He as -> ->.
        rewrite nth_error_map, nth_error_seq in HT.
        destruct (Nat.ltb_spec i n); [|discriminate]; injection HT as <-.
        rewrite bsubst_var.
        apply ST_Tran with (bsubst (up n σ) u).
        -- apply ST_UBound with (bsubst (up n σ) l).
           rewrite lookup_here by (rewrite length_map; lia); unfold Dσ; rewrite nth_error_map, Hi; reflexivity.
        -- apply (proj2 (IHD _ _ _ Hi)).
           apply (up_vsub G Dσ n D C Ts σ σ' (fun x => vb (var_t x) u)); auto.
           intros x Hx; rewrite var_TEx; unfold n in *; unfold rng, entry, bnd in *;
             replace (x - length D + length D) with x by lia.
           eapply vle_trans; [apply meet_l|]; eapply vle_trans.
           ++ apply meets_In, in_map_iff; exists (l, u); split; [reflexivity|].
              eapply nth_error_In; eauto.
           ++ apply meet_r.
    + (* the arguments: ∃Δσ'.C<Tσ> <: ∃Δσ'.C<Tσ'>, by SE-SD and SD-Var *)
      apply ST_SE, SE_SD, lift_args; auto.
      apply (up_vsub G Dσ' n D C Ts σ σ' (fun x => zipvar (VT C) (map (var_t x) Ts))); auto.
      intros x Hx; rewrite var_TEx; unfold n in *; unfold rng, entry, bnd in *;
             replace (x - length D + length D) with x by lia; apply meet_r.
  - (* W-Obj *)
    intros G0; split; [unfold VT; rewrite Hobj; reflexivity|]; intros [] ? ?; discriminate.
  - (* W-N *)
    intros G0 C Ts cd HC Hlen _ IH _; split; [unfold VT; rewrite HC, length_map; auto|].
    intros i T Hi; eapply IH; eauto.
  - (* W-Rng *)
    intros G0 D _ IHl _ IHu _ _ i l u Hi; split; [eapply IHl | eapply IHu]; eauto.
  - intros G0 G σ σ' _; apply st_refl.
  - intros G0 T _ IH; exact IH.
Qed.

(** [lift_ok] for class types and ranges separately. *)
Lemma lift_ok_n G0 C Ts : ok_n G0 C Ts ->
  length Ts = length (VT C) /\ forall i T, nth_error Ts i = Some T -> lifts T.
Proof. exact (proj1 (proj2 lift_ok) G0 C Ts). Qed.

Lemma lift_ok_rng G0 D : ok_rng G0 D -> forall i l u, nth_error D i = Some (l, u) ->
  liftsb l /\ liftsb u.
Proof. exact (proj1 (proj2 (proj2 lift_ok)) G0 D). Qed.

(** SD-Var's premises, as a relation between two argument lists. *)
Definition vargs G C Ts Us : Prop :=
  length Ts = length (VT C) /\ length Us = length (VT C) /\
  forall i v T U, nth_error (VT C) i = Some v ->
    nth_error Ts i = Some T -> nth_error Us i = Some U -> vsub G v T U.

Lemma inst_vsub G vs Ts Us x t :
  length Ts = length vs -> length Us = length vs ->
  (forall i v T U, nth_error vs i = Some v ->
     nth_error Ts i = Some T -> nth_error Us i = Some U -> vsub G v T U) ->
  mono_t 0 vs t ->
  vsub G (var_t x t) (inst Ts x) (inst Us x).
Proof.
  intros HT HU H Hm; unfold inst.
  destruct (Nat.ltb_spec x (length vs)).
  - destruct (nth_error vs x) as [v|] eqn:Hv; [|apply nth_error_None in Hv; lia].
    destruct (nth_error Ts x) as [T|] eqn:HTx; [|apply nth_error_None in HTx; lia].
    destruct (nth_error Us x) as [U|] eqn:HUx; [|apply nth_error_None in HUx; lia].
    rewrite (nth_error_nth _ _ _ HTx), (nth_error_nth _ _ _ HUx).
    eapply vsub_mono; [apply (Hm x v Hv) | eauto].
  - rewrite !nth_overflow by lia; apply vsub_refl.
Qed.

(** Lemma 17 for a class's own type parameters: a type [t] of the class's
    scope, monotone in its parameters, lifts their substitution. *)
Lemma lift_inst G0 G vs Ts Us t :
  ok_t G0 t -> mono_t 0 vs t ->
  length Ts = length vs -> length Us = length vs ->
  (forall i v T U, nth_error vs i = Some v ->
     nth_error Ts i = Some T -> nth_error Us i = Some U -> vsub G v T U) ->
  st G (Some (subst (inst Ts) t)) (Some (subst (inst Us) t)).
Proof.
  intros Hok Hm HT HU H; apply (proj1 lift_ok _ _ Hok).
  intros x; apply inst_vsub with vs; auto.
Qed.

(** The same for a class type: Lemma 16's ≺: conclusion. *)
Lemma lift_ninst G0 G vs Ts Us D Vs :
  ok_n G0 D Vs -> mono_n 0 vs (D, Vs) ->
  length Ts = length vs -> length Us = length vs ->
  (forall i v T U, nth_error vs i = Some v ->
     nth_error Ts i = Some T -> nth_error Us i = Some U -> vsub G v T U) ->
  vargs G D (map (subst (inst Ts)) Vs) (map (subst (inst Us)) Vs).
Proof.
  intros Hok Hm HT HU H.
  destruct (lift_ok_n _ _ _ Hok) as [Hlen HVs].
  pose proof (lift_args G D Vs (inst Ts) (inst Us) Hlen HVs) as Hsd.
  assert (Hx : forall x, vsub G (zipvar (VT D) (map (var_t x) Vs)) (inst Ts x) (inst Us x)).
  { intros x; pose proof (inst_vsub G vs Ts Us x _ HT HU H Hm) as Hv.
    rewrite var_TEx in Hv; cbn [length meets map] in Hv; rewrite Nat.add_0_r in Hv; exact Hv. }
  specialize (Hsd Hx); inversion Hsd; subst; [congruence|].
  split; [|split]; auto.
Qed.

(** The same under a method's group of [k] type parameters, for a
    variance [g x] of the class's variable [x]. *)
Lemma up_inst_vsub G Dm k vs Ts Us (g : nat -> variance) :
  length Dm = k -> length Ts = length vs -> length Us = length vs ->
  (forall i v T U, nth_error vs i = Some v ->
     nth_error Ts i = Some T -> nth_error Us i = Some U -> vsub G v T U) ->
  (forall i v, nth_error vs i = Some v -> vle v (g (k + i)) = true) ->
  forall x, vsub (Dm :: G) (g x) (up k (inst Ts) x) (up k (inst Us) x).
Proof.
  intros HDm HT HU H Hg x; unfold up; destruct (Nat.ltb_spec x k); [apply vsub_refl|].
  replace (g x) with (g (k + (x - k))) by (f_equal; lia).
  set (y := x - k); clearbody y.
  assert (Hv : vsub G (g (k + y)) (inst Ts y) (inst Us y)).
  { unfold inst; destruct (Nat.ltb_spec y (length vs)).
    - destruct (nth_error vs y) as [v|] eqn:Hv; [|apply nth_error_None in Hv; lia].
      destruct (nth_error Ts y) as [T|] eqn:HTy; [|apply nth_error_None in HTy; lia].
      destruct (nth_error Us y) as [U|] eqn:HUy; [|apply nth_error_None in HUy; lia].
      rewrite (nth_error_nth _ _ _ HTy), (nth_error_nth _ _ _ HUy).
      eapply vsub_mono; [apply (Hg y v Hv) | eauto].
    - rewrite !nth_overflow by lia; apply vsub_refl. }
  subst k; exact ((vsub_ren Hsc) _ _ _ _ Hv _ _ (rmorph_shift Dm G)).
Qed.

End Lifting.

(** ** Field lookup under subtyping (Lemma 18) *)

Lemma NoDup_app_both {A} (l1 l2 : list A) x :
  NoDup (l1 ++ l2) -> In x l1 -> In x l2 -> False.
Proof.
  induction l1 as [|y l1 IH]; simpl; [tauto|]; intros Hnd Hx H2.
  apply NoDup_cons_iff in Hnd as [Hy Hnd]; destruct Hx as [<-|H1].
  - apply Hy, in_or_app; auto.
  - eauto.
Qed.

Section Fields.

Hypothesis Hct : CT_ok.

Let Hsc := CT_super_closed Hct.
Let Hobj := CT_Object Hct.

Lemma fields_C C cd fs :
  CT C = Some cd -> fields C fs ->
  exists gs, fields (fst (csuper cd)) gs /\ fs = gs ++ map fst (cfields cd).
Proof.
  intros HC Hf; inversion Hf; subst; [congruence|].
  rewrite HC in H; injection H as <-; eauto.
Qed.

(** Every declared class, and Object, has fields. *)
Lemma fields_exist C : (C = Object \/ exists cd, CT C = Some cd) -> exists fs, fields C fs.
Proof.
  induction (CT_acyclic Hct C) as [C _ IH]; intros [->|[cd HC]].
  - exists []; constructor.
  - pose proof (class_super_ok (CT_class_ok Hct C cd HC)) as Hsup.
    destruct (IH (fst (csuper cd))) as [gs Hgs].
    + exists cd; split; [exact HC | reflexivity].
    + inversion Hsup; subst; [left; reflexivity | right; eauto].
    + exists (gs ++ map fst (cfields cd)); econstructor; eauto.
Qed.

Lemma ftype_fields f N U : ftype f N U -> forall fs, fields (fst N) fs -> In f fs.
Proof.
  induction 1 as [f C Ts cd S HC Hfind _ | f C Ts cd T HC _ _ _ IH]; intros fs Hfs; simpl in *.
  - destruct (fields_C C cd fs HC Hfs) as [gs [_ ->]].
    apply in_or_app; right; apply in_map_iff; exists (f, S); split; auto using find_In.
  - destruct (fields_C C cd fs HC Hfs) as [gs [Hgs ->]]; apply in_or_app; left; auto.
Qed.

Lemma sd_fields G N N' : sd G N N' ->
  forall f U, ftype f N' U -> forall fs, fields (fst N) fs -> In f fs.
Proof.
  induction 1 as [G C Ts D Us cd HC _ _ _ IH | G C Ts Us _ _ _]; intros f U Hf fs Hfs.
  - destruct (fields_C C cd fs HC Hfs) as [gs [Hgs ->]]; apply in_or_app; left; eauto.
  - eapply ftype_fields; eauto.
Qed.

(** The case SD-Var of Lemma 18: C<T̄> and C<Ū> with v̄(T̄, Ū), where v̄
    are C's declared variances ([vargs]).  By induction on the field
    lookup in C<Ū>; this is where variance is used (see [sd_ftype]). *)
Lemma ftype_vargs G f N U : ftype f N U ->
  forall Ts, vargs G (fst N) Ts (snd N) ->
  exists T, ftype f (fst N, Ts) T /\ st G (Some T) (Some U).
Proof.
  induction 1 as [f C Us cd S HC Hfind HlenU | f C Us cd T HC Hfind HlenU _ IH];
    intros Ts [HlT [HlU Hv]]; simpl in *;
    unfold VT in HlT, HlU, Hv; rewrite HC in HlT, HlU, Hv; rewrite length_map in HlT, HlU.
  - (* FT-Class: C declares f with type S, so the field types are
       [T̄/X̄]S and [Ū/X̄]S.  W-Cls requires field types to be in covariant
       positions (Hmono: v̄ ≤ var(X̄; S)), so subtype lifting with
       v̄(T̄, Ū) gives [T̄/X̄]S <: [Ū/X̄]S. *)
    pose proof (CT_class_ok Hct C cd HC) as Hcls.
    pose proof (class_fields_mono Hcls) as Hmono; pose proof (class_fields_ok Hcls) as Hok.
    exists (subst (inst Ts) S); split; [econstructor; eauto; rewrite length_map in *; lia|].
    apply find_In in Hfind.
    apply lift_inst with [crng cd] (map fst (cparams cd)); eauto; rewrite length_map; auto.
  - (* FT-Super: f is inherited from C's parent N.  W-Cls requires N to be
       in a covariant position (Hmono: v̄ ≤ var(X̄; N)), so subtype lifting
       relates the parent's two instantiations [T̄/X̄]N and [Ū/X̄]N by
       SD-Var ([lift_ninst]), and the induction hypothesis finds the field
       in the parent. *)
    pose proof (CT_class_ok Hct C cd HC) as Hcls.
    pose proof (class_super_mono Hcls) as Hmono; pose proof (class_super_ok Hcls) as Hsup.
    destruct (IH (map (subst (inst Ts)) (snd (csuper cd)))) as [T' [HT' Hst]].
    + destruct (csuper cd) as [D Vs]; cbn [fst snd] in *.
      apply lift_ninst with [crng cd] (map fst (cparams cd)); auto; rewrite length_map; auto.
    + exists T'; split; auto; econstructor; eauto.
Qed.

(** Lemma 18 (main text Lemma 2): subtyping specializes field types.  If
    N ≺: N' and field f of N' has type U, then f of N has a type T <: U:
    reading a field of the subtype gives a subtype of what reading it from
    the supertype would.  With [sd_mtype] for methods and transitivity for
    passing arguments, this is the subsumption principle of Figure 7.1 in
    the dissertation: variance only allows subtyping that is safe.
    [docs/references.md] ("Dissertation, Chapter 7") explains the
    argument; the proof follows its case table.

    By induction on the ≺: derivation: *)
Lemma sd_ftype G N N' : sd G N N' ->
  forall f U, ftype f N' U -> exists T, ftype f N T /\ st G (Some T) (Some U).
Proof.
  induction 1 as [G C Ts D Us cd HC HCD Hlen Hsd IH | G C Ts Us Hl1 Hl2 Hvs];
    intros f U Hf.
  - (* SD-Super: C<T̄> ≺: D<Ū> through C's parent, with C ≠ D.  The
       induction hypothesis finds f in the parent with a type T <: U.  No
       variance reasoning is needed, only that C doesn't redeclare f: the
       field is then also found from C, by FT-Super. *)
    destruct (IH f U Hf) as [T [HT Hst]]; exists T; split; auto.
    destruct (find f (cfields cd)) as [S|] eqn:Hfind; [|econstructor; eauto].
    (* If C declared f too, f would appear twice in fields(C): once
       inherited, once declared.  [CT_ok] forbids that (field names are
       distinct, [NoDup]). *)
    exfalso.
    destruct (fields_exist C (or_intror (ex_intro _ cd HC))) as [fs Hfs].
    destruct (fields_C C cd fs HC Hfs) as [gs [Hgs ->]].
    apply (NoDup_app_both gs (map fst (cfields cd)) f).
    + exact (CT_fields_nodup Hct C _ Hfs).
    + eapply sd_fields; eauto.
    + apply in_map_iff; exists (f, S); split; auto using find_In.
  - (* SD-Var: C<T̄> ≺: C<Ū> because v̄(T̄, Ū) for C's variances v̄.  This
       is the case that uses variance: [ftype_vargs]. *)
    apply (ftype_vargs G f (C, Us) U Hf Ts); split; [|split]; auto.
Qed.

End Fields.

(** ** Method lookup under subtyping (Lemmas 19–20) *)

Lemma mtype_det m N s : mtype m N s -> forall s', mtype m N s' -> s = s'.
Proof.
  induction 1 as [m C Ts cd md HC Hm _ | m C Ts cd s HC Hm _ _ IH]; intros s' H';
    inversion H'; subst; rewrite HC in *; match goal with H : Some _ = Some _ |- _ =>
      injection H as <- end; try congruence; auto.
Qed.

(** Whether mType(m; C<T̄>) is defined depends only on C and the number of
    arguments. *)
Lemma mtype_exists_args m N s : mtype m N s ->
  forall Ts', length Ts' = length (snd N) -> exists s', mtype m (fst N, Ts') s'.
Proof.
  induction 1 as [m C Ts cd md HC Hm Hlen | m C Ts cd s HC Hm Hlen _ IH]; intros Ts' HTs';
    simpl in *.
  - eexists; econstructor; eauto; lia.
  - destruct (IH (map (subst (inst Ts')) (snd (csuper cd)))) as [s' Hs'];
      [rewrite !length_map; reflexivity|].
    exists s'; econstructor; eauto; lia.
Qed.

(** A method signature <Δ'>V̄→V specializes <Δ>Ū→U (Lemma 20's
    conclusions): the same numbers of type parameters and arguments, V <: U,
    Ū <: V̄, Δ' has wider bounds, and the arguments have the same variances
    in the method's type parameters; in fact each pair of arguments is one
    declared type seen through two instantiations of the class's
    parameters.  The types are compared in the context of Δ. *)
Definition sig_sub G (s s' : msig) : Prop :=
  let '(Dm', Vs, V) := s in
  let '(Dm, Us, U) := s' in
  length Dm' = length Dm /\ length Vs = length Us /\
  st (Dm :: G) (Some V) (Some U) /\
  (forall i U' V', nth_error Us i = Some U' -> nth_error Vs i = Some V' ->
     st (Dm :: G) (Some U') (Some V')) /\
  (forall i l u l' u', nth_error Dm i = Some (l, u) -> nth_error Dm' i = Some (l', u') ->
     st (Dm :: G) l' l /\ st (Dm :: G) u u') /\
  (forall i U' V' j, nth_error Us i = Some U' -> nth_error Vs i = Some V' ->
     j < length Dm -> var_t j U' = var_t j V') /\
  (forall i U' V', nth_error Us i = Some U' -> nth_error Vs i = Some V' ->
     exists S σ σ', U' = subst (up (length Dm) σ) S /\ V' = subst (up (length Dm) σ') S).

Section Methods.

Hypothesis Hct : CT_ok.

Let Hsc := CT_super_closed Hct.
Let Hobj := CT_Object Hct.
Let Hmc := CT_methods_closed Hct.

(** A bound of a method's type parameter: var(X; Δ) ≥ ¬v gives
    var(X; B_L) ≥ v and var(X; B_U) ≥ ¬v. *)
Lemma mono_rng_entry vs Dm i l u x v :
  mono_rng 0 (map neg vs) Dm -> nth_error Dm i = Some (l, u) ->
  nth_error vs x = Some v ->
  vle v (vb (var_t (length Dm + x)) l) = true /\
  vle (neg v) (vb (var_t (length Dm + x)) u) = true.
Proof.
  intros Hm Hi Hv.
  assert (Hle : vle (neg v) (evar (var_t (length Dm + x)) (l, u)) = true).
  { eapply vle_trans; [apply (Hm x); rewrite nth_error_map, Hv; reflexivity|].
    unfold var_rng; replace (0 + x + length Dm) with (length Dm + x) by lia.
    apply meets_In, in_map_iff; exists (l, u); split; [reflexivity|].
    eapply nth_error_In; eauto. }
  unfold evar in Hle; cbn [fst snd] in Hle; split.
  - rewrite <- vle_neg; eapply vle_trans; [exact Hle | apply meet_l].
  - eapply vle_trans; [exact Hle | apply meet_r].
Qed.

(** The case SD-Var: C<T̄> and C<Ū> with v̄(T̄, Ū). *)
Lemma mtype_vargs G m N s : mtype m N s ->
  forall Ts, vargs G (fst N) Ts (snd N) ->
  exists s', mtype m (fst N, Ts) s' /\ sig_sub G s' s.
Proof.
  induction 1 as [m C Us cd md HC Hfind HlenU | m C Us cd s HC Hfind HlenU _ IH];
    intros Ts [HlT [HlU Hv]]; simpl in *;
    unfold VT in HlT, HlU, Hv; rewrite HC in HlT, HlU, Hv; rewrite length_map in HlT, HlU.
  - pose proof (CT_method_ok Hct C cd m md HC (find_In _ _ _ Hfind)) as Hmd.
    pose proof (meth_tparams_ok Hmd) as HD; pose proof (meth_ret_ok Hmd) as HU;
      pose proof (meth_args_ok Hmd) as HUs; pose proof (meth_args_mono Hmd) as Hargs;
      pose proof (meth_tparams_mono Hmd) as Hrng; pose proof (meth_ret_mono Hmd) as Hret.
    exists (sig_subst (inst Ts) (sig_of md)); split; [econstructor; eauto; lia|].
    set (vs := map fst (cparams cd)) in *.
    assert (Hvs : length Ts = length vs /\ length Us = length vs)
      by (unfold vs; rewrite length_map; auto).
    destruct Hvs as [HTv HUv].
    assert (Hneg : forall i v T U, nth_error (map neg vs) i = Some v ->
              nth_error Us i = Some T -> nth_error Ts i = Some U -> vsub G v T U).
    { intros i v T U Hi HT HU'; apply nth_error_map_inv in Hi as [v0 [Hi ->]].
      apply vsub_neg'; eauto. }
    assert (HnT : length Us = length (map neg vs)) by (rewrite length_map; auto).
    assert (HnU : length Ts = length (map neg vs)) by (rewrite length_map; auto).
    destruct md as [Dm U0 Us0 e]; unfold sig_subst, sig_of; cbn [mtparams margs mret] in *.
    set (k := length Dm) in *.
    assert (Hk : length (map (esubst (up k (inst Us))) Dm) = k) by apply length_map.
    split; [rewrite !length_map; reflexivity|].
    split; [rewrite !length_map; reflexivity|].
    split; [|split; [|split; [|split]]].
    + (* the return type, covariantly *)
      apply (proj1 (lift_ok Hsc Hobj) _ _ HU).
      apply (up_inst_vsub Hsc G _ k vs Ts Us (fun x => var_t x U0)); auto.
    + (* the arguments, contravariantly *)
      intros i U' V' HU' HV'.
      apply nth_error_map_inv in HU' as [A [HA ->]].
      rewrite nth_error_map, HA in HV'; injection HV' as <-.
      apply (proj1 (lift_ok Hsc Hobj) _ _ (HUs _ _ HA)).
      apply (up_inst_vsub Hsc G _ k (map neg vs) Us Ts (fun x => var_t x A)); auto.
      exact (Hargs _ _ HA).
    + (* the bounds of the method's type parameters *)
      intros i l u l' u' Hi Hi'.
      apply nth_error_map_inv in Hi as [[l0 u0] [Hi0 He]]; injection He as -> ->.
      rewrite nth_error_map, Hi0 in Hi'; injection Hi' as <- <-.
      destruct (lift_ok_rng Hsc Hobj _ _ HD _ _ _ Hi0) as [Hl Hu].
      split.
      * apply Hl.
        apply (up_inst_vsub Hsc G _ k vs Ts Us (fun x => vb (var_t x) l0)); auto.
        intros x v Hx; exact (proj1 (mono_rng_entry vs Dm i l0 u0 x v Hrng Hi0 Hx)).
      * apply Hu.
        apply (up_inst_vsub Hsc G _ k (map neg vs) Us Ts (fun x => vb (var_t x) u0)); auto.
        intros x w Hx; apply nth_error_map_inv in Hx as [v [Hx ->]].
        exact (proj2 (mono_rng_entry vs Dm i l0 u0 x v Hrng Hi0 Hx)).
    + (* the variances in the method's type parameters *)
      intros i U' V' j HU' HV' Hj; rewrite Hk in Hj.
      apply nth_error_map_inv in HU' as [A [HA ->]].
      rewrite nth_error_map, HA in HV'; injection HV' as <-.
      rewrite (proj1 (var_occurs_subst A _ j (fixes_up_lt k _ j Hj))).
      rewrite (proj1 (var_occurs_subst A _ j (fixes_up_lt k _ j Hj))); reflexivity.
    + (* one declared type *)
      intros i U' V' HU' HV'.
      apply nth_error_map_inv in HU' as [A [HA ->]].
      rewrite nth_error_map, HA in HV'; injection HV' as <-.
      exists A, (inst Us), (inst Ts); rewrite Hk; split; reflexivity.
  - pose proof (CT_class_ok Hct C cd HC) as Hcls.
    pose proof (class_super_mono Hcls) as Hmono; pose proof (class_super_ok Hcls) as Hsup.
    destruct (IH (map (subst (inst Ts)) (snd (csuper cd)))) as [s' [Hs' Hsub]].
    + destruct (csuper cd) as [D Vs]; cbn [fst snd] in *.
      apply (lift_ninst Hsc Hobj) with [crng cd] (map fst (cparams cd)); auto;
        rewrite length_map; auto.
    + exists s'; split; auto; econstructor; eauto.
Qed.

(** Lemma 20 (main text Lemma 3): subtyping specializes method types.
    Lemma 19 (subclassing preserves method types) is the case of a method
    the subclass declares: override makes its signature the superclass's.
    The method half of the subsumption principle; the argument has the
    shape of [sd_ftype]'s, with W-Meth's variance premises (parameter
    types and bounds contravariant, result covariant) in place of W-Cls's
    on fields. *)
Lemma sd_mtype G N N' : sd G N N' ->
  forall m s, mtype m N' s -> exists s', mtype m N s' /\ sig_sub G s' s.
Proof.
  induction 1 as [G C Ts D Us cd HC HCD Hlen Hsd IH | G C Ts Us Hl1 Hl2 Hvs];
    intros m s Hm.
  - destruct (IH m s Hm) as [s' [Hs' Hsub]]; exists s'; split; auto.
    destruct (find m (cmethods cd)) as [md|] eqn:Hfind; [|econstructor; eauto].
    pose proof (meth_override (CT_method_ok Hct C cd m md HC (find_In _ _ _ Hfind))) as Hover.
    destruct (mtype_exists_args m _ s' Hs' (snd (csuper cd))) as [s0 Hs0];
      [simpl; rewrite length_map; reflexivity|].
    simpl in Hs0; rewrite <- surjective_pairing in Hs0.
    rewrite (Hover s0 Hs0) in Hs0.
    rewrite (mtype_det m _ s' Hs' _ (mtype_subst Hsc Hmc m _ _ Hs0 (inst Ts))).
    econstructor; eauto.
  - apply (mtype_vargs G m (C, Us) s Hm Ts); split; [|split]; auto.
Qed.

End Methods.
