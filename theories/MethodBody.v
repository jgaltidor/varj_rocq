(** * Expression substitution and method bodies (TameFJ Lemmas 25–26 and
    38–40)

    Because T-Subs can raise an expression's type to any well-formed
    supertype, expression substitution keeps the exact type and output
    context: substituting for each variable an expression of the
    variable's own type ([typing_evsubst]).  A value whose type is a
    subtype is first raised with T-Subs ([typing_evsubst_st]); narrowing
    the variable environment ([typing_narrow]) is Lemma 26.

    A method body is typed with the signature that mtype finds for it,
    with [this] given the receiver's class type ([mbody_typing], Lemma 38). *)

From Stdlib Require Import List Arith Lia.
Import ListNotations.
From VarJ Require Import Syntax ClassTable Variance Subtyping SubtypingFacts Lookup
  Wellform WellformFacts UBound WellformSubst Typing TypingFacts ClassTableFacts
  TypingSubst MatchFacts LookupFacts Inversion.

(** ** Expression substitution (TameFJ Lemmas 25–26) *)

Lemma typing_evsubst G Γ e T Ds :
  typing G Γ e T Ds ->
  forall Γ' vs,
    (forall n U, nth_error Γ n = Some U -> typing G Γ' (nth n vs (EVar n)) U []) ->
    typing G Γ' (evsubst vs e) T Ds.
Proof.
  induction 1 as [G Γ n T Hn
                 | G Γ C Ts fs Us es Hokn Hf HUs Hes Hft Hty IHty
                 | G Γ e f D C Ts T He IHe Hf
                 | G Γ e U T Ds He IHe Hs Hctx HokT
                 | G Γ e D C Ts m Dm Us U Ps es Tas Tms He IHe Hm HPs HlenP HlenTms HTas HUs
                     Hes IHes Hmatch Hargs Hb];
    intros Γ' vs Hvs; cbn [evsubst].
  - apply Hvs; exact Hn.
  - apply T_New with fs Us; auto; [rewrite length_map; auto|].
    intros i e U Hi HU; apply nth_error_map_inv in Hi as [e0 [Hi ->]]; eauto.
  - eapply T_Field; eauto.
  - eapply T_Subs; eauto.
  - eapply T_Invk; eauto; try (rewrite length_map; auto).
    intros i ei Ti Hi HTi; apply nth_error_map_inv in Hi as [e0 [Hi ->]]; eauto.
Qed.

(** The substituted expressions may have subtypes of the variables' types. *)
Lemma typing_evsubst_st G Γ e T Ds Γ' vs :
  typing G Γ e T Ds ->
  (forall n U, nth_error Γ n = Some U ->
     exists U', typing G Γ' (nth n vs (EVar n)) U' [] /\ st G (Some U') (Some U) /\ ok_t G U) ->
  typing G Γ' (evsubst vs e) T Ds.
Proof.
  intros H Hvs; apply (typing_evsubst _ _ _ _ _ H); intros n U Hn.
  destruct (Hvs _ _ Hn) as [U' [Hty [Hst Hok]]].
  apply T_Subs with (U := U') (Ds := []); auto; [|exact I].
  cbn [app size]; rewrite ren_shift0; exact Hst.
Qed.

(** TameFJ Lemma 26: the variables' types may be narrowed.  Only the
    entries that change need a well-formed old type. *)
Lemma typing_narrow G Γ e T Ds :
  typing G Γ e T Ds ->
  forall Γ', length Γ' = length Γ ->
  (forall n U U', nth_error Γ n = Some U -> nth_error Γ' n = Some U' ->
     U' = U \/ (st G (Some U') (Some U) /\ ok_t G U)) ->
  typing G Γ' e T Ds.
Proof.
  induction 1 as [G Γ n T Hn
                 | G Γ C Ts fs Us es Hokn Hf HUs Hes Hft Hty IHty
                 | G Γ e f D C Ts T He IHe Hf
                 | G Γ e U T Ds He IHe Hs Hctx HokT
                 | G Γ e D C Ts m Dm Us U Ps es Tas Tms He IHe Hm HPs HlenP HlenTms HTas HUs
                     Hes IHes Hmatch Hargs Hb];
    intros Γ' Hlen HΓ.
  - destruct (nth_error Γ' n) as [U'|] eqn:E.
    + destruct (HΓ _ _ _ Hn E) as [->|[Hst Hok]]; [apply T_Var; exact E|].
      apply T_Subs with (U := U') (Ds := []); [apply T_Var; exact E| |exact I|exact Hok].
      cbn [app size]; rewrite ren_shift0; exact Hst.
    + apply nth_error_None in E; assert (n < length Γ) by (apply nth_error_Some; congruence); lia.
  - apply T_New with fs Us; eauto.
  - eapply T_Field; eauto.
  - eapply T_Subs; eauto.
  - eapply T_Invk; eauto.
Qed.

(** ** Lookup facts (TameFJ Lemmas 39–40) *)

(** TameFJ Lemma 39. *)
Lemma mtype_mbody m N s : mtype m N s -> exists e, mbody m N e.
Proof.
  induction 1 as [m C Ts cd md HC Hm Hl | m C Ts cd s HC Hm Hl _ [e He]].
  - eexists; eapply MB_Class; eauto.
  - exists e; eapply MB_Super; eauto.
Qed.

(** TameFJ Lemma 40 is [ftype_fields] in [LookupFacts.v].  Field lookup
    is a function. *)
Lemma ftype_det f N T : ftype f N T -> forall T', ftype f N T' -> T = T'.
Proof.
  induction 1 as [f C Ts cd S HC Hf _ | f C Ts cd T HC Hf _ _ IH]; intros T' H';
    inversion H'; subst; rewrite HC in *; match goal with H : Some _ = Some _ |- _ =>
      injection H as <- end; try congruence; auto.
Qed.

(** ** Method bodies are well typed (TameFJ Lemma 38) *)

Lemma rmorph_nil_group G : rmorph ([] :: G) G (fun i => i).
Proof.
  intros x [l u] Hx; rewrite lookup_nil_group in Hx; rewrite Hx; unfold emap; cbn [fst snd].
  destruct l, u; cbn [bmap option_map]; rewrite ?ren_id; reflexivity.
Qed.

Lemma refines_nil_group G : refines ([] :: G) G.
Proof. intros x; left; apply lookup_nil_group. Qed.

Lemma refines_nil_group' G : refines G ([] :: G).
Proof. intros x; left; symmetry; apply lookup_nil_group. Qed.

Lemma closed_b_ext n b σ τ :
  closed_b n b -> (forall i, i < n -> σ i = τ i) -> bsubst σ b = bsubst τ b.
Proof. destruct b; simpl; intros Hc H; [f_equal; apply Hc; exact H|reflexivity]. Qed.

Lemma subst_self C k Ts :
  subst (up k (inst Ts)) (self_type C k (length Ts)) = ren (shift k) (TEx [] C Ts).
Proof.
  unfold self_type; rewrite subst_TEx, ren_TEx; cbn [map length]; f_equal.
  rewrite map_map; apply nth_error_ext; intros i.
  rewrite !nth_error_map, nth_error_seq.
  destruct (Nat.ltb_spec i (length Ts)) as [Hi|Hi].
  - destruct (nth_error Ts i) as [T|] eqn:E; [|apply nth_error_None in E; lia].
    cbn [option_map subst]; rewrite up_0, up_ge by lia; f_equal.
    replace (k + (0 + i) - k) with i by lia; unfold inst; rewrite (nth_error_nth _ _ _ E).
    apply ren_ext; intros; rewrite upren_0; reflexivity.
  - rewrite (proj2 (nth_error_None Ts i)) by lia; reflexivity.
Qed.

Section Body.

Hypothesis Hct : CT_ok.

(** A class type's arguments are within the class's bounds. *)
Lemma ok_nil_ex G C Ts cd :
  ok_t G (TEx [] C Ts) -> CT C = Some cd ->
  length Ts = length (cparams cd) /\
  (forall i T, nth_error Ts i = Some T -> ok_t G T) /\
  (forall i l u T, nth_error (crng cd) i = Some (l, u) -> nth_error Ts i = Some T ->
     st G (bsubst (inst Ts) l) (Some T) /\ st G (Some T) (bsubst (inst Ts) u)).
Proof.
  intros H HC; inversion H as [|G0 D0 C0 Ts0 _ HN]; subst.
  inversion HN as [G1 E|G1 C1 Ts1 cd1 HC1 Hlen Hok Hb]; subst.
  - rewrite (CT_Object Hct) in HC; discriminate.
  - rewrite HC in HC1; injection HC1 as <-; split; [auto|split].
    + intros i T Hi; rewrite <- (ren_id T).
      eapply (ok_t_ren (CT_super_closed Hct) (CT_params_closed Hct));
        [eapply Hok; eauto|apply rmorph_nil_group].
    + intros i l u T Hi HT; destruct (Hb _ _ _ _ Hi HT) as [A B].
      split; eapply (proj2 (proj2 (proj2 sub_refine))); eauto; apply refines_nil_group.
Qed.

Lemma ok_ex_nil G C Ts : ok_n G C Ts -> ok_t G (TEx [] C Ts).
Proof.
  intros H; apply W_T; [apply ok_rng_nil|].
  pose proof (proj1 (proj2 (ok_ren (CT_super_closed Hct) (CT_params_closed Hct)))
                _ _ _ H _ _ (rmorph_shift [] G)) as H'.
  rewrite (map_ext _ (fun t => t)) in H' by apply ren_shift0; rewrite map_id in H'; exact H'.
Qed.

(** Instantiating a class's parameters with a well-formed class type's
    arguments. *)
Lemma wfs_inst G C Ts cd :
  ok_t G (TEx [] C Ts) -> CT C = Some cd -> ok_G G -> wfs [crng cd] G (inst Ts).
Proof.
  intros H HC HG; destruct (ok_nil_ex _ _ _ _ H HC) as [Hlen [Hok Hb]].
  assert (Hlook : forall x e, lookup [crng cd] x = Some e ->
            nth_error (crng cd) x = Some e /\ exists T, nth_error Ts x = Some T /\ inst Ts x = T).
  { intros x e Hx; destruct (Nat.lt_ge_cases x (length (crng cd))) as [Hlt|Hge].
    - rewrite lookup_here in Hx by auto; split; auto.
      unfold crng in Hlt; rewrite length_map in Hlt.
      destruct (nth_error Ts x) as [T|] eqn:E; [|apply nth_error_None in E; lia].
      exists T; split; auto; unfold inst; apply nth_error_nth; exact E.
    - rewrite lookup_ge in Hx by auto; discriminate. }
  apply (wfs_intro (CT_super_closed Hct)); auto.
  - intros x l u Hx; destruct (Hlook _ _ Hx) as [Hx' [T [HT ->]]]; exact (Hb _ _ _ _ Hx' HT).
  - intros x Hx; destruct (lookup [crng cd] x) as [e|] eqn:E; [|congruence].
    destruct (Hlook _ _ E) as [_ [T [HT ->]]]; eauto.
Qed.

(** The superclass of a well-formed class type is well formed (TameFJ
    Lemma 22). *)
Lemma ok_super G C Ts cd :
  ok_t G (TEx [] C Ts) -> CT C = Some cd -> ok_G G ->
  ok_t G (TEx [] (fst (csuper cd)) (map (subst (inst Ts)) (snd (csuper cd)))).
Proof.
  intros H HC HG; apply ok_ex_nil.
  destruct (CT_class_ok Hct _ _ HC) as [_ [_ [_ [HN _]]]].
  exact (proj1 (proj2 (ok_subst (CT_super_closed Hct) (CT_params_closed Hct)))
           _ _ _ HN _ _ (wfs_inst _ _ _ _ H HC HG)).
Qed.

(** The class's own type is well formed inside a method of the class. *)
Lemma self_ok C cd Dm :
  CT C = Some cd -> ok_t [Dm; crng cd] (self_type C (length Dm) (length (cparams cd))).
Proof.
  intros HC; unfold self_type; apply W_T; [apply ok_rng_nil|].
  assert (Hvar : forall i T, nth_error (map (fun i => TVar (length Dm + i)) (seq 0 (length (cparams cd)))) i
                   = Some T -> T = TVar (length Dm + i) /\ i < length (cparams cd)).
  { intros i T Hi; rewrite nth_error_map, nth_error_seq in Hi.
    destruct (Nat.ltb_spec i (length (cparams cd))); [|discriminate].
    injection Hi as <-; auto. }
  assert (Hlook : forall i l u, nth_error (crng cd) i = Some (l, u) ->
            lookup ([] :: [Dm; crng cd]) (length Dm + i) =
            Some (bmap (ren (shift (length Dm))) l, bmap (ren (shift (length Dm))) u)).
  { intros i l u Hi; rewrite lookup_nil_group, lookup_there.
    assert (i < length (crng cd)) by (apply nth_error_Some; congruence).
    rewrite lookup_here, Hi by auto; reflexivity. }
  apply W_N with cd; auto; [rewrite length_map, length_seq; auto| |].
  - intros i T Hi; destruct (Hvar _ _ Hi) as [-> Hlt]; apply W_X.
    destruct (nth_error (crng cd) i) as [[l u]|] eqn:E.
    + intros HN; pose proof (Hlook _ _ _ E) as HL; unfold rng, entry, bnd in *; congruence.
    + apply nth_error_None in E; unfold crng in E; rewrite length_map in E; lia.
  - intros i l u T Hi HT; destruct (Hvar _ _ HT) as [-> Hlt].
    destruct (CT_params_closed Hct _ _ _ _ _ HC Hi) as [Hcl Hcu].
    assert (Hs : forall b, closed_b (length (cparams cd)) b ->
              bsubst (inst (map (fun i => TVar (length Dm + i)) (seq 0 (length (cparams cd))))) b =
              bmap (ren (shift (length Dm))) b).
    { intros b Hc; rewrite <- bsubst_ren; apply (closed_b_ext _ _ _ _ Hc); intros j Hj.
      unfold inst, shift; apply nth_error_nth; rewrite nth_error_map, nth_error_seq.
      destruct (Nat.ltb_spec j (length (cparams cd))); [reflexivity|lia]. }
    rewrite !Hs by auto.
    pose proof (Hlook _ _ _ Hi) as HL; unfold rng, entry, bnd in *.
    split; [eapply ST_LBound|eapply ST_UBound]; exact HL.
Qed.

(** The class type C<T̄> is a ≺: subtype of its superclass, instantiated. *)
Lemma sd_super_inst G C Ts cd :
  ok_t G (TEx [] C Ts) -> CT C = Some cd -> ok_G G ->
  sd G (C, Ts) (nsubst (inst Ts) (csuper cd)).
Proof.
  intros H HC HG; destruct (ok_nil_ex _ _ _ _ H HC) as [Hlen _].
  destruct (csuper cd) as [D Vs] eqn:ES; unfold nsubst; cbn [fst snd].
  apply SD_Super with cd; auto.
  - intros E; subst D; destruct Hct as [_ [_ [Hacc _]]].
    apply (acc_irrefl superclass C (Hacc C)); exists cd; rewrite ES; auto.
  - rewrite ES; cbn [nsubst fst snd]; apply sd_refl.
    pose proof (ok_super _ _ _ _ H HC HG) as Hs; rewrite ES in Hs.
    exact (ok_ex_arity (CT_Object Hct) _ _ _ _ Hs).
Qed.

(** TameFJ Lemma 38.  [e] lives in the scope of the method's group, inside
    [G]; the parameters have the types mtype gives, and [this] the
    receiver's class type. *)
Lemma mbody_typing m N e :
  mbody m N e ->
  forall G Dm Us U, mtype m N (Dm, Us, U) -> ok_G G -> ok_t G (TEx [] (fst N) (snd N)) ->
  typing (Dm :: G) (Us ++ [ren (shift (length Dm)) (TEx [] (fst N) (snd N))]) e U [].
Proof.
  pose proof (CT_super_closed Hct) as Hsc; pose proof (CT_params_closed Hct) as Hpc.
  induction 1 as [m C Ts cd md HC Hfind Hlen | m C Ts cd e HC Hfind Hlen Hb IH];
    intros G Dm Us U Hmt HG Hok; cbn [fst snd] in *.
  - (* MB_Class *)
    pose proof (mtype_det _ _ _ Hmt _ (MT_Class m C Ts cd md HC Hfind Hlen)) as E.
    unfold sig_subst, sig_of in E; injection E as -> -> ->.
    destruct (CT_class_ok Hct _ _ HC) as [_ [_ [_ [_ [_ HM]]]]].
    destruct (HM _ _ (find_In _ _ _ Hfind)) as [HDm [_ [HUsok [_ [_ [_ [_ Hty]]]]]]].
    cbv zeta in Hty.
    set (Dm0 := mtparams md) in *.
    pose proof (wfs_inst _ _ _ _ Hok HC HG) as Hw.
    pose proof (proj1 (proj2 (proj2 (ok_subst Hsc Hpc))) _ _ HDm _ _ Hw) as HDm'.
    destruct (typing_subst_ok Hct _ _ _ _ _ Hty
                (map (esubst (up (length Dm0) (inst Ts))) Dm0 :: G) (up (length Dm0) (inst Ts)))
      as [T' [Ds' [τ [Hty' [_ [_ [_ [_ Hnil]]]]]]]].
    + intros n T Hn; destruct (Nat.lt_ge_cases n (length (margs md))) as [Hlt|Hge].
      * rewrite nth_error_app1 in Hn by auto; eauto.
      * rewrite nth_error_app2 in Hn by auto.
        destruct (n - length (margs md)) as [|k]; cbn in Hn; [|destruct k; discriminate].
        injection Hn as <-; apply self_ok; auto.
    + apply smorph_up; auto; destruct Hw as [Hm _]; exact Hm.
    + intros x Hx; destruct Hw as [_ [Hokσ _]].
      destruct (Nat.lt_ge_cases x (length Dm0)) as [Hlt|Hge].
      * unfold up; destruct (Nat.ltb_spec x (length Dm0)); [|lia].
        apply W_X; rewrite lookup_here by (rewrite length_map; auto).
        rewrite nth_error_map; destruct (nth_error Dm0 x) eqn:E; [discriminate|].
        apply nth_error_None in E; lia.
      * rewrite up_ge by auto.
        pose proof (rmorph_shift (map (esubst (up (length Dm0) (inst Ts))) Dm0) G) as Hr.
        rewrite length_map in Hr.
        eapply (ok_t_ren Hsc Hpc); [apply Hokσ|exact Hr].
        rewrite lookup_ge in Hx by auto; destruct (lookup [crng cd] (x - length Dm0)); auto.
        simpl in Hx; congruence.
    + split; [exact HG|rewrite app_nil_r; exact HDm'].
    + destruct (Hnil eq_refl) as [-> ->].
      rewrite map_app in Hty'; cbn [map] in Hty'.
      rewrite <- Hlen, subst_self in Hty'; rewrite length_map; exact Hty'.
  - (* MB_Super *)
    inversion Hmt as [|m0 C0 Ts0 cd0 s0 HC0 Hf0 Hl0 Hmt0]; subst; [congruence|].
    rewrite HC in HC0; injection HC0 as <-.
    pose proof (ok_super _ _ _ _ Hok HC HG) as Hok'.
    specialize (IH G Dm Us U Hmt0 HG).
    unfold nsubst in IH; cbn [fst snd] in IH; specialize (IH Hok').
    apply (typing_narrow _ _ _ _ _ IH); [rewrite !length_app; reflexivity|].
    intros n V V' Hn Hn'; destruct (Nat.lt_ge_cases n (length Us)) as [Hlt|Hge].
    + rewrite nth_error_app1 in Hn, Hn' by auto; left; congruence.
    + rewrite nth_error_app2 in Hn, Hn' by auto.
      destruct (n - length Us) as [|k]; cbn in Hn, Hn'; [|destruct k; discriminate].
      injection Hn as <-; injection Hn' as <-; right; split.
      * apply (st_weaken Hsc Dm _ (Some (TEx [] C Ts))
                 (Some (TEx [] (fst (csuper cd)) (map (subst (inst Ts)) (snd (csuper cd)))))).
        apply ST_SE, SE_SD.
        apply (proj1 sub_refine _ _ _ (sd_super_inst _ _ _ _ Hok HC HG)), refines_nil_group'.
      * exact (ok_t_ren Hsc Hpc _ _ _ _ Hok' (rmorph_shift Dm G)).
Qed.

(** TameFJ Lemma 28: mtype gives a well-formed signature, in the scope of
    the receiver's class type. *)
Lemma mtype_ok m N s :
  mtype m N s ->
  forall G, ok_G G -> ok_t G (TEx [] (fst N) (snd N)) ->
  let '(Dm, Us, U) := s in
  ok_rng G Dm /\ ok_t (Dm :: G) U /\ (forall i T, nth_error Us i = Some T -> ok_t (Dm :: G) T).
Proof.
  pose proof (CT_super_closed Hct) as Hsc; pose proof (CT_params_closed Hct) as Hpc.
  induction 1 as [m C Ts cd md HC Hfind Hlen | m C Ts cd s HC Hfind Hlen _ IH];
    intros G HG Hok; cbn [fst snd] in *.
  - destruct (CT_class_ok Hct _ _ HC) as [_ [_ [_ [_ [_ HM]]]]].
    destruct (HM _ _ (find_In _ _ _ Hfind)) as [HDm [HU [HUs _]]].
    cbv zeta in HU, HUs.
    pose proof (wfs_inst _ _ _ _ Hok HC HG) as Hw.
    pose proof (proj1 (proj2 (proj2 (ok_subst Hsc Hpc))) _ _ HDm _ _ Hw) as HDm'.
    pose proof (wfs_up Hsc Hpc _ _ _ _ Hw (ok_rng_facts _ _ HDm')) as Hw'.
    cbn [sig_subst sig_of]; split; [exact HDm'|split].
    + exact (proj1 (ok_subst Hsc Hpc) _ _ HU _ _ Hw').
    + intros i T Hi; apply nth_error_map_inv in Hi as [T0 [Hi ->]].
      exact (proj1 (ok_subst Hsc Hpc) _ _ (HUs _ _ Hi) _ _ Hw').
  - apply IH; auto; unfold nsubst; cbn [fst snd]; exact (ok_super _ _ _ _ Hok HC HG).
Qed.

(** ** Pieces of subject reduction *)

Lemma fields_det C fs : fields C fs -> forall fs', fields C fs' -> fs = fs'.
Proof.
  induction 1 as [|C cd gs HC _ IH]; intros fs' H; inversion H as [|C0 cd0 gs0 HC0 Hg]; subst.
  - reflexivity.
  - rewrite (CT_Object Hct) in HC0; discriminate.
  - rewrite (CT_Object Hct) in HC; discriminate.
  - rewrite HC in HC0; injection HC0 as <-; rewrite (IH _ Hg); reflexivity.
Qed.

(** TameFJ Lemma 30, for an empty output context: such a derivation ends
    with T-Var, T-New or T-Subs, whose types are well formed. *)
Lemma typing_nil_ok G Γ e T : typing G Γ e T [] -> ok_env G Γ -> ok_t G T.
Proof.
  intros H HΓ; remember (@nil rng) as Ds; destruct H; subst; try discriminate; eauto.
  unfold out in HeqDs; apply app_eq_nil in HeqDs as [_ E]; discriminate.
Qed.

(** A substitution to the empty context from a group with witnesses. *)
Lemma smorph_pack_nil D Ws :
  length Ws = length D ->
  (forall i l u W, nth_error D i = Some (l, u) -> nth_error Ws i = Some W ->
     st [] (bsubst (pack Ws 0) l) (Some W) /\ st [] (Some W) (bsubst (pack Ws 0) u)) ->
  smorph [D] [] (pack Ws 0).
Proof.
  intros Hlen Hb x l u Hx.
  assert (Hw : wits [] [] D Ws).
  { split; auto; intros i l0 u0 W Hi HW; destruct (Hb _ _ _ _ Hi HW) as [A B].
    split; eapply (proj2 (proj2 (proj2 sub_refine))); eauto; apply refines_nil_group'. }
  destruct (smorph_pack _ _ _ _ Hw _ _ _ Hx) as [A B].
  split; eapply (proj2 (proj2 (proj2 sub_refine))); eauto; apply refines_nil_group.
Qed.

(** Subject reduction, case R-Field: the field's value has a subtype of
    the field type, with the receiver's group instantiated by witnesses. *)
Lemma field_reduct Γ C Ts vs f D C0 Ts0 T fs i v :
  typing [] Γ (ENew C Ts vs) (TEx D C0 Ts0) [] -> ftype f (C0, Ts0) T ->
  fields C fs -> nth_error fs i = Some f -> nth_error vs i = Some v ->
  exists U τ, typing [] Γ v U [] /\ smorph [D] [] τ /\ st [] (Some U) (Some (subst τ T)).
Proof.
  intros Hty Hf Hfs Hfi Hv.
  pose proof (CT_super_closed Hct) as Hsc; pose proof (CT_fields_closed Hct) as Hfc.
  destruct (value_typing Hct _ _ _ _ _ _ Hty) as [_ [D' [C' [Us [Ws [E [Hlen [Hb Hsd]]]]]]]].
  injection E as <- <- <-.
  pose proof (ftype_subst Hsc Hfc _ _ _ Hf (pack Ws 0)) as Hf'; unfold nsubst in Hf'; cbn [fst snd] in Hf'.
  destruct (sd_ftype Hct _ _ _ Hsd _ _ Hf') as [T' [HT' Hst]].
  destruct (inv_new Hsc _ _ _ _ _ _ _ Hty) as [fs0 [Us0 [_ [Hfs0 [HlU [Hlv [Hft [Htys _]]]]]]]].
  rewrite (fields_det _ _ Hfs0 _ Hfs) in HlU, Hlv, Hft.
  assert (Hi : i < length fs) by (apply nth_error_Some; congruence).
  destruct (nth_error Us0 i) as [U|] eqn:HU; [|apply nth_error_None in HU; lia].
  rewrite (ftype_det _ _ _ (Hft _ _ _ Hfi HU) _ HT') in HU.
  exists T', (pack Ws 0); split; [eapply Htys; eauto|split; [apply smorph_pack_nil; auto|exact Hst]].
Qed.

End Body.
