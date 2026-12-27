(** * Match and sift

    Transitivity of ≺: (Appendix B, Lemma 22), and the replacement for
    Lemma 26 (invariance fixes type instantiations): two derivations of
    match's ≺: premise from the same type instantiate a pinned method type
    variable with equivalent types (gap 7 in [docs/references.md]). *)

From Stdlib Require Import List Arith Lia Bool Relations Wellfounded.
Import ListNotations.
From VarJ Require Import Syntax ClassTable Variance Subtyping SubtypingFacts Lookup
  Wellform Typing TypingFacts TypingSubst ClassTableFacts LookupFacts.

(** v(T, U) is transitive.  [vsub G v T U] (in [Subtyping.v]) relates T
    and U as variance v allows: T <: U for covariance (+), U <: T for
    contravariance (−), both for invariance (o), and nothing for
    bivariance ( * ).  In Rocq the four variances are [Co], [Contra],
    [Inv] and [Bi], and each case of [vsub] is a rule: [V_Co], [V_Contra],
    [V_Inv], [V_Bi].

    A short proof to step through after [value_new_cons]: case analysis on
    the variance, [inversion] to get each [vsub]'s premises, and
    transitivity of <: (rule [ST_Tran]). *)
Lemma vsub_trans G v T U V : vsub G v T U -> vsub G v U V -> vsub G v T V.
Proof.
  intros H1 H2.
  (* H1 : vsub G v T U, H2 : vsub G v U V.  Goal: vsub G v T V *)
  destruct v.
  (* One goal per variance, in the order of their declaration in
     [Syntax.v]: vsub G Co T V, then Contra, Inv and Bi. *)
  - (* Case Co (+).  Goal: vsub G Co T V *)
    inversion H1.
    (* H1 can only come from rule V_Co, so its premise holds:
         H : st G (Some T) (Some U)
       [inversion] also adds equations (H0, H4, H5) between the rule's
       variables and ours. *)
    inversion H2.
    (* Likewise H3 : st G (Some U) (Some V), with more equations. *)
    subst.
    (* [subst] uses up the equations, leaving H and H3. *)
    apply V_Co.
    (* Goal: st G (Some T) (Some V), V_Co's premise *)
    eapply ST_Tran.
    (* ST_Tran: if B1 <: B2 and B2 <: B3, then B1 <: B3.  [eapply] leaves
       B2 as a placeholder ?B2 for a later step to fill in.  Goals:
         st G (Some T) ?B2   and   st G ?B2 (Some V) *)
    + exact H.     (* fills in ?B2 := Some U *)
    + exact H3.    (* st G (Some U) (Some V) *)
  - (* Case Contra (−): the same, with each subtyping reversed. *)
    inversion H1; inversion H2; subst.
    apply V_Contra.
    (* Goal: st G (Some V) (Some T), from V <: U and U <: T.  [eauto]
       finds the premises of ST_Tran among the hypotheses, as the Co case
       did by hand. *)
    eapply ST_Tran; eauto.
  - (* Case Inv (o): V_Inv has two premises, T <: V and V <: T. *)
    inversion H1; inversion H2; subst.
    apply V_Inv.
    + eapply ST_Tran; eauto.
    + eapply ST_Tran; eauto.
  - (* Case Bi ( * ): V_Bi has no premises, so any T and V are related. *)
    apply V_Bi.
Qed.

Lemma acc_irrefl {A} (R : A -> A -> Prop) x : Acc R x -> ~ R x x.
Proof. induction 1 as [x _ IH]; intros Hxx; exact (IH x Hxx Hxx). Qed.

(** ≺: only goes up the class hierarchy. *)
Lemma sd_super_rt G N N' : sd G N N' -> clos_refl_trans cname superclass (fst N') (fst N).
Proof.
  induction 1 as [G C Ts D Us cd HC _ _ _ IH | G C Ts Us _ _ _]; simpl in *.
  - eapply rt_trans; [exact IH | apply rt_step; exists cd; auto].
  - apply rt_refl.
Qed.

Section Trans.

Hypothesis Hct : CT_ok.

Let Hsc := CT_super_closed Hct.
Let Hobj := CT_Object Hct.

(** The case SD-Var then anything: C<T̄> ≺: C<Ū> by variance, and C<Ū> ≺: N. *)
Lemma sd_vargs_trans G N2 N3 : sd G N2 N3 ->
  forall Ts, vargs G (fst N2) Ts (snd N2) -> sd G (fst N2, Ts) N3.
Proof.
  induction 1 as [G C Us E Vs cd HC HCE Hlen _ IH | G C Us Vs Hl1 Hl2 Hv2];
    intros Ts [HlT [HlU Hv1]]; simpl in *.
  - unfold VT in HlT, HlU, Hv1; rewrite HC, length_map in HlT, HlU; rewrite HC in Hv1.
    apply SD_Super with cd; auto; try lia.
    pose proof (CT_class_ok Hct C cd HC) as Hcls.
    pose proof (class_super_mono Hcls) as Hmono; pose proof (class_super_ok Hcls) as Hsup.
    apply (IH (map (subst (inst Ts)) (snd (csuper cd)))).
    destruct (csuper cd) as [D Ws]; cbn [fst snd] in *.
    apply (lift_ninst Hsc Hobj) with [crng cd] (map fst (cparams cd)); auto;
      rewrite length_map; lia.
  - apply SD_Var; auto.
    intros i v T V Hv HT HV.
    destruct (nth_error Us i) as [U|] eqn:HU.
    2: { apply nth_error_None in HU.
         assert (i < length Ts) by (apply nth_error_Some; congruence); lia. }
    eapply vsub_trans; eauto.
Qed.

(** Lemma 22: transitivity of ≺:. *)
Lemma sd_trans G N1 N2 N3 : sd G N1 N2 -> sd G N2 N3 -> sd G N1 N3.
Proof.
  intros H12; revert N3.
  induction H12 as [G C Ts D Us cd HC HCD Hlen Hsd IH | G C Ts Us Hl1 Hl2 Hv];
    intros [E Vs] H23.
  - specialize (IH _ H23).
    destruct (Nat.eq_dec C E) as [<-|HCE]; [|apply SD_Super with cd; auto].
    exfalso; apply (acc_irrefl (clos_trans cname superclass) C).
    + apply Acc_clos_trans, (CT_acyclic Hct).
    + apply sd_super_rt in IH; simpl in IH.
      eapply clos_rt_t; [exact IH | apply t_step; exists cd; auto].
  - apply (sd_vargs_trans G (C, Us) (E, Vs) H23 Ts); split; auto.
Qed.

Lemma sdr_trans G R1 R2 R3 : sdr G R1 R2 -> sdr G R2 R3 -> sdr G R1 R3.
Proof.
  intros H1 H2; inversion H1; subst; inversion H2; subst; [|constructor].
  constructor; eapply sd_trans; eauto.
Qed.

End Trans.

(** Two ≺: derivations from the same class type to the same class meet
    there at the same arguments W̄, related by the class's variances to
    both targets' arguments. *)
Lemma sd_common G N N1 : sd G N N1 ->
  forall N2, fst N2 = fst N1 -> sd G N N2 ->
  exists Ws, length Ws = length (VT (fst N1)) /\
    forall k v W V1 V2, nth_error (VT (fst N1)) k = Some v ->
    nth_error Ws k = Some W -> nth_error (snd N1) k = Some V1 ->
    nth_error (snd N2) k = Some V2 -> vsub G v W V1 /\ vsub G v W V2.
Proof.
  induction 1 as [G C Ts D Us cd HC HCD Hlen Hsd IH | G C Ts Us Hl1 Hl2 Hv];
    intros [D2 Vs2] HD2 H2; simpl in *; subst D2.
  - inversion H2; subst; [|contradiction].
    match goal with H : CT C = Some _ |- _ => rewrite HC in H; injection H as <- end.
    apply (IH (D, Vs2)); auto.
  - inversion H2; subst; [contradiction|].
    exists Ts; split; auto; intros k v W V1 V2 Hk HW HV1 HV2; split; eauto.
Qed.

(** The replacement for Lemma 26.  [U1] and [U2] are one declared argument
    type [S] seen through two instantiations of the receiver's class, as
    [sig_sub] gives them.  If a method type variable [j] occurs in [U1] and
    sift keeps [U1], then [j] is pinned, and two ≺: derivations from the
    same [R] instantiate it with equivalent types. *)
Lemma pin_equiv G n S σ1 σ2 j R Ts1 Ts2 θ1 θ2 :
  j < n ->
  occurs j (subst (up n σ1) S) = true -> keep n (subst (up n σ1) S) = true ->
  length Ts1 = grp_len (subst (up n σ1) S) -> length Ts2 = grp_len (subst (up n σ2) S) ->
  sdr G R (subst (cons_n Ts1 θ1) (body (subst (up n σ1) S))) ->
  sdr G R (subst (cons_n Ts2 θ2) (body (subst (up n σ2) S))) ->
  st G (Some (θ1 j)) (Some (θ2 j)) /\ st G (Some (θ2 j)) (Some (θ1 j)).
Proof.
  intros Hj Hocc Hkeep HT1 HT2 H1 H2.
  assert (Hpin : pinned j (subst (up n σ1) S) = true).
  { unfold keep in Hkeep; rewrite forallb_forall in Hkeep.
    specialize (Hkeep j (proj2 (in_seq n 0 j) ltac:(lia))).
    rewrite Hocc in Hkeep; exact Hkeep. }
  destruct S as [x|D C Ss].
  - exfalso; cbn [subst] in Hocc; unfold up in Hocc.
    destruct (Nat.ltb_spec x n).
    + cbn [subst] in Hpin; unfold up in Hpin.
      destruct (Nat.ltb_spec x n); [discriminate | lia].
    + rewrite occurs_ren_miss in Hocc; [discriminate|]; intros i; unfold shift; lia.
  - rewrite subst_TEx in Hpin, H1, H2, HT1, HT2; cbn [pinned body grp_len grp] in *.
    change (grp_len (TEx ?Dx C ?Tx)) with (length Dx) in HT1, HT2.
    rewrite length_map in HT1, HT2.
    apply existsb_exists in Hpin as [[v T] [Hin Hvt]]; cbn [fst snd] in Hvt.
    apply andb_true_iff in Hvt as [Hv HT].
    apply In_combine_nth in Hin as [k [Hk HTk]].
    destruct v; try discriminate.
    apply nth_error_map_inv in HTk as [Sk [HSk ->]].
    assert (Hf : forall σ, fixes (up (length D) (up n σ)) (length (map (emap (subst
              (up (length D) (up n σ)))) D) + j)).
    { intros σ; rewrite length_map; apply fixes_up, fixes_up_lt, Hj. }
    rewrite (is_var_fixes _ _ _ (Hf σ1)) in HT.
    destruct Sk as [y|]; [|discriminate]; cbn [is_var] in HT.
    apply Nat.eqb_eq in HT; subst y; rewrite length_map in HSk.
    assert (Himg : forall σ, up (length D) (up n σ) (length D + j) = TVar (length D + j)).
    { intros σ; pose proof (proj1 (Hf σ)) as E; rewrite length_map in E; exact E. }
    inversion H1 as [? C0 A ? ? Hsd1|]; subst.
    inversion H2 as [? ? ? ? ? Hsd2|]; subst.
    match goal with
    | Ha : sd G (C0, A) (C, map (subst (up 0 (cons_n Ts1 θ1))) _),
      Hb : sd G (C0, A) (C, map (subst (up 0 (cons_n Ts2 θ2))) _) |- _ =>
        rename Ha into Hsd1'; rename Hb into Hsd2'
    end.
    destruct (sd_common _ _ _ Hsd1'
      (C, map (subst (up 0 (cons_n Ts2 θ2))) (map (subst (up (length D) (up n σ2))) Ss))
      eq_refl Hsd2') as [Ws [HWl HWs]]; cbn [fst snd] in HWl, HWs.
    destruct (nth_error Ws k) as [W|] eqn:HW.
    + assert (Hnth : forall Ts θ σ, length Ts = length D ->
                nth_error (map (subst (up 0 (cons_n Ts θ)))
                               (map (subst (up (length D) (up n σ))) Ss)) k
                = Some (θ j)).
      { intros Ts θ σ HTs; rewrite !nth_error_map, HSk; cbn [option_map].
        cbn [subst]; unfold rng, entry, bnd in *; rewrite Himg; cbn [subst].
        rewrite up_0; unfold cons_n.
        destruct (Nat.ltb_spec (length D + j) (length Ts)); [lia|].
        do 2 f_equal; unfold rng, entry, bnd in *; lia. }
      destruct (HWs k Inv W _ _ Hk HW (Hnth Ts1 θ1 σ1 HT1) (Hnth Ts2 θ2 σ2 HT2))
        as [Hv1 Hv2].
      inversion Hv1; inversion Hv2; subst; split; eapply ST_Tran; eauto.
    + exfalso; apply nth_error_None in HW.
      assert (k < length (VT C)) by (apply nth_error_Some; congruence); lia.
Qed.

Lemma occurs_body j U : occurs (grp_len U + j) (body U) = true -> occurs j U = true.
Proof.
  destruct U as [x|D C Ts]; [auto|]; cbn [body occurs existsb orb]; intros H.
  change (grp_len (TEx D C Ts)) with (length D) in H; cbn [length] in H.
  apply orb_true_iff; right.
  unfold rng, entry, bnd in *; replace (j + length D) with (length D + j + 0) by lia.
  exact H.
Qed.

(** Matching is a function up to equivalence (what Lemmas 26–29 give the
    proof of subject reduction).  [Rs1], [Us1] are the arguments and declared
    types that typed the call; [Rs2], [Us2] are those R-Invk uses: each
    argument a ≺: subtype, and each declared type the same type seen
    through another instantiation of the class's parameters ([sig_sub]).
    Then the two matches infer equivalent type arguments. *)
Lemma matches_equiv (Hct : CT_ok) n Ps Tms1 Tms2 lift1 lift2 θ1 θ2 Rs1 Rs2 Us1 Us2 :
  length Tms1 = n ->
  (forall j, j < n -> θ1 j = nth j Tms1 (TVar 0)) ->
  (forall j, j < n -> θ2 j = nth j Tms2 (TVar 0)) ->
  (forall i R1 U1, nth_error Rs1 i = Some R1 -> nth_error Us1 i = Some U1 ->
     exists R2 U2 S σ1 σ2, nth_error Rs2 i = Some R2 /\ nth_error Us2 i = Some U2 /\
       sdr [] R2 R1 /\ U1 = subst (up n σ1) S /\ U2 = subst (up n σ2) S) ->
  matches Ps Tms1 lift1 θ1 (sift n (combine Rs1 Us1)) ->
  matches Ps Tms2 lift2 θ2 (sift n (combine Rs2 Us2)) ->
  forall j T1 T2, nth_error Ps j = Some PInfer ->
    nth_error Tms1 j = Some T1 -> nth_error Tms2 j = Some T2 ->
    st [] (Some T1) (Some T2) /\ st [] (Some T2) (Some T1).
Proof.
  intros Hl1 Hθ1 Hθ2 Hrel [Hinf1 [_ H31]] [_ [_ H32]] j T1 T2 Hj HT1 HT2.
  assert (Hjn : j < n) by (subst n; apply nth_error_Some; congruence).
  destruct (Hinf1 j Hj) as [R [U [Hin Hocc]]].
  apply In_sift in Hin as [i [HR [HU Hkeep]]].
  destruct (Hrel i R U HR HU) as [R2 [U2 [S [σ1 [σ2 [HR2 [HU2 [Hsdr [-> ->]]]]]]]]].
  assert (Hkeep2 : keep n (subst (up n σ2) S) = true) by (rewrite keep_subst in *; auto).
  destruct (H31 R (subst (up n σ1) S)) as [Ts1 [HlT1 Hs1]];
    [apply In_sift; exists i; auto|].
  destruct (H32 R2 (subst (up n σ2) S)) as [Ts2 [HlT2 Hs2]];
    [apply In_sift; exists i; auto|].
  pose proof (sdr_trans Hct _ _ _ _ Hsdr Hs1) as Hs1'.
  destruct (pin_equiv [] n S σ1 σ2 j R2 Ts1 Ts2 θ1 θ2 Hjn (occurs_body _ _ Hocc) Hkeep
              HlT1 HlT2 Hs1' Hs2) as [A B].
  rewrite Hθ1, Hθ2, (nth_error_nth _ _ _ HT1), (nth_error_nth _ _ _ HT2) in A, B by auto.
  split; assumption.
Qed.
