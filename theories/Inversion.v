(** * Inversion (TameFJ Lemmas 31–33 and 35; Appendix B, Lemmas 23–24)

    The typing inversion lemmas peel off the uses of T-Subs at the end of a
    derivation and return the premises of the syntax-directed rule beneath
    them.  [st_value] inverts subtyping of a value's type: from
    ∃∅.C<T̄> <: ∃Δ.N it finds witnesses W̄ for Δ, within Δ's bounds, with
    C<T̄> ≺: [W̄/Δ]N. *)

From Stdlib Require Import List Arith Lia.
Import ListNotations.
From VarJ Require Import Syntax ClassTable Variance Subtyping SubtypingFacts Lookup
  Wellform WellformFacts UBound WellformSubst Typing TypingFacts ClassTableFacts
  TypingSubst MatchFacts.

(** ** Typing inversion *)

(** [subsumes G Ds0 T0 Ds T]: a derivation that ends with type [T0] and
    output [Ds0] gives, after the uses of T-Subs that follow it, type [T]
    and output [Ds].  Either there are none, or the output is empty and
    T-Subs's premises hold. *)
Definition subsumes (G : ctx) (Ds0 : list rng) (T0 : typ) (Ds : list rng) (T : typ) : Prop :=
  (Ds = Ds0 /\ T = T0) \/
  (Ds = [] /\ st (Ds0 ++ G) (Some T0) (Some (ren (shift (size Ds0)) T)) /\
   ok_ctx G Ds0 /\ ok_t G T).

Lemma subsumes_refl G Ds T : subsumes G Ds T Ds T.
Proof. left; auto. Qed.

(** With an empty output, [subsumes] is subtyping. *)
Lemma subsumes_nil G T0 Ds T : subsumes G [] T0 Ds T -> Ds = [] /\ st G (Some T0) (Some T).
Proof.
  intros [[-> ->]|[-> [Hs _]]]; split; auto.
  - apply ST_SE, SE_Refl.
  - cbn [app size] in Hs; rewrite ren_shift0 in Hs; exact Hs.
Qed.

Section Inv.

Hypothesis Hsc : super_closed.

Lemma subsumes_subs G Ds0 T0 Ds1 T1 T :
  subsumes G Ds0 T0 Ds1 T1 ->
  st (Ds1 ++ G) (Some T1) (Some (ren (shift (size Ds1)) T)) -> ok_ctx G Ds1 -> ok_t G T ->
  subsumes G Ds0 T0 [] T.
Proof.
  intros [[-> ->]|[-> [Hs [Hc _]]]] Hs' Hc' Hok'; right; split; auto; split; auto.
  eapply ST_Tran; [exact Hs|].
  cbn [app size] in Hs'; rewrite ren_shift0 in Hs'.
  exact (proj2 (proj2 (proj2 (sub_ren Hsc))) _ _ _ Hs' _ _ (rmorph_app Ds0 G)).
Qed.

Lemma inv_var G Γ n T Ds :
  typing G Γ (EVar n) T Ds ->
  exists T0, nth_error Γ n = Some T0 /\ subsumes G [] T0 Ds T.
Proof.
  intros H; remember (EVar n) as e; induction H; try discriminate.
  - injection Heqe as ->; eauto using subsumes_refl.
  - destruct (IHtyping Heqe) as [T0 [Hn Hs]]; exists T0; split; auto.
    eapply subsumes_subs; eauto.
Qed.

(** TameFJ Lemma 31. *)
Lemma inv_new G Γ C Ts es T Ds :
  typing G Γ (ENew C Ts es) T Ds ->
  exists fs Us,
    ok_t G (TEx [] C Ts) /\ fields C fs /\
    length Us = length fs /\ length es = length fs /\
    (forall i f U, nth_error fs i = Some f -> nth_error Us i = Some U -> ftype f (C, Ts) U) /\
    (forall i e U, nth_error es i = Some e -> nth_error Us i = Some U -> typing G Γ e U []) /\
    Ds = [] /\ st G (Some (TEx [] C Ts)) (Some T).
Proof.
  intros H; remember (ENew C Ts es) as e.
  assert (exists fs Us,
    ok_t G (TEx [] C Ts) /\ fields C fs /\
    length Us = length fs /\ length es = length fs /\
    (forall i f U, nth_error fs i = Some f -> nth_error Us i = Some U -> ftype f (C, Ts) U) /\
    (forall i e U, nth_error es i = Some e -> nth_error Us i = Some U -> typing G Γ e U []) /\
    subsumes G [] (TEx [] C Ts) Ds T) as [fs [Us [H1 [H2 [H3 [H4 [H5 [H6 H7]]]]]]]].
  { induction H; try discriminate.
    - injection Heqe as -> -> ->; exists fs, Us; repeat split; auto; apply subsumes_refl.
    - destruct (IHtyping Heqe) as [fs [Us [J1 [J2 [J3 [J4 [J5 [J6 J7]]]]]]]].
      exists fs, Us; do 6 (split; auto); eapply subsumes_subs; eauto. }
  apply subsumes_nil in H7 as [-> H7]; exists fs, Us; auto 10.
Qed.

(** TameFJ Lemma 32, inversion for field access: a first metatheory proof
    to step through, with comments that give the goal at the main points.

    A derivation that types [e.f] (Rocq: [EField e f]) must end with
    T-Field, the only rule for field access, followed by zero or more uses
    of T-Subs, which applies to any expression.  The lemma digs out
    T-Field's premises: [e] has a class type ∃D.C<Ts> with an empty output
    context, and field [f] of C<Ts> has type [T0].  [subsumes G [D] T0 Ds T]
    (defined above) records what the uses of T-Subs did: there were none
    ([Ds = [D]] and [T = T0]), or they took [T0] to a supertype [T] and
    emptied the output context.

    TameFJ states it as: if Δ; Γ ⊢ e.f : T | Δ' and Δ ⊢ Δ' ok, then there
    is a Δn with Δ ⊢ Δ', Δn ok, Δ; Γ ⊢ e : ∃Δ', Δn.N | ∅ and
    Δ, Δ', Δn ⊢ fType(f; N) <: T.  The Rocq version returns T-Field's
    premises exactly and leaves the uses of T-Subs to [subsumes], which
    is what the other proofs need.

    The proof is by induction on the typing derivation.  Only two cases
    survive: T-Field, where [e.f] is typed directly, and T-Subs, where the
    induction hypothesis gives the result for the derivation above it. *)
Lemma inv_field G Γ e f T Ds :
  typing G Γ (EField e f) T Ds ->
  exists D C Ts T0,
    typing G Γ e (TEx D C Ts) [] /\ ftype f (C, Ts) T0 /\ subsumes G [D] T0 Ds T.
Proof.
  intros H.
  (* H : typing G Γ (EField e f) T Ds.  Goal: exists D C Ts T0, ... *)
  remember (EField e f) as e0.
  (* Heqe0 : e0 = EField e f, and H : typing G Γ e0 T Ds.  [induction H]
     replaces the expression in H by whatever each rule's conclusion has,
     so without [remember] it would forget that the expression is a field
     access: the T-Var case would ask to prove the result for a variable,
     which is impossible.  With Heqe0 kept, each case has an equation
     saying that its expression is EField e f. *)
  induction H.
  (* One goal per typing rule: T-Var, T-New, T-Field, T-Subs and T-Invk.
     Each has an equation Heqe0 between the rule's expression and
     EField e f, such as Heqe0 : EVar n = EField e f for T-Var. *)
  all: try discriminate.
  (* [discriminate] closes a goal whose hypotheses equate two different
     constructors, here T-Var's, T-New's and T-Invk's Heqe0.  [try] keeps
     it from failing on the other two goals, which are left:
     T-Field, and T-Subs. *)
  - (* Case T-Field.  The derivation is
         H : typing G Γ e0 (TEx D C Ts) []
         H0 : ftype f0 (C, Ts) T
       ending with T-Field, with Heqe0 : EField e0 f0 = EField e f.
       Goal: exists D0 C0 Ts0 T0, typing G Γ e (TEx D0 C0 Ts0) [] /               ftype f (C0, Ts0) T0 /\ subsumes G [D0] T0 [D] T *)
    injection Heqe0 as -> ->.
    (* EField is injective: from Heqe0, e0 = e and f0 = f, and [as -> ->]
       rewrites them everywhere.  Now H : typing G Γ e (TEx D C Ts) [] and
       H0 : ftype f (C, Ts) T. *)
    exists D, C, Ts, T.
    (* T-Field's own premises are the witnesses, with T0 := T.
       Goal: typing G Γ e (TEx D C Ts) [] /\ ftype f (C, Ts) T /             subsumes G [D] T [D] T *)
    split; [exact H|].
    split; [exact H0|].
    (* [split] splits the conjunction A /\ B into goals A and B;
       [tac1|tac2] runs tac1 on the first and tac2 on the second (nothing
       here).  Goal: subsumes G [D] T [D] T *)
    apply subsumes_refl.
    (* No T-Subs after T-Field: the output is still [D] and the type T. *)
  - (* Case T-Subs.  The derivation ends with T-Subs:
         H : typing G Γ e0 U Ds
         H0 : st (Ds ++ G) (Some U) (Some (ren (shift (size Ds)) T))
         H1 : ok_ctx G Ds
         H2 : ok_t G T
       where Heqe0 : e0 = EField e f, and the induction hypothesis
         IHtyping : e0 = EField e f -> exists D C Ts T0, ... /                      subsumes G [D] T0 Ds U
       covers the derivation H above it.
       Goal: exists D0 C0 Ts0 T1, ... /\ subsumes G [D0] T1 [] T *)
    destruct (IHtyping Heqe0) as [D [C [Ts [T0 [J1 [J2 J3]]]]]].
    (* Apply IHtyping to Heqe0 and take its result apart:
         J1 : typing G Γ e (TEx D C Ts) []
         J2 : ftype f (C, Ts) T0
         J3 : subsumes G [D] T0 Ds U *)
    exists D, C, Ts, T0.
    split; [exact J1|].
    split; [exact J2|].
    (* Goal: subsumes G [D] T0 [] T.  J3 took T0 to U, and this use of
       T-Subs takes U to T. *)
    eapply subsumes_subs; eauto.
    (* [subsumes_subs] adds one use of T-Subs to [subsumes].  [eapply]
       leaves its premises as goals, with placeholders for what the goal
       doesn't fix (Ds1 and T1), and [eauto] solves them with J3, H0, H1
       and H2, filling in the placeholders.  No goals are left. *)
Qed.

(** TameFJ Lemma 33: T-Invk's premises, with [U] instantiated. *)
Definition invk_prem G Γ e m Ps es D C Ts Dm Us U Tas Tms : Prop :=
  typing G Γ e (TEx D C Ts) [] /\
  mtype m (C, Ts) (Dm, Us, U) /\
  (forall i P, nth_error Ps i = Some P -> ok_p G P) /\
  length Ps = length Dm /\ length Tms = length Dm /\
  length Tas = length es /\ length Us = length es /\
  (forall i ei Ti, nth_error es i = Some ei -> nth_error Tas i = Some Ti ->
     typing G Γ ei Ti []) /\
  matches Ps Tms (ren (shift (osize D Tas))) (minst D Tas Tms)
          (sift (length Dm) (combine (arg_bodies D Tas) Us)) /\
  (forall i R Ui, nth_error (arg_bodies D Tas) i = Some R -> nth_error Us i = Some Ui ->
     st (out D Tas ++ G) (Some R) (Some (subst (minst D Tas Tms) Ui))) /\
  (forall i l u T, nth_error Dm i = Some (l, u) -> nth_error Tms i = Some T ->
     st (out D Tas ++ G) (bsubst (minst D Tas Tms) l) (Some T) /\
     st (out D Tas ++ G) (Some T) (bsubst (minst D Tas Tms) u)).

Lemma inv_invk G Γ e m Ps es T Ds :
  typing G Γ (EInvk e m Ps es) T Ds ->
  exists D C Ts Dm Us U Tas Tms,
    invk_prem G Γ e m Ps es D C Ts Dm Us U Tas Tms /\
    subsumes G (out D Tas) (subst (minst D Tas Tms) U) Ds T.
Proof.
  intros H; remember (EInvk e m Ps es) as e0; induction H; try discriminate.
  - destruct (IHtyping Heqe0) as [D [C [Ts [Dm [Us [U' [Tas [Tms [Hp Hs]]]]]]]]].
    exists D, C, Ts, Dm, Us, U', Tas, Tms; split; auto; eapply subsumes_subs; eauto.
  - injection Heqe0 as -> -> -> ->.
    exists D, C, Ts, Dm, Us, U, Tas, Tms; split; [|apply subsumes_refl].
    unfold invk_prem; auto 20.
Qed.

End Inv.

(** ** Inverting subtyping of a value's type *)

(** ≺: or equal.  [sd] isn't reflexive on class types of the wrong arity,
    and SE-Refl doesn't check arities. *)
Definition sdq (G : ctx) (N N' : ntyp) : Prop := N = N' \/ sd G N N'.

(** [wits G D1 D2 Ws]: [Ws], in the scope of [D1 :: G], instantiate the
    variables of [D2] within their bounds.  The bounds of [D2] live in the
    scope of [D2 :: G]; [pack Ws (length D1)] moves them to [D1 :: G]. *)
Definition wits (G : ctx) (D1 D2 : rng) (Ws : list typ) : Prop :=
  length Ws = length D2 /\
  forall i l u W, nth_error D2 i = Some (l, u) -> nth_error Ws i = Some W ->
    st (D1 :: G) (bsubst (pack Ws (length D1)) l) (Some W) /\
    st (D1 :: G) (Some W) (bsubst (pack Ws (length D1)) u).

(** The variables of a group, as witnesses for itself. *)
Definition idws (D : rng) : list typ := map TVar (seq 0 (length D)).

Lemma pack_idws D i : pack (idws D) (length D) i = TVar i.
Proof.
  unfold pack, idws; rewrite length_map, length_seq.
  destruct (Nat.ltb_spec i (length D)).
  - apply nth_error_nth; rewrite nth_error_map, nth_error_seq.
    destruct (Nat.ltb_spec i (length D)); [reflexivity|lia].
  - f_equal; lia.
Qed.

Lemma subst_pack_idws D t : subst (pack (idws D) (length D)) t = t.
Proof. rewrite (subst_ext _ _ TVar) by apply pack_idws; apply subst_var. Qed.

Lemma bsubst_pack_idws D b : bsubst (pack (idws D) (length D)) b = b.
Proof. destruct b; simpl; [rewrite subst_pack_idws|]; reflexivity. Qed.

Lemma map_subst_pack_idws D Ts : map (subst (pack (idws D) (length D))) Ts = Ts.
Proof. rewrite <- (map_id Ts) at 2; apply map_ext, subst_pack_idws. Qed.

Lemma wits_idws G D : wits G D D (idws D).
Proof.
  split; [unfold idws; rewrite length_map, length_seq; reflexivity|].
  intros i l u W Hi HW; rewrite !bsubst_pack_idws.
  assert (Hlt : i < length D) by (apply nth_error_Some; congruence).
  unfold idws in HW; rewrite nth_error_map, nth_error_seq in HW.
  destruct (Nat.ltb_spec i (length D)); [|lia]; injection HW as <-.
  split; [eapply ST_LBound|eapply ST_UBound]; rewrite lookup_here by auto; exact Hi.
Qed.

(** Packing twice is packing once. *)
Lemma pack_pack Ws1 k1 Ws2 t :
  subst (pack Ws1 k1) (subst (pack Ws2 (length Ws1)) t) =
  subst (pack (map (subst (pack Ws1 k1)) Ws2) k1) t.
Proof.
  rewrite subst_subst; apply subst_ext; intros i.
  unfold pack at 2 3; rewrite length_map.
  destruct (Nat.ltb_spec i (length Ws2)).
  - rewrite (nth_indep (map _ Ws2) _ (subst (pack Ws1 k1) (TVar 0))) by (rewrite length_map; lia).
    rewrite map_nth; reflexivity.
  - cbn [subst]; unfold pack; destruct (Nat.ltb_spec (i - length Ws2 + length Ws1) (length Ws1));
      [lia|]; f_equal; lia.
Qed.

Lemma pack_pack' Ws1 k1 Ws2 n t : n = length Ws1 ->
  subst (pack Ws1 k1) (subst (pack Ws2 n) t) =
  subst (pack (map (subst (pack Ws1 k1)) Ws2) k1) t.
Proof. intros ->; apply pack_pack. Qed.

Lemma map_pack_pack Ws1 k1 Ws2 n Ts : n = length Ws1 ->
  map (fun t => subst (pack Ws1 k1) (subst (pack Ws2 n) t)) Ts =
  map (subst (pack (map (subst (pack Ws1 k1)) Ws2) k1)) Ts.
Proof. intros ->; apply map_ext, pack_pack. Qed.

Lemma bpack_pack Ws1 k1 Ws2 b :
  bsubst (pack Ws1 k1) (bsubst (pack Ws2 (length Ws1)) b) =
  bsubst (pack (map (subst (pack Ws1 k1)) Ws2) k1) b.
Proof. destruct b; simpl; [rewrite pack_pack|]; reflexivity. Qed.

Section Wits.

Hypothesis Hsc : super_closed.

(** Witnesses within their bounds make [pack] a substitution between the
    two contexts. *)
Lemma smorph_pack G D1 D2 Ws :
  wits G D1 D2 Ws -> smorph (D2 :: G) (D1 :: G) (pack Ws (length D1)).
Proof.
  intros [Hlen Hb] x l u Hx; destruct (Nat.lt_ge_cases x (length D2)) as [Hlt|Hge].
  - rewrite lookup_here in Hx by auto.
    destruct (nth_error Ws x) as [W|] eqn:HW; [|apply nth_error_None in HW; lia].
    replace (pack Ws (length D1) x) with W; [exact (Hb _ _ _ _ Hx HW)|].
    unfold pack; destruct (Nat.ltb_spec x (length Ws)); [|lia].
    symmetry; apply nth_error_nth; exact HW.
  - rewrite lookup_ge in Hx by auto.
    destruct (lookup G (x - length D2)) as [[l0 u0]|] eqn:E; [|discriminate].
    injection Hx as <- <-.
    assert (Hp : forall j, pack Ws (length D1) (shift (length D2) j) = TVar (length D1 + j)).
    { intros j; unfold pack, shift; destruct (Nat.ltb_spec (length D2 + j) (length Ws)); [lia|].
      f_equal; lia. }
    assert (Hx' : pack Ws (length D1) x = TVar (length D1 + (x - length D2))).
    { unfold pack; destruct (Nat.ltb_spec x (length Ws)); [lia|]; f_equal; lia. }
    assert (Hb' : forall b, bsubst (pack Ws (length D1)) (bmap (ren (shift (length D2))) b) =
                            bmap (ren (shift (length D1))) b).
    { intros b; rewrite bsubst_bmap_ren, <- bsubst_ren; apply bsubst_ext; intros; apply Hp. }
    rewrite Hx'; cbn [fst snd emap]; rewrite !Hb'.
    assert (HL : lookup (D1 :: G) (length D1 + (x - length D2)) =
                 Some (bmap (ren (shift (length D1))) l0, bmap (ren (shift (length D1))) u0))
      by (rewrite lookup_there, E; reflexivity).
    split; [eapply ST_LBound|eapply ST_UBound]; exact HL.
Qed.

Lemma wits_compose G D1 D2 D3 Ws1 Ws2 :
  wits G D1 D2 Ws1 -> wits G D2 D3 Ws2 ->
  wits G D1 D3 (map (subst (pack Ws1 (length D1))) Ws2).
Proof.
  intros H1 [Hl2 Hb2]; pose proof (smorph_pack _ _ _ _ H1) as Hm.
  destruct H1 as [Hl1 _]; split; [rewrite length_map; auto|].
  intros i l u W Hi HW; apply nth_error_map_inv in HW as [W2 [HW2 ->]].
  destruct (Hb2 _ _ _ _ Hi HW2) as [A B].
  pose proof (proj2 (proj2 (proj2 (sub_subst Hsc))) _ _ _ A _ _ Hm) as A'.
  pose proof (proj2 (proj2 (proj2 (sub_subst Hsc))) _ _ _ B _ _ Hm) as B'.
  rewrite <- Hl1, bpack_pack in A', B'; split; assumption.
Qed.

(** Appendix B, Lemma 23 (⊏: gives ≺:), for an opened left-hand side:
    ∃Δ₁.N₁ ⊏: ∃Δ₂.N₂ gives witnesses W̄ for Δ₂ in Δ₁ with N₁ ≺: [W̄/Δ₂]N₂. *)
Lemma se_ex_shape G B B' : se G B B' ->
  forall D C Ts, B = Some (TEx D C Ts) -> exists D' C' Ts', B' = Some (TEx D' C' Ts').
Proof.
  induction 1 as [G D C Ts C' Us _ | G B | G B1 B2 B3 _ IH1 _ IH2 | G B
                 | G D D' C Us Ts _ _ _]; intros D0 C0 Ts0 HB; try discriminate; eauto.
  destruct (IH1 _ _ _ HB) as [D2 [C2 [Ts2 ->]]]; eauto.
Qed.

Lemma se_sd (Hct : CT_ok) G B1 B2 : se G B1 B2 ->
  forall D1 C1 Ts1 D2 C2 Ts2, B1 = Some (TEx D1 C1 Ts1) -> B2 = Some (TEx D2 C2 Ts2) ->
  exists Ws, wits G D1 D2 Ws /\
    sdq (D1 :: G) (C1, Ts1) (C2, map (subst (pack Ws (length D1))) Ts2).
Proof.
  induction 1 as [G D C Ts C' Us Hsd | G B | G B1 B2 B3 H12 IH1 _ IH2 | G B
                 | G D D' C Us Ts Hlen Hl Hu];
    intros D1 C1 Ts1 D2 C2 Ts2 HB1 HB2; try discriminate.
  - injection HB1 as -> -> ->; injection HB2 as <- -> ->.
    exists (idws D1); split; [apply wits_idws|right].
    rewrite map_subst_pack_idws; exact Hsd.
  - subst B; injection HB2 as -> -> ->.
    exists (idws D2); split; [apply wits_idws|left].
    rewrite map_subst_pack_idws; reflexivity.
  - destruct (se_ex_shape _ _ _ H12 _ _ _ HB1) as [Dm [Cm [Tsm ->]]].
    destruct (IH1 _ _ _ _ _ _ HB1 eq_refl) as [Ws1 [HW1 Hq1]].
    destruct (IH2 _ _ _ _ _ _ eq_refl HB2) as [Ws2 [HW2 Hq2]].
    exists (map (subst (pack Ws1 (length D1))) Ws2); split; [eapply wits_compose; eauto|].
    pose proof (smorph_pack _ _ _ _ HW1) as Hm.
    assert (Hl1 : length Ws1 = length Dm) by apply HW1.
    destruct Hq2 as [Eq2|Hsd2].
    + injection Eq2 as -> ->; rewrite map_map in Hq1.
      rewrite map_pack_pack in Hq1 by (unfold rng, entry, bnd in *; lia).
      exact Hq1.
    + pose proof (proj1 (sub_subst Hsc) _ _ _ Hsd2 _ _ Hm) as Hsd2'.
      unfold nsubst in Hsd2'; cbn [fst snd] in Hsd2'; rewrite map_map in Hsd2'.
      rewrite map_pack_pack in Hsd2' by (unfold rng, entry, bnd in *; lia).
      right; destruct Hq1 as [Eq1|Hsd1]; [rewrite Eq1; exact Hsd2'|].
      exact (sd_trans Hct _ _ _ _ Hsd1 Hsd2').
  - injection HB1 as -> -> <-; injection HB2 as -> -> ->.
    exists Ts; split; [split; [auto|intros; split; eauto]|left; reflexivity].
Qed.

(** Appendix B, Lemma 24 with Lemma 23, for a value's type ∃∅.C<T̄>. *)
Lemma st_value (Hct : CT_ok) G C Ts D C' Us :
  ubok G -> st G (Some (TEx [] C Ts)) (Some (TEx D C' Us)) ->
  exists Ws, length Ws = length D /\
    (forall i l u W, nth_error D i = Some (l, u) -> nth_error Ws i = Some W ->
       st G (bsubst (pack Ws 0) l) (Some W) /\ st G (Some W) (bsubst (pack Ws 0) u)) /\
    sdq G (C, Ts) (C', map (subst (pack Ws 0)) Us).
Proof.
  intros HG Hst.
  destruct (ubound_st _ _ _ Hst HG _ (UB_Ex G D C' Us)) as [L [HL Hse]].
  rewrite (ubound_fun _ _ _ HL _ (UB_Ex G [] C Ts)) in Hse.
  destruct (se_sd Hct _ _ _ Hse _ _ _ _ _ _ eq_refl eq_refl) as [Ws [[Hlen Hb] Hq]].
  assert (R : refines ([] :: G) G) by (intros x; left; apply lookup_nil_group).
  exists Ws; split; [auto|split].
  - intros i l u W Hi HW; destruct (Hb _ _ _ _ Hi HW) as [A B].
    split; eapply (proj2 (proj2 (proj2 sub_refine))); eauto.
  - destruct Hq as [Eq|Hsd]; [left; exact Eq|right].
    exact (proj1 sub_refine _ _ _ Hsd _ R).
Qed.

End Wits.

Lemma ubok_nil : ubok [].
Proof. intros x l u L' Hx; discriminate. Qed.

(** In the empty context, nothing but ⊥ and ∃∅.X is a subtype of ∃∅.X. *)
Lemma se_none G B B' : se G B B' -> B' = None -> B = None.
Proof. induction 1; intros E; try discriminate; auto. Qed.

Lemma se_var G B B' y : se G B B' -> B' = Some (TVar y) -> B = None \/ B = Some (TVar y).
Proof.
  induction 1 as [| G B | G B1 B2 B3 H12 IH1 _ IH2 | |]; intros E; try discriminate.
  - right; exact E.
  - destruct (IH2 E) as [E2|E2]; [left; exact (se_none _ _ _ H12 E2)|exact (IH1 E2)].
  - left; reflexivity.
Qed.

Lemma st_nil_none B B' : st [] B B' -> B' = None -> B = None.
Proof.
  remember (@nil rng) as G; induction 1; intros E; subst.
  - eapply se_none; eauto.
  - auto.
  - simpl in H; discriminate.
  - simpl in H; discriminate.
Qed.

Lemma st_nil_var B B' y : st [] B B' -> B' = Some (TVar y) -> B = None \/ B = Some (TVar y).
Proof.
  remember (@nil rng) as G; induction 1 as [G B B' Hse | G B1 B2 B3 H12 IH1 _ IH2 | |];
    intros E; subst G.
  - eapply se_var; eauto.
  - destruct (IH2 eq_refl E) as [E2|E2]; [left; exact (st_nil_none _ _ H12 E2)|exact (IH1 eq_refl E2)].
  - simpl in H; discriminate.
  - simpl in H; discriminate.
Qed.

(** Inverting a value's typing in the empty context (TameFJ Lemma 35, as
    subject reduction and progress use it): its type is ∃Δ.N, and its
    runtime type is a ≺: subtype of N for witnesses of Δ. *)
Lemma value_typing (Hct : CT_ok) Γ C Ts vs T Ds :
  typing [] Γ (ENew C Ts vs) T Ds ->
  Ds = [] /\ exists D C' Us Ws, T = TEx D C' Us /\ length Ws = length D /\
    (forall i l u W, nth_error D i = Some (l, u) -> nth_error Ws i = Some W ->
       st [] (bsubst (pack Ws 0) l) (Some W) /\ st [] (Some W) (bsubst (pack Ws 0) u)) /\
    sd [] (C, Ts) (C', map (subst (pack Ws 0)) Us).
Proof.
  intros H; pose proof (CT_super_closed Hct) as Hsc.
  destruct (inv_new Hsc _ _ _ _ _ _ _ H) as [fs [Us0 [Hok [_ [_ [_ [_ [_ [-> Hst]]]]]]]]].
  split; [reflexivity|].
  destruct T as [y|D C' Us].
  - destruct (st_nil_var _ _ y Hst eq_refl); discriminate.
  - destruct (st_value Hsc Hct _ _ _ _ _ _ ubok_nil Hst) as [Ws [Hlen [Hb Hq]]].
    exists D, C', Us, Ws; split; [reflexivity|split; [auto|split; [auto|]]].
    destruct Hq as [Eq|Hsd]; [|exact Hsd].
    rewrite <- Eq; apply sd_refl.
    exact (ok_ex_arity (CT_Object Hct) _ _ _ _ Hok).
Qed.
