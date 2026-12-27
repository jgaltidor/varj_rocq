(** * Renaming and substitution preserve subtyping

    Weakening (TameFJ Lemma 9) and Appendix B's Lemma 25. *)

From Stdlib Require Import List Arith Lia.
Import ListNotations.
From VarJ Require Import Syntax ClassTable Subtyping.

Lemma lookup_here D G x : x < length D -> lookup (D :: G) x = nth_error D x.
Proof. intros H; simpl; destruct (Nat.ltb_spec x (length D)); [auto|lia]. Qed.

Lemma lookup_there D G x :
  lookup (D :: G) (length D + x) =
  option_map (emap (ren (shift (length D)))) (lookup G x).
Proof.
  simpl; destruct (Nat.ltb_spec (length D + x) (length D)); [lia|].
  f_equal; f_equal; lia.
Qed.

(** A superclass mentions only its class's type parameters.  The lemmas
    below assume it; it follows from a well-formed class table. *)
Definition super_closed : Prop :=
  forall C cd t, CT C = Some cd -> In t (snd (csuper cd)) ->
    closed_at (length (cparams cd)) t.

Section Facts.

Hypothesis Hsc : super_closed.

(** ** Substitutions between contexts

    [smorph G G' σ]: [σ] sends each variable of [G] to a type of [G'] that
    lies within the variable's bounds, mapped by [σ].  This one condition
    covers both weakening (a renaming into a larger context) and Appendix
    B's substitution of types for variables within their bounds. *)

Definition smorph (G G' : ctx) (σ : nat -> typ) : Prop :=
  forall x l u, lookup G x = Some (l, u) ->
    st G' (bsubst σ l) (Some (σ x)) /\ st G' (Some (σ x)) (bsubst σ u).

(** [rmorph G G' ξ]: the renaming [ξ] sends each variable of [G] to a
    variable of [G'] with the same bounds, renamed. *)
Definition rmorph (G G' : ctx) (ξ : nat -> nat) : Prop :=
  forall x e, lookup G x = Some e -> lookup G' (ξ x) = Some (emap (ren ξ) e).

Lemma emap_ext f g e : (forall t, f t = g t) -> emap f e = emap g e.
Proof. intros H; destruct e as [[l|] [u|]]; unfold emap; simpl; rewrite ?H; reflexivity. Qed.

Lemma bsubst_ren ξ b : bsubst (fun i => TVar (ξ i)) b = bmap (ren ξ) b.
Proof. destruct b; simpl; f_equal; symmetry; apply ren_as_subst. Qed.

Lemma rmorph_up D G G' ξ :
  rmorph G G' ξ ->
  rmorph (D :: G) (map (emap (ren (upren (length D) ξ))) D :: G')
         (upren (length D) ξ).
Proof.
  intros H x e Hx.
  destruct (lt_dec x (length D)) as [Hlt|Hge]; [|apply Nat.nlt_ge in Hge].
  - rewrite lookup_here in Hx by auto.
    replace (upren (length D) ξ x) with x
      by (unfold upren; destruct (Nat.ltb_spec x (length D)); lia).
    rewrite lookup_here by (rewrite length_map; auto).
    rewrite nth_error_map, Hx; reflexivity.
  - destruct (Nat.le_exists_sub (length D) x Hge) as [y [-> _]].
    rewrite Nat.add_comm in Hx |- *.
    rewrite lookup_there in Hx.
    destruct (lookup G y) as [e0|] eqn:He0; [|discriminate].
    simpl in Hx; injection Hx as <-.
    replace (upren (length D) ξ (length D + y)) with (length D + ξ y)
      by (unfold upren; destruct (Nat.ltb_spec (length D + y) (length D)); [lia|];
          f_equal; f_equal; lia).
    pose proof (lookup_there (map (emap (ren (upren (length D) ξ))) D) G' (ξ y)) as L.
    rewrite length_map in L; etransitivity; [apply L|]; rewrite (H _ _ He0); simpl; f_equal.
    rewrite !emap_emap; apply emap_ext; intros t.
    rewrite !ren_ren; apply ren_ext; intros j.
    unfold upren, shift; destruct (Nat.ltb_spec (length D + j) (length D)); [lia|].
    f_equal; f_equal; lia.
Qed.

Lemma rmorph_shift D G : rmorph G (D :: G) (shift (length D)).
Proof. intros x e Hx; unfold shift; rewrite lookup_there, Hx; reflexivity. Qed.

(** ** Renaming preserves subtyping, which gives weakening *)

Lemma ren_inst_closed n Ts t ξ :
  length Ts = n -> closed_at n t ->
  ren ξ (subst (inst Ts) t) = subst (inst (map (ren ξ) Ts)) t.
Proof.
  intros Hlen Hc; rewrite ren_as_subst, subst_inst_closed with (n := n); auto.
  f_equal; f_equal; apply map_ext; intros; symmetry; apply ren_as_subst.
Qed.

Lemma ren_pack Ts k ξ t :
  ren (upren k ξ) (subst (pack Ts k) t) =
  subst (pack (map (ren (upren k ξ)) Ts) k) (ren (upren (length Ts) ξ) t).
Proof.
  rewrite !ren_as_subst.
  rewrite (subst_ext (subst (pack Ts k) t) _ (up k (fun i => TVar (ξ i))))
    by (intros; symmetry; apply up_ren_var).
  rewrite (subst_ext t (fun i => TVar (upren (length Ts) ξ i)) (up (length Ts) (fun i => TVar (ξ i))))
    by (intros; symmetry; apply up_ren_var).
  rewrite subst_pack; f_equal; f_equal; apply map_ext; intros u.
  rewrite ren_as_subst; apply subst_ext; intros; apply up_ren_var.
Qed.

Definition nren ξ (N : ntyp) : ntyp := (fst N, map (ren ξ) (snd N)).

(** Rule SE-Pack with its conclusion's computed parts as equations, so it
    can be applied to a goal whose terms are in another form. *)
Lemma SE_Pack' G D D' C Us Ts k Us' :
  k = length D' -> Us' = map (subst (pack Ts k)) Us ->
  length Ts = length D ->
  (forall i l u T, nth_error D i = Some (l, u) -> nth_error Ts i = Some T ->
     st (D' :: G) (bsubst (pack Ts k) l) (Some T)) ->
  (forall i l u T, nth_error D i = Some (l, u) -> nth_error Ts i = Some T ->
     st (D' :: G) (Some T) (bsubst (pack Ts k) u)) ->
  se G (Some (TEx D' C Us')) (Some (TEx D C Us)).
Proof. intros -> ->; apply SE_Pack. Qed.

Lemma nth_error_map_inv {A B} (f : A -> B) l i b :
  nth_error (map f l) i = Some b -> exists a, nth_error l i = Some a /\ b = f a.
Proof.
  rewrite nth_error_map; destruct (nth_error l i); simpl; intros H;
    [injection H as <-; eauto | discriminate].
Qed.

Lemma closed_super C cd t :
  CT C = Some cd -> In t (snd (csuper cd)) ->
  closed_at (length (cparams cd)) t.
Proof. intros; eapply Hsc; eauto. Qed.

(** Renaming preserves ≺:, v(T, U), ⊏: and <:, for a renaming [ξ] that
    respects bounds ([rmorph]).  By mutual induction on the four relations;
    [sd_ren], [vsub_ren], [se_ren] and [st_ren] below state each part.
    Weakening (TameFJ Lemma 9) is the case [ξ = shift n]: [st_weaken]. *)
Lemma sub_ren :
  (forall G N N', sd G N N' ->
     forall G' ξ, rmorph G G' ξ -> sd G' (nren ξ N) (nren ξ N')) /\
  (forall G v T U, vsub G v T U ->
     forall G' ξ, rmorph G G' ξ -> vsub G' v (ren ξ T) (ren ξ U)) /\
  (forall G B B', se G B B' ->
     forall G' ξ, rmorph G G' ξ -> se G' (bmap (ren ξ) B) (bmap (ren ξ) B')) /\
  (forall G B B', st G B B' ->
     forall G' ξ, rmorph G G' ξ -> st G' (bmap (ren ξ) B) (bmap (ren ξ) B')).
Proof.
  apply sub_mutind.
  - (* SD_Super *)
    intros G C Ts D Us cd HC Hne Hlen _ IH G' ξ Hr; simpl.
    apply SD_Super with cd; auto; [rewrite length_map; auto|].
    specialize (IH G' ξ Hr); unfold nren, nsubst in *; simpl in *.
    destruct (csuper cd) as [E Vs] eqn:Hs; simpl in *.
    rewrite map_map in IH; erewrite map_ext_in; [exact IH|].
    intros t Hin; symmetry; apply ren_inst_closed with (n := length (cparams cd)); auto.
    eapply closed_super; eauto; rewrite Hs; exact Hin.
  - (* SD_Var *)
    intros G C Ts Us HTs HUs _ IH G' ξ Hr; simpl.
    apply SD_Var; auto; try (rewrite length_map; auto).
    intros i v T U Hv HT HU.
    apply nth_error_map_inv in HT as [T0 [HT ->]].
    apply nth_error_map_inv in HU as [U0 [HU ->]].
    eapply IH; eauto.
  - intros G T U _ IH G' ξ Hr; constructor; apply (IH G' ξ Hr).
  - intros G T U _ IH G' ξ Hr; constructor; apply (IH G' ξ Hr).
  - intros G T U _ IH1 _ IH2 G' ξ Hr; constructor; [apply (IH1 G' ξ Hr)|apply (IH2 G' ξ Hr)].
  - intros; constructor.
  - (* SE_SD *)
    intros G D C Ts C' Us _ IH G' ξ Hr; unfold bmap, option_map; rewrite !ren_TEx.
    apply SE_SD; apply (IH _ _ (rmorph_up D G G' ξ Hr)).
  - intros; apply SE_Refl.
  - intros G B1 B2 B3 _ IH1 _ IH2 G' ξ Hr; eapply SE_Tran; eauto.
  - intros; apply SE_Bot.
  - (* SE_Pack *)
    intros G D D' C Us Ts Hlen _ IHl _ IHu G' ξ Hr; unfold bmap, option_map; rewrite !ren_TEx.
    pose proof (rmorph_up D' G G' ξ Hr) as Hr'.
    apply SE_Pack' with (Ts := map (ren (upren (length D') ξ)) Ts)
                        (k := length D').
    + rewrite length_map; reflexivity.
    + rewrite map_map, map_map; apply map_ext; intros t.
      rewrite ren_pack, Hlen; reflexivity.
    + rewrite !length_map; auto.
    + intros i l u T Hi HT.
      apply nth_error_map_inv in Hi as [[l0 u0] [Hi Heq]]; injection Heq as -> ->.
      apply nth_error_map_inv in HT as [T0 [HT ->]].
      specialize (IHl _ _ _ _ Hi HT _ _ Hr').
      replace (bsubst _ (bmap _ l0)) with
        (bmap (ren (upren (length D') ξ)) (bsubst (pack Ts (length D')) l0)); auto.
      destruct l0; simpl; f_equal; rewrite ren_pack, Hlen; reflexivity.
    + intros i l u T Hi HT.
      apply nth_error_map_inv in Hi as [[l0 u0] [Hi Heq]]; injection Heq as -> ->.
      apply nth_error_map_inv in HT as [T0 [HT ->]].
      specialize (IHu _ _ _ _ Hi HT _ _ Hr').
      replace (bsubst _ (bmap _ u0)) with
        (bmap (ren (upren (length D') ξ)) (bsubst (pack Ts (length D')) u0)); auto.
      destruct u0; simpl; f_equal; rewrite ren_pack, Hlen; reflexivity.
  - intros G B B' _ IH G' ξ Hr; apply ST_SE; auto.
  - intros G B1 B2 B3 _ IH1 _ IH2 G' ξ Hr; eapply ST_Tran; eauto.
  - intros G x l u Hx G' ξ Hr; simpl.
    eapply ST_LBound with (u := bmap (ren ξ) u); rewrite (Hr _ _ Hx); reflexivity.
  - intros G x l u Hx G' ξ Hr; simpl.
    eapply ST_UBound with (l := bmap (ren ξ) l); rewrite (Hr _ _ Hx); reflexivity.
Qed.

(** [sub_ren] for each relation separately. *)
Lemma sd_ren G N N' : sd G N N' ->
  forall G' ξ, rmorph G G' ξ -> sd G' (nren ξ N) (nren ξ N').
Proof. exact (proj1 sub_ren G N N'). Qed.

Lemma vsub_ren G v T U : vsub G v T U ->
  forall G' ξ, rmorph G G' ξ -> vsub G' v (ren ξ T) (ren ξ U).
Proof. exact (proj1 (proj2 sub_ren) G v T U). Qed.

Lemma se_ren G B B' : se G B B' ->
  forall G' ξ, rmorph G G' ξ -> se G' (bmap (ren ξ) B) (bmap (ren ξ) B').
Proof. exact (proj1 (proj2 (proj2 sub_ren)) G B B'). Qed.

Lemma st_ren G B B' : st G B B' ->
  forall G' ξ, rmorph G G' ξ -> st G' (bmap (ren ξ) B) (bmap (ren ξ) B').
Proof. exact (proj2 (proj2 (proj2 sub_ren)) G B B'). Qed.

(** Weakening (TameFJ Lemma 9) is the renaming lemma for [shift]. *)
Corollary st_weaken D G B B' :
  st G B B' ->
  st (D :: G) (bmap (ren (shift (length D))) B) (bmap (ren (shift (length D))) B').
Proof. intros H; eapply sub_ren; eauto using rmorph_shift. Qed.

(** ** Substitution preserves subtyping (Appendix B, Lemma 25) *)

Lemma smorph_up D G G' σ :
  smorph G G' σ ->
  smorph (D :: G) (map (esubst (up (length D) σ)) D :: G') (up (length D) σ).
Proof.
  intros H x l u Hx.
  destruct (lt_dec x (length D)) as [Hlt|Hge]; [|apply Nat.nlt_ge in Hge].
  - rewrite lookup_here in Hx by auto.
    assert (Hn : lookup (map (esubst (up (length D) σ)) D :: G') x =
                 Some (bsubst (up (length D) σ) l, bsubst (up (length D) σ) u)).
    { rewrite lookup_here by (rewrite length_map; auto).
      rewrite nth_error_map, Hx; reflexivity. }
    replace (up (length D) σ x) with (TVar x)
      by (unfold up; destruct (Nat.ltb_spec x (length D)); [auto|lia]).
    split; [eapply ST_LBound | eapply ST_UBound]; exact Hn.
  - replace x with (length D + (x - length D)) in Hx |- * by lia.
    set (y := x - length D) in *.
    rewrite lookup_there in Hx.
    destruct (lookup G y) as [[l0 u0]|] eqn:Hy; [|discriminate].
    simpl in Hx; injection Hx as <- <-.
    destruct (H _ _ _ Hy) as [Hl Hu].
    set (D'' := map (esubst (up (length D) σ)) D).
    assert (HD : length D'' = length D) by apply length_map.
    apply (st_weaken D'') in Hl, Hu; rewrite HD in Hl, Hu.
    replace (up (length D) σ (length D + y)) with (ren (shift (length D)) (σ y))
      by (unfold up; destruct (Nat.ltb_spec (length D + y) (length D)); [lia|];
          f_equal; f_equal; lia).
    assert (Hb : forall b, bsubst (up (length D) σ) (bmap (ren (shift (length D))) b) =
                           bmap (ren (shift (length D))) (bsubst σ b)).
    { intros [t|]; simpl; f_equal; auto.
      rewrite subst_ren, ren_subst; apply subst_ext; intros j.
      unfold up, shift; destruct (Nat.ltb_spec (length D + j) (length D)); [lia|].
      f_equal; f_equal; lia. }
    simpl; rewrite !Hb; split; assumption.
Qed.

(** Dissertation Lemma 25: substitution preserves ≺:, v(T, U), ⊏: and <:,
    for a substitution [σ] that keeps each variable within its bounds
    ([smorph]).  By mutual induction on the four relations; [sd_subst],
    [vsub_subst], [se_subst] and [st_subst] below state each part. *)
Lemma sub_subst :
  (forall G N N', sd G N N' ->
     forall G' σ, smorph G G' σ -> sd G' (nsubst σ N) (nsubst σ N')) /\
  (forall G v T U, vsub G v T U ->
     forall G' σ, smorph G G' σ -> vsub G' v (subst σ T) (subst σ U)) /\
  (forall G B B', se G B B' ->
     forall G' σ, smorph G G' σ -> se G' (bsubst σ B) (bsubst σ B')) /\
  (forall G B B', st G B B' ->
     forall G' σ, smorph G G' σ -> st G' (bsubst σ B) (bsubst σ B')).
Proof.
  apply sub_mutind.
  - (* SD_Super *)
    intros G C Ts D Us cd HC Hne Hlen _ IH G' σ Hm; simpl.
    apply SD_Super with cd; auto; [rewrite length_map; auto|].
    specialize (IH G' σ Hm); unfold nsubst in *; simpl in *.
    destruct (csuper cd) as [E Vs] eqn:Hs; simpl in *.
    rewrite map_map in IH; erewrite map_ext_in; [exact IH|].
    intros t Hin; symmetry; apply subst_inst_closed with (n := length (cparams cd)); auto.
    eapply closed_super; eauto; rewrite Hs; exact Hin.
  - (* SD_Var *)
    intros G C Ts Us HTs HUs _ IH G' σ Hm; simpl.
    apply SD_Var; auto; try (rewrite length_map; auto).
    intros i v T U Hv HT HU.
    apply nth_error_map_inv in HT as [T0 [HT ->]].
    apply nth_error_map_inv in HU as [U0 [HU ->]].
    eapply IH; eauto.
  - intros G T U _ IH G' σ Hm; constructor; apply (IH G' σ Hm).
  - intros G T U _ IH G' σ Hm; constructor; apply (IH G' σ Hm).
  - intros G T U _ IH1 _ IH2 G' σ Hm; constructor; [apply (IH1 G' σ Hm)|apply (IH2 G' σ Hm)].
  - intros; constructor.
  - (* SE_SD *)
    intros G D C Ts C' Us _ IH G' σ Hm; unfold bsubst, bmap, option_map; rewrite !subst_TEx.
    apply SE_SD; apply (IH _ _ (smorph_up D G G' σ Hm)).
  - intros; apply SE_Refl.
  - intros G B1 B2 B3 _ IH1 _ IH2 G' σ Hm; eapply SE_Tran; eauto.
  - intros; apply SE_Bot.
  - (* SE_Pack *)
    intros G D D' C Us Ts Hlen _ IHl _ IHu G' σ Hm; unfold bsubst, bmap, option_map; rewrite !subst_TEx.
    pose proof (smorph_up D' G G' σ Hm) as Hm'.
    apply SE_Pack' with (Ts := map (subst (up (length D') σ)) Ts) (k := length D').
    + rewrite length_map; reflexivity.
    + rewrite map_map, map_map; apply map_ext; intros t.
      rewrite subst_pack, Hlen; reflexivity.
    + rewrite !length_map; auto.
    + intros i l u T Hi HT.
      apply nth_error_map_inv in Hi as [[l0 u0] [Hi Heq]]; injection Heq as -> ->.
      apply nth_error_map_inv in HT as [T0 [HT ->]].
      specialize (IHl _ _ _ _ Hi HT _ _ Hm').
      replace (bsubst _ (bmap _ l0)) with
        (bsubst (up (length D') σ) (bsubst (pack Ts (length D')) l0)); auto.
      destruct l0; simpl; f_equal; rewrite subst_pack, Hlen; reflexivity.
    + intros i l u T Hi HT.
      apply nth_error_map_inv in Hi as [[l0 u0] [Hi Heq]]; injection Heq as -> ->.
      apply nth_error_map_inv in HT as [T0 [HT ->]].
      specialize (IHu _ _ _ _ Hi HT _ _ Hm').
      replace (bsubst _ (bmap _ u0)) with
        (bsubst (up (length D') σ) (bsubst (pack Ts (length D')) u0)); auto.
      destruct u0; simpl; f_equal; rewrite subst_pack, Hlen; reflexivity.
  - intros G B B' _ IH G' σ Hm; apply ST_SE; auto.
  - intros G B1 B2 B3 _ IH1 _ IH2 G' σ Hm; eapply ST_Tran; eauto.
  - intros G x l u Hx G' σ Hm; apply (Hm _ _ _ Hx).
  - intros G x l u Hx G' σ Hm; apply (Hm _ _ _ Hx).
Qed.

(** [sub_subst] for each relation separately. *)
Lemma sd_subst G N N' : sd G N N' ->
  forall G' σ, smorph G G' σ -> sd G' (nsubst σ N) (nsubst σ N').
Proof. exact (proj1 sub_subst G N N'). Qed.

Lemma vsub_subst G v T U : vsub G v T U ->
  forall G' σ, smorph G G' σ -> vsub G' v (subst σ T) (subst σ U).
Proof. exact (proj1 (proj2 sub_subst) G v T U). Qed.

Lemma se_subst G B B' : se G B B' ->
  forall G' σ, smorph G G' σ -> se G' (bsubst σ B) (bsubst σ B').
Proof. exact (proj1 (proj2 (proj2 sub_subst)) G B B'). Qed.

Lemma st_subst G B B' : st G B B' ->
  forall G' σ, smorph G G' σ -> st G' (bsubst σ B) (bsubst σ B').
Proof. exact (proj2 (proj2 (proj2 sub_subst)) G B B'). Qed.

(** ≺: on non-existential types is preserved by renaming.  It isn't by
    substitution: SD-X would turn into a statement about existential types
    (gap 4 in [docs/references.md]). *)
Lemma sdr_ren G R R' : sdr G R R' ->
  forall G' ξ, rmorph G G' ξ -> sdr G' (ren ξ R) (ren ξ R').
Proof.
  intros H G' ξ Hr; destruct H as [G C Ts D Us Hsd|G x].
  - rewrite !ren_TEx; simpl; constructor.
    replace (map (ren (upren 0 ξ)) Ts) with (snd (nren ξ (C, Ts)))
      by (simpl; apply map_ext; intros; apply ren_ext; intros i;
          unfold upren; destruct (Nat.ltb_spec i 0); [lia|]; rewrite Nat.sub_0_r; reflexivity).
    replace (map (ren (upren 0 ξ)) Us) with (snd (nren ξ (D, Us)))
      by (simpl; apply map_ext; intros; apply ren_ext; intros i;
          unfold upren; destruct (Nat.ltb_spec i 0); [lia|]; rewrite Nat.sub_0_r; reflexivity).
    exact (sd_ren _ _ _ Hsd _ _ Hr).
  - simpl; constructor.
Qed.

End Facts.

(** ** Renaming past the groups of an output context *)

Lemma upren_0 ξ i : upren 0 ξ i = ξ i.
Proof. unfold upren; destruct (Nat.ltb_spec i 0); [lia|]; simpl; rewrite Nat.sub_0_r; reflexivity. Qed.

Lemma upren_add a b ξ i : upren (a + b) ξ i = upren a (upren b ξ) i.
Proof.
  unfold upren; destruct (Nat.ltb_spec i (a + b)), (Nat.ltb_spec i a),
    (Nat.ltb_spec (i - a) b); try lia.
  replace (i - a - b) with (i - (a + b)) by lia; lia.
Qed.

Lemma upren_lt n ξ i : i < n -> upren n ξ i = i.
Proof. intros; unfold upren; destruct (Nat.ltb_spec i n); lia. Qed.

Lemma upren_ge n ξ i : n <= i -> upren n ξ i = n + ξ (i - n).
Proof. intros; unfold upren; destruct (Nat.ltb_spec i n); [lia|reflexivity]. Qed.

Lemma map_emap_ext f g (D : rng) :
  (forall t, f t = g t) -> map (emap f) D = map (emap g) D.
Proof. intros H; apply map_ext; intros; apply emap_ext; auto. Qed.

(** Group [D] of [D :: Ds] lives past [size Ds] variables. *)
Fixpoint gren (ξ : nat -> nat) (Ds : list rng) : list rng :=
  match Ds with
  | [] => []
  | D :: Ds' => map (emap (ren (upren (length D + size Ds') ξ))) D :: gren ξ Ds'
  end.

Lemma gren_ext ξ ζ Ds : (forall i, ξ i = ζ i) -> gren ξ Ds = gren ζ Ds.
Proof.
  intros H; induction Ds as [|D Ds IH]; simpl; f_equal; auto.
  apply map_emap_ext; intros; apply ren_ext, upren_ext, H.
Qed.

Lemma size_app A B : size (A ++ B) = size A + size B.
Proof. induction A; simpl; lia. Qed.

Lemma size_gren ξ Ds : size (gren ξ Ds) = size Ds.
Proof. induction Ds; simpl; rewrite ?length_map; lia. Qed.

Lemma gren_app ξ A B : gren ξ (A ++ B) = gren (upren (size B) ξ) A ++ gren ξ B.
Proof.
  induction A as [|D A IH]; simpl; auto.
  rewrite IH; f_equal; apply map_emap_ext; intros; apply ren_ext; intros i.
  rewrite size_app, Nat.add_assoc, upren_add; reflexivity.
Qed.

Lemma rmorph_ext G G' ξ ζ :
  (forall i, ξ i = ζ i) -> rmorph G G' ξ -> rmorph G G' ζ.
Proof.
  intros H Hr x e Hx; rewrite <- H, (Hr _ _ Hx); f_equal.
  apply emap_ext; intros; apply ren_ext, H.
Qed.

Lemma rmorph_groups Ds G G' ξ :
  rmorph G G' ξ -> rmorph (Ds ++ G) (gren ξ Ds ++ G') (upren (size Ds) ξ).
Proof.
  intros Hr; induction Ds as [|D Ds IH]; simpl.
  - eapply rmorph_ext; [|exact Hr]; intros; symmetry; apply upren_0.
  - pose proof (rmorph_up D _ _ _ IH) as H.
    eapply rmorph_ext; [intros; symmetry; apply upren_add|].
    replace (map (emap (ren (upren (length D + size Ds) ξ))) D)
      with (map (emap (ren (upren (length D) (upren (size Ds) ξ)))) D); auto.
    apply map_emap_ext; intros; apply ren_ext; intros; symmetry; apply upren_add.
Qed.

Lemma rmorph_nil ξ : rmorph [] [] ξ.
Proof. intros x e H; discriminate. Qed.

(** [arith] closes goals like [k + ξ (k + j - k) = k + (0 + ξ (j - 0))]:
    it makes the arguments of the same function agree, then calls [lia]. *)
Ltac arith :=
  repeat match goal with
  | |- context [?g ?x] =>
      is_var g;
      match goal with
      | |- context [g ?y] =>
          assert_fails (constr_eq x y);
          first [ lazymatch x with context [y] => replace x with y by lia end
                | lazymatch y with context [x] => replace y with x by lia end
                | replace y with x by lia ]
      end
  end; lia.

Ltac ltb_split :=
  repeat match goal with
  | |- context [?a <? ?b] => destruct (Nat.ltb_spec a b)
  end.
