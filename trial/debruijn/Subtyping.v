(** * VarJ subtyping (Figure "Subtyping Relations" of the dissertation)

    Trial encoding with de Bruijn indices. *)

From Stdlib Require Import List Arith Lia.
Import ListNotations.
From Trial Require Import Syntax.

(** ** Type contexts

    A context is a list of groups, innermost first.  Each group is the range
    of one opened existential type (or of a class's or method's type
    parameters).  A group's bounds live in the context made of that group
    and the groups after it, so bounds may mention every variable of their
    own group: VarJ's bounds are F-bounded. *)

Definition ctx : Type := list rng.

Fixpoint lookup (G : ctx) (x : nat) : option entry :=
  match G with
  | [] => None
  | D :: G' =>
      if x <? length D then nth_error D x
      else option_map (emap (ren (shift (length D)))) (lookup G' (x - length D))
  end.

Lemma lookup_here D G x : x < length D -> lookup (D :: G) x = nth_error D x.
Proof. intros H; simpl; destruct (Nat.ltb_spec x (length D)); [auto|lia]. Qed.

Lemma lookup_there D G x :
  lookup (D :: G) (length D + x) =
  option_map (emap (ren (shift (length D)))) (lookup G x).
Proof.
  simpl; destruct (Nat.ltb_spec (length D + x) (length D)); [lia|].
  f_equal; f_equal; lia.
Qed.

(** ** Class table

    Only what subtyping needs: each class's type parameters, with their
    definition-site variances and bounds, and its superclass ([None] for
    Object).  Both live in the scope of the class's own parameters. *)

(** A method signature <Dm> Us -> U: the method's type parameters [Dm]
    (living in [Dm] plus the class's parameters), argument types [Us] and
    result type [U], both in the same scope. *)
Definition msig : Type := (rng * list typ * typ)%type.

Record classdef : Type := {
  cparams : list (variance * entry);
  csuper : option ntyp;
  cfields : list (nat * typ);
  cmethods : list (nat * msig)
}.

Parameter CT : cname -> option classdef.

Definition closed_b (n : nat) (b : bnd) : Prop :=
  match b with None => True | Some t => closed_at n t end.

(** Assumed here, proved from class well-formedness in a full development:
    field types and method signatures mention no variables beyond the
    class's (and the method's) type parameters. *)
Axiom CT_fields_closed : forall C cd f S,
  CT C = Some cd -> In (f, S) (cfields cd) -> closed_at (length (cparams cd)) S.

Axiom CT_methods_closed : forall C cd m Dm Us U,
  CT C = Some cd -> In (m, (Dm, Us, U)) (cmethods cd) ->
  let n := length Dm + length (cparams cd) in
  Forall (fun e => closed_b n (fst e) /\ closed_b n (snd e)) Dm /\
  Forall (closed_at n) Us /\ closed_at n U.

Definition VT (cd : classdef) : list variance := map fst (cparams cd).

(** Assumed here, proved from class well-formedness in a full development:
    a superclass mentions no variables beyond its class's parameters. *)
Axiom CT_super_closed : forall C cd D Us,
  CT C = Some cd -> csuper cd = Some (D, Us) ->
  Forall (closed_at (length (cparams cd))) Us.

(** ** The three subtyping relations

    [sd] is definition-site subtyping ≺: on class types (rules SD-Super
    and SD-Var).  Rule SD-X (X ≺: X) is left out: substituting a type for X
    turns X ≺: X into a statement about existential types, which [sd]
    doesn't relate, and Appendix B's substitution lemma skips that case.
    [vsub G v T U] is v(T, U).  [se] is existential subtyping ⊏:, and [st]
    is subtyping <:. *)

Inductive sd : ctx -> ntyp -> ntyp -> Prop :=
| SD_Super G C Ts D Us cd N :
    CT C = Some cd -> csuper cd = Some N -> C <> D ->
    length Ts = length (cparams cd) ->
    sd G (nsubst (inst Ts) N) (D, Us) ->
    sd G (C, Ts) (D, Us)
| SD_Var G C Ts Us cd :
    CT C = Some cd ->
    length Ts = length (cparams cd) -> length Us = length (cparams cd) ->
    (forall i v T U, nth_error (VT cd) i = Some v ->
       nth_error Ts i = Some T -> nth_error Us i = Some U -> vsub G v T U) ->
    sd G (C, Ts) (C, Us)

with vsub : ctx -> variance -> typ -> typ -> Prop :=
| V_Co G T U : st G (Some T) (Some U) -> vsub G Co T U
| V_Contra G T U : st G (Some U) (Some T) -> vsub G Contra T U
| V_Inv G T U : st G (Some T) (Some U) -> st G (Some U) (Some T) -> vsub G Inv T U
| V_Bi G T U : vsub G Bi T U

with se : ctx -> bnd -> bnd -> Prop :=
| SE_SD G D C Ts C' Us :
    sd (D :: G) (C, Ts) (C', Us) ->
    se G (Some (TEx D C Ts)) (Some (TEx D C' Us))
| SE_Refl G B : se G B B
| SE_Tran G B1 B2 B3 : se G B1 B2 -> se G B2 B3 -> se G B1 B3
| SE_Bot G B : se G None B
| SE_Pack G D D' C Us Ts :
    length Ts = length D ->
    (forall i l u T, nth_error D i = Some (l, u) -> nth_error Ts i = Some T ->
       st (D' :: G) (bsubst (pack Ts (length D')) l) (Some T)) ->
    (forall i l u T, nth_error D i = Some (l, u) -> nth_error Ts i = Some T ->
       st (D' :: G) (Some T) (bsubst (pack Ts (length D')) u)) ->
    se G (Some (TEx D' C (map (subst (pack Ts (length D'))) Us)))
         (Some (TEx D C Us))

with st : ctx -> bnd -> bnd -> Prop :=
| ST_SE G B B' : se G B B' -> st G B B'
| ST_Tran G B1 B2 B3 : st G B1 B2 -> st G B2 B3 -> st G B1 B3
| ST_LBound G x l u : lookup G x = Some (l, u) -> st G l (Some (TVar x))
| ST_UBound G x l u : lookup G x = Some (l, u) -> st G (Some (TVar x)) u.

Scheme sd_mut := Induction for sd Sort Prop
with vsub_mut := Induction for vsub Sort Prop
with se_mut := Induction for se Sort Prop
with st_mut := Induction for st Sort Prop.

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

Combined Scheme sub_mutind from sd_mut, vsub_mut, se_mut, st_mut.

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

Lemma closed_super C cd D Us t :
  CT C = Some cd -> csuper cd = Some (D, Us) -> In t Us ->
  closed_at (length (cparams cd)) t.
Proof.
  intros HC Hs Hin; eapply Forall_forall; [eapply CT_super_closed; eauto | exact Hin].
Qed.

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
    intros G C Ts D Us cd [E Vs] HC Hs Hne Hlen _ IH G' ξ Hr; simpl.
    apply SD_Super with cd (E, Vs); auto; [rewrite length_map; auto|].
    specialize (IH G' ξ Hr); unfold nren, nsubst in *; simpl in *.
    rewrite map_map in IH; erewrite map_ext_in; [exact IH|].
    intros t Hin; symmetry; apply ren_inst_closed with (n := length (cparams cd)); auto.
    eapply closed_super; eauto.
  - (* SD_Var *)
    intros G C Ts Us cd HC HTs HUs _ IH G' ξ Hr; simpl.
    apply SD_Var with cd; auto; try (rewrite length_map; auto).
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
    intros G C Ts D Us cd [E Vs] HC Hs Hne Hlen _ IH G' σ Hm; simpl.
    apply SD_Super with cd (E, Vs); auto; [rewrite length_map; auto|].
    specialize (IH G' σ Hm); unfold nsubst in *; simpl in *.
    rewrite map_map in IH; erewrite map_ext_in; [exact IH|].
    intros t Hin; symmetry; apply subst_inst_closed with (n := length (cparams cd)); auto.
    eapply closed_super; eauto.
  - (* SD_Var *)
    intros G C Ts Us cd HC HTs HUs _ IH G' σ Hm; simpl.
    apply SD_Var with cd; auto; try (rewrite length_map; auto).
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
