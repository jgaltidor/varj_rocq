(** * A VarJ typing core: T-Var, T-Field, T-Subs and T-Invk

    Trial encoding with de Bruijn indices.  The judgment
    [typing G Γ e T Ds] is the paper's Δ; Γ ⊢ e : T | Δ'.  [Ds] is the list
    of groups that typing [e] opens, innermost first; [T] lives in
    [Ds ++ G].  Left out of this core: object creation, inferred method type
    arguments (sift and match) and well-formedness premises. *)

From Stdlib Require Import List Arith Lia.
Import ListNotations.
From Trial Require Import Syntax Subtyping.

(** ** Lookup *)

Fixpoint find {A} (x : nat) (l : list (nat * A)) : option A :=
  match l with
  | [] => None
  | (y, a) :: l' => if Nat.eqb x y then Some a else find x l'
  end.

Lemma find_In {A} x (l : list (nat * A)) a : find x l = Some a -> In (x, a) l.
Proof.
  induction l as [|[y b] l IH]; simpl; [discriminate|].
  destruct (Nat.eqb_spec x y); [intros H; injection H as ->; subst; auto | auto].
Qed.

Inductive ftype : nat -> ntyp -> typ -> Prop :=
| FT_Class f C Ts cd S :
    CT C = Some cd -> find f (cfields cd) = Some S ->
    length Ts = length (cparams cd) ->
    ftype f (C, Ts) (subst (inst Ts) S)
| FT_Super f C Ts cd N T :
    CT C = Some cd -> find f (cfields cd) = None -> csuper cd = Some N ->
    length Ts = length (cparams cd) ->
    ftype f (nsubst (inst Ts) N) T ->
    ftype f (C, Ts) T.

Definition sig_subst (σ : nat -> typ) (s : msig) : msig :=
  let '(Dm, Us, U) := s in
  (map (esubst (up (length Dm) σ)) Dm, map (subst (up (length Dm) σ)) Us,
   subst (up (length Dm) σ) U).

Definition sig_ren (ξ : nat -> nat) (s : msig) : msig :=
  let '(Dm, Us, U) := s in
  (map (emap (ren (upren (length Dm) ξ))) Dm, map (ren (upren (length Dm) ξ)) Us,
   ren (upren (length Dm) ξ) U).

Inductive mtype : nat -> ntyp -> msig -> Prop :=
| MT_Class m C Ts cd s :
    CT C = Some cd -> find m (cmethods cd) = Some s ->
    length Ts = length (cparams cd) ->
    mtype m (C, Ts) (sig_subst (inst Ts) s)
| MT_Super m C Ts cd N s :
    CT C = Some cd -> find m (cmethods cd) = None -> csuper cd = Some N ->
    length Ts = length (cparams cd) ->
    mtype m (nsubst (inst Ts) N) s ->
    mtype m (C, Ts) s.

(** ** Expressions

    An expression variable is an index into the variable environment [Γ].
    Expressions bind no type variables, so the types inside them all live
    in the context the expression is typed in. *)

Inductive exp : Type :=
| EVar (n : nat)
| EField (e : exp) (f : nat)
| EInvk (e : exp) (m : nat) (Ps : list typ) (es : list exp).

Fixpoint eren (ξ : nat -> nat) (e : exp) : exp :=
  match e with
  | EVar n => EVar n
  | EField e f => EField (eren ξ e) f
  | EInvk e m Ps es => EInvk (eren ξ e) m (map (ren ξ) Ps) (map (eren ξ) es)
  end.

(** ** Combining contexts in T-Invk

    T-Invk opens the receiver's group and each argument's group.  In the
    output, the receiver's group is outermost, then the arguments' groups
    in order, so the last argument's group is innermost.  Each group, and
    each type that lived just inside it, is renamed to its new place. *)

(** The group an expression's type opens, and its body ∃∅.R. *)
Definition grp (T : typ) : rng :=
  match T with TEx D _ _ => D | TVar _ => [] end.
Definition body (T : typ) : typ :=
  match T with TEx _ C Ts => TEx [] C Ts | TVar x => TVar x end.
Definition glen (T : typ) : nat := length (grp T).

Fixpoint size (Ds : list rng) : nat :=
  match Ds with [] => 0 | D :: Ds' => length D + size Ds' end.

Fixpoint argsz (Tas : list typ) : nat :=
  match Tas with [] => 0 | T :: Tas' => glen T + argsz Tas' end.

(** The argument groups, each moved past the [base] variables before it. *)
Fixpoint place_groups (base : nat) (Tas : list typ) : list rng :=
  match Tas with
  | [] => []
  | T :: Tas' =>
      place_groups (base + glen T) Tas' ++
      [map (emap (ren (upren (glen T) (shift base)))) (grp T)]
  end.

Definition out (D : rng) (Tas : list typ) : list rng :=
  place_groups (length D) Tas ++ [D].

Definition osize (D : rng) (Tas : list typ) : nat := argsz Tas + length D.

(** Where a variable of the receiver's scope (its group, then [G]) lands. *)
Definition place_rcv (D : rng) (Tas : list typ) (x : nat) : nat :=
  if x <? length D then argsz Tas + x else osize D Tas + (x - length D).

(** Where a variable of argument [i]'s scope lands. *)
Definition place_arg (D : rng) (Tas : list typ) (i x : nat) : nat :=
  let n := glen (nth i Tas (TVar 0)) in
  if x <? n then argsz (skipn (S i) Tas) + x else osize D Tas + (x - n).

(** The substitution [Ps/Y] for a method signature found in the receiver's
    scope, with the result placed in the output context. *)
Definition minv (D : rng) (Tas Ps : list typ) (i : nat) : typ :=
  if i <? length Ps then ren (shift (osize D Tas)) (nth i Ps (TVar 0))
  else TVar (place_rcv D Tas (i - length Ps)).

Inductive typing : ctx -> list typ -> exp -> typ -> list rng -> Prop :=
| T_Var G Γ n T :
    nth_error Γ n = Some T ->
    typing G Γ (EVar n) T []
| T_Field G Γ e f D C Ts T :
    typing G Γ e (TEx D C Ts) [] ->
    ftype f (C, Ts) T ->
    typing G Γ (EField e f) T [D]
| T_Subs G Γ e U T Ds :
    typing G Γ e U Ds ->
    st (Ds ++ G) (Some U) (Some (ren (shift (size Ds)) T)) ->
    typing G Γ e T []
| T_Invk G Γ e D C Ts m Dm Us U Ps es Tas :
    typing G Γ e (TEx D C Ts) [] ->
    mtype m (C, Ts) (Dm, Us, U) ->
    length Ps = length Dm ->
    length Tas = length es ->
    length Us = length es ->
    (forall i ei Ti, nth_error es i = Some ei -> nth_error Tas i = Some Ti ->
       typing G Γ ei Ti []) ->
    (forall i Ti Ui, nth_error Tas i = Some Ti -> nth_error Us i = Some Ui ->
       st (out D Tas ++ G) (Some (ren (place_arg D Tas i) (body Ti)))
          (Some (subst (minv D Tas Ps) Ui))) ->
    (forall i l u P, nth_error Dm i = Some (l, u) -> nth_error Ps i = Some P ->
       st (out D Tas ++ G) (bsubst (minv D Tas Ps) l)
          (Some (ren (shift (osize D Tas)) P))) ->
    (forall i l u P, nth_error Dm i = Some (l, u) -> nth_error Ps i = Some P ->
       st (out D Tas ++ G) (Some (ren (shift (osize D Tas)) P))
          (bsubst (minv D Tas Ps) u)) ->
    typing G Γ (EInvk e m Ps es) (subst (minv D Tas Ps) U) (out D Tas).

(** ** Renaming output contexts *)

(** Group [D] of [D :: Ds] lives past [size Ds] variables. *)
Fixpoint gren (ξ : nat -> nat) (Ds : list rng) : list rng :=
  match Ds with
  | [] => []
  | D :: Ds' => map (emap (ren (upren (length D + size Ds') ξ))) D :: gren ξ Ds'
  end.

Lemma upren_0 ξ i : upren 0 ξ i = ξ i.
Proof. unfold upren; destruct (Nat.ltb_spec i 0); [lia|]; simpl; rewrite Nat.sub_0_r; reflexivity. Qed.

Lemma upren_add a b ξ i : upren (a + b) ξ i = upren a (upren b ξ) i.
Proof.
  unfold upren; destruct (Nat.ltb_spec i (a + b)), (Nat.ltb_spec i a),
    (Nat.ltb_spec (i - a) b); try lia.
  replace (i - a - b) with (i - (a + b)) by lia; lia.
Qed.

Lemma map_emap_ext f g (D : rng) :
  (forall t, f t = g t) -> map (emap f) D = map (emap g) D.
Proof. intros H; apply map_ext; intros; apply emap_ext; auto. Qed.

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

(** Renaming lifted past all the groups of an output context. *)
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

(** ** Lookup commutes with renaming *)

Lemma nren_nsubst_inst ζ cd C N Ts :
  CT C = Some cd -> csuper cd = Some N -> length Ts = length (cparams cd) ->
  nren ζ (nsubst (inst Ts) N) = nsubst (inst (map (ren ζ) Ts)) N.
Proof.
  intros HC Hs Hlen; destruct N as [E Vs]; unfold nren, nsubst; simpl; f_equal.
  rewrite map_map; apply map_ext_in; intros t Hin.
  apply ren_inst_closed with (n := length (cparams cd)); auto.
  eapply closed_super; eauto.
Qed.

Lemma ftype_ren f N T : ftype f N T -> forall ζ, ftype f (nren ζ N) (ren ζ T).
Proof.
  induction 1 as [f C Ts cd S HC Hf Hlen | f C Ts cd N T HC Hf Hs Hlen _ IH]; intros ζ.
  - unfold nren; simpl.
    rewrite ren_inst_closed with (n := length (cparams cd)); auto.
    + apply FT_Class with cd; auto; rewrite length_map; auto.
    + apply (CT_fields_closed C cd f S HC (find_In _ _ _ Hf)).
  - unfold nren; simpl; eapply FT_Super; eauto; [rewrite length_map; auto|].
    rewrite <- nren_nsubst_inst with (cd := cd) (C := C); eauto.
Qed.

Lemma ren_up_inst_closed k n Ts t ζ :
  length Ts = n -> closed_at (k + n) t ->
  ren (upren k ζ) (subst (up k (inst Ts)) t) = subst (up k (inst (map (ren ζ) Ts))) t.
Proof.
  intros Hlen Hc; rewrite ren_subst; apply Hc; intros i Hi.
  unfold up; destruct (Nat.ltb_spec i k).
  - simpl; unfold upren; destruct (Nat.ltb_spec i k); [auto|lia].
  - rewrite !ren_ren; unfold inst.
    rewrite (nth_indep (map (ren ζ) Ts) _ (ren ζ (TVar (i - k))))
      by (rewrite length_map; lia).
    rewrite map_nth, ren_ren; apply ren_ext; intros j.
    unfold upren, shift; destruct (Nat.ltb_spec (k + j) k); [lia|].
    f_equal; f_equal; lia.
Qed.

Lemma closed_b_bmap k n Ts ζ b :
  length Ts = n -> closed_b (k + n) b ->
  bmap (ren (upren k ζ)) (bsubst (up k (inst Ts)) b) =
  bsubst (up k (inst (map (ren ζ) Ts))) b.
Proof. destruct b; simpl; intros; f_equal; apply ren_up_inst_closed with (n := n); auto. Qed.

Lemma mtype_ren m N s : mtype m N s -> forall ζ, mtype m (nren ζ N) (sig_ren ζ s).
Proof.
  induction 1 as [m C Ts cd [[Dm Us] U] HC Hm Hlen | m C Ts cd N s HC Hm Hs Hlen _ IH];
    intros ζ.
  - destruct (CT_methods_closed _ _ _ _ _ _ HC (find_In _ _ _ Hm)) as [HD [HUs HU]].
    unfold nren; cbn [fst snd].
    replace (sig_ren ζ (sig_subst (inst Ts) (Dm, Us, U)))
      with (sig_subst (inst (map (ren ζ) Ts)) (Dm, Us, U)).
    + apply MT_Class with cd; auto; rewrite length_map; auto.
    + simpl; rewrite length_map; f_equal; [f_equal|].
      * rewrite map_map; apply map_ext_in; intros [l u] Hin.
        apply (proj1 (Forall_forall _ _)) with (x := (l, u)) in HD as [Hl Hu]; auto.
        unfold esubst, emap; simpl; f_equal; symmetry; apply closed_b_bmap with (n := length (cparams cd)); auto.
      * rewrite map_map; apply map_ext_in; intros t Hin.
        symmetry; apply ren_up_inst_closed with (n := length (cparams cd)); auto.
        eapply Forall_forall; eauto.
      * symmetry; apply ren_up_inst_closed with (n := length (cparams cd)); auto.
  - unfold nren; simpl; eapply MT_Super; eauto; [rewrite length_map; auto|].
    rewrite <- nren_nsubst_inst with (cd := cd) (C := C); eauto.
Qed.

(** ** Arithmetic on renamings

    [arith] closes goals like [k + ξ (k + j - k) = k + (0 + ξ (j - 0))]:
    it makes the arguments of the same function agree, then calls [lia]. *)

Ltac arith :=
  unfold glen in *;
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

(** ** Renaming doesn't change the shape of T-Invk's output *)

Lemma grp_ren ξ T : grp (ren ξ T) = map (emap (ren (upren (glen T) ξ))) (grp T).
Proof. destruct T; reflexivity. Qed.

Lemma glen_ren ξ T : glen (ren ξ T) = glen T.
Proof. unfold glen; rewrite grp_ren, length_map; reflexivity. Qed.

Lemma argsz_ren ξ Tas : argsz (map (ren ξ) Tas) = argsz Tas.
Proof. induction Tas; simpl; rewrite ?glen_ren; lia. Qed.

Lemma osize_ren f ξ D Tas : osize (map (emap f) D) (map (ren ξ) Tas) = osize D Tas.
Proof. unfold osize; rewrite argsz_ren, length_map; reflexivity. Qed.

Lemma place_rcv_ren f ξ D Tas x :
  place_rcv (map (emap f) D) (map (ren ξ) Tas) x = place_rcv D Tas x.
Proof. unfold place_rcv; rewrite osize_ren, argsz_ren, length_map; reflexivity. Qed.

Lemma nth_glen ξ Tas i : glen (nth i (map (ren ξ) Tas) (TVar 0)) = glen (nth i Tas (TVar 0)).
Proof.
  destruct (lt_dec i (length Tas)).
  - rewrite (nth_indep _ _ (ren ξ (TVar 0))) by (rewrite length_map; lia).
    rewrite map_nth; apply glen_ren.
  - rewrite !nth_overflow by (rewrite ?length_map; lia); reflexivity.
Qed.

Lemma place_arg_ren f ξ D Tas i x :
  place_arg (map (emap f) D) (map (ren ξ) Tas) i x = place_arg D Tas i x.
Proof.
  unfold place_arg; rewrite nth_glen, osize_ren, skipn_map, argsz_ren; reflexivity.
Qed.

Lemma minv_ren_eq f ξ D Tas Ps i :
  minv (map (emap f) D) (map (ren ξ) Tas) Ps i = minv D Tas Ps i.
Proof. unfold minv; rewrite osize_ren, place_rcv_ren; reflexivity. Qed.

Lemma size_place_groups base Tas : size (place_groups base Tas) = argsz Tas.
Proof.
  revert base; induction Tas as [|T Tas IH]; intros base; simpl; auto.
  rewrite size_app, IH; simpl; rewrite length_map; unfold glen; lia.
Qed.

Lemma size_out D Tas : size (out D Tas) = osize D Tas.
Proof. unfold out, osize; rewrite size_app, size_place_groups; simpl; lia. Qed.

Lemma gren_place_groups ξ base Tas :
  gren (upren base ξ) (place_groups base Tas) = place_groups base (map (ren ξ) Tas).
Proof.
  revert base; induction Tas as [|T Tas IH]; intros base; simpl; auto.
  rewrite gren_app, glen_ren; simpl; f_equal.
  - rewrite <- IH; apply gren_ext; intros i; rewrite length_map, Nat.add_0_r.
    rewrite <- upren_add, Nat.add_comm; reflexivity.
  - f_equal; rewrite grp_ren, !map_map, length_map, Nat.add_0_r.
    apply map_ext; intros e; rewrite !emap_emap; apply emap_ext; intros t.
    rewrite !ren_ren; apply ren_ext; intros j; unfold upren, shift; ltb_split; arith.
Qed.

Lemma gren_out ξ D Tas :
  gren ξ (out D Tas) = out (map (emap (ren (upren (length D) ξ))) D) (map (ren ξ) Tas).
Proof.
  unfold out; rewrite gren_app; simpl; rewrite !Nat.add_0_r, length_map.
  rewrite gren_place_groups; reflexivity.
Qed.

(** ** Renaming commutes with placing *)

Lemma ren_place n o k ρ ξ t :
  (forall x, x < n -> ρ x = o + x) -> (forall x, n <= x -> ρ x = k + (x - n)) ->
  o + n <= k ->
  ren (upren k ξ) (ren ρ t) = ren ρ (ren (upren n ξ) t).
Proof.
  intros H1 H2 Hk; rewrite !ren_ren; apply ren_ext; intros x.
  unfold upren at 2; destruct (Nat.ltb_spec x n).
  - rewrite H1 by auto; unfold upren; destruct (Nat.ltb_spec (o + x) k); [auto|lia].
  - rewrite H2 by auto; rewrite H2 by lia.
    unfold upren; destruct (Nat.ltb_spec (k + (x - n)) k); [lia|]; arith.
Qed.

Lemma argsz_skipn i Tas :
  i < length Tas -> argsz (skipn (S i) Tas) + glen (nth i Tas (TVar 0)) <= argsz Tas.
Proof.
  revert i; induction Tas as [|T Tas IH]; intros i Hi; simpl in *; [lia|].
  destruct i as [|i]; simpl; [lia|].
  specialize (IH i ltac:(lia)); simpl in IH; lia.
Qed.

Lemma ren_place_arg D Tas i T ξ t :
  nth_error Tas i = Some T ->
  ren (upren (osize D Tas) ξ) (ren (place_arg D Tas i) t) =
  ren (place_arg D Tas i) (ren (upren (glen T) ξ) t).
Proof.
  intros HT.
  assert (Hi : i < length Tas) by (apply nth_error_Some; congruence).
  assert (Hn : nth i Tas (TVar 0) = T) by (apply nth_error_nth; auto).
  apply ren_place with (o := argsz (skipn (S i) Tas)).
  - intros x Hx; unfold place_arg; rewrite Hn; destruct (Nat.ltb_spec x (glen T)); lia.
  - intros x Hx; unfold place_arg; rewrite Hn; destruct (Nat.ltb_spec x (glen T)); lia.
  - pose proof (argsz_skipn i Tas Hi); rewrite Hn in *; unfold osize; lia.
Qed.

Lemma body_ren ξ T : body (ren ξ T) = ren (upren (glen T) ξ) (body T).
Proof.
  destruct T as [x|D C Ts].
  - simpl; rewrite upren_0; reflexivity.
  - rewrite ren_TEx; cbn [body glen grp]; rewrite ren_TEx; cbn [map length].
    f_equal; apply map_ext; intros t.
    apply ren_ext; intros; rewrite upren_0; reflexivity.
Qed.

Lemma ren_shift_up k ξ t : ren (upren k ξ) (ren (shift k) t) = ren (shift k) (ren ξ t).
Proof. rewrite !ren_ren; apply ren_ext; intros j; unfold upren, shift; ltb_split; arith. Qed.

Lemma upren_lt n ξ i : i < n -> upren n ξ i = i.
Proof. intros; unfold upren; destruct (Nat.ltb_spec i n); lia. Qed.

Lemma upren_ge n ξ i : n <= i -> upren n ξ i = n + ξ (i - n).
Proof. intros; unfold upren; destruct (Nat.ltb_spec i n); [lia|reflexivity]. Qed.

Lemma ren_minv D Tas Ps ξ t :
  ren (upren (osize D Tas) ξ) (subst (minv D Tas Ps) t) =
  subst (minv D Tas (map (ren ξ) Ps)) (ren (upren (length Ps) (upren (length D) ξ)) t).
Proof.
  rewrite ren_subst, subst_ren; apply subst_ext; intros i.
  destruct (lt_dec i (length Ps)) as [Hi|Hi].
  - rewrite upren_lt by auto; unfold minv; rewrite length_map.
    destruct (Nat.ltb_spec i (length Ps)); [|lia].
    rewrite (nth_indep (map (ren ξ) Ps) _ (ren ξ (TVar 0))) by (rewrite length_map; lia).
    rewrite map_nth; apply ren_shift_up.
  - rewrite upren_ge by lia; unfold minv; rewrite length_map.
    destruct (Nat.ltb_spec i (length Ps)); [lia|].
    destruct (Nat.ltb_spec (length Ps + upren (length D) ξ (i - length Ps)) (length Ps));
      [lia|].
    simpl; f_equal; unfold place_rcv, osize, upren; ltb_split; arith.
Qed.

Lemma ren_minv' f D Tas Ps ξ t :
  ren (upren (osize D Tas) ξ) (subst (minv D Tas Ps) t) =
  subst (minv (map (emap f) D) (map (ren ξ) Tas) (map (ren ξ) Ps))
        (ren (upren (length Ps) (upren (length D) ξ)) t).
Proof.
  rewrite ren_minv; apply subst_ext; intros; symmetry; apply minv_ren_eq.
Qed.



(** ** Renaming preserves typing: weakening (TameFJ Lemma 11) *)

Lemma typing_ren G Γ e T Ds :
  typing G Γ e T Ds -> forall G' ξ, rmorph G G' ξ ->
  typing G' (map (ren ξ) Γ) (eren ξ e) (ren (upren (size Ds) ξ) T) (gren ξ Ds).
Proof.
  induction 1 as [G Γ n T Hn
                 | G Γ e f D C Ts T He IHe Hf
                 | G Γ e U T Ds He IHe Hs
                 | G Γ e D C Ts m Dm Us U Ps es Tas He IHe Hm HPs HTas HUs Hes IHes
                     Hargs Hlo Hup];
    intros G' ξ Hr.
  - (* T_Var *)
    cbn [size gren eren]; rewrite (ren_ext T (upren 0 ξ) ξ) by (intros; apply upren_0).
    apply T_Var; rewrite nth_error_map, Hn; reflexivity.
  - (* T_Field *)
    cbn [size gren eren]; rewrite Nat.add_0_r.
    specialize (IHe G' ξ Hr); cbn [size gren] in IHe.
    rewrite (ren_ext _ (upren 0 ξ) ξ), ren_TEx in IHe by (intros; apply upren_0).
    eapply T_Field; [exact IHe|].
    exact (ftype_ren _ _ _ Hf (upren (length D) ξ)).
  - (* T_Subs *)
    specialize (IHe G' ξ Hr); cbn [size gren]; eapply T_Subs; [exact IHe|].
    pose proof (proj2 (proj2 (proj2 sub_ren)) _ _ _ Hs _ _ (rmorph_groups Ds G G' ξ Hr))
      as H; cbn [bmap option_map] in H.
    rewrite size_gren.
    replace (ren (shift (size Ds)) (ren (upren 0 ξ) T))
      with (ren (upren (size Ds) ξ) (ren (shift (size Ds)) T)); [exact H|].
    rewrite !ren_ren; apply ren_ext; intros; unfold upren, shift; ltb_split; arith.
  - (* T_Invk *)
    set (ζ := upren (length D) ξ).
    specialize (IHe G' ξ Hr); cbn [size gren] in IHe.
    rewrite (ren_ext _ (upren 0 ξ) ξ), ren_TEx in IHe by (intros; apply upren_0).
    pose proof (mtype_ren _ _ _ Hm ζ) as Hm1; cbn [sig_ren nren fst snd] in Hm1.
    pose proof (rmorph_groups (out D Tas) G G' ξ Hr) as Hr'.
    rewrite gren_out in Hr' |- *; rewrite size_out in Hr' |- *.
    rewrite ren_minv' with (f := ren ζ), HPs.
    cbn [eren]; apply T_Invk with (C := C) (Ts := map (ren ζ) Ts)
      (Dm := map (emap (ren (upren (length Dm) ζ))) Dm)
      (Us := map (ren (upren (length Dm) ζ)) Us); auto.
    + rewrite !length_map; auto.
    + rewrite !length_map; auto.
    + rewrite !length_map; auto.
    + intros i ei Ti Hei HTi.
      apply nth_error_map_inv in Hei as [e0 [He0 ->]].
      apply nth_error_map_inv in HTi as [T0 [HT0 ->]].
      specialize (IHes _ _ _ He0 HT0 G' ξ Hr); cbn [size gren] in IHes.
      rewrite (ren_ext _ (upren 0 ξ) ξ) in IHes by (intros; apply upren_0); exact IHes.
    + intros i Ti Ui HTi HUi.
      apply nth_error_map_inv in HTi as [T0 [HT0 ->]].
      apply nth_error_map_inv in HUi as [U0 [HU0 ->]].
      pose proof (proj2 (proj2 (proj2 sub_ren)) _ _ _ (Hargs _ _ _ HT0 HU0) _ _ Hr') as H.
      cbn [bmap option_map] in H.
      rewrite ren_place_arg with (T := T0), ren_minv' with (f := ren ζ), HPs in H by auto.
      rewrite body_ren.
      rewrite (ren_ext _ (place_arg _ _ i) (place_arg D Tas i))
        by (intros; apply place_arg_ren).
      exact H.
    + intros i l u P Hi HP.
      apply nth_error_map_inv in Hi as [[l0 u0] [Hi Heq]]; injection Heq as -> ->.
      apply nth_error_map_inv in HP as [P0 [HP0 ->]].
      pose proof (proj2 (proj2 (proj2 sub_ren)) _ _ _ (Hlo _ _ _ _ Hi HP0) _ _ Hr') as H.
      rewrite osize_ren.
      replace (bsubst _ (bmap _ l0)) with
        (bmap (ren (upren (osize D Tas) ξ)) (bsubst (minv D Tas Ps) l0)).
      * cbn [bmap option_map] in H |- *; rewrite ren_shift_up in H; exact H.
      * destruct l0; simpl; f_equal; rewrite ren_minv' with (f := ren ζ), HPs; reflexivity.
    + intros i l u P Hi HP.
      apply nth_error_map_inv in Hi as [[l0 u0] [Hi Heq]]; injection Heq as -> ->.
      apply nth_error_map_inv in HP as [P0 [HP0 ->]].
      pose proof (proj2 (proj2 (proj2 sub_ren)) _ _ _ (Hup _ _ _ _ Hi HP0) _ _ Hr') as H.
      rewrite osize_ren.
      replace (bsubst _ (bmap _ u0)) with
        (bmap (ren (upren (osize D Tas) ξ)) (bsubst (minv D Tas Ps) u0)).
      * cbn [bmap option_map] in H |- *; rewrite ren_shift_up in H; exact H.
      * destruct u0; simpl; f_equal; rewrite ren_minv' with (f := ren ζ), HPs; reflexivity.
Qed.
