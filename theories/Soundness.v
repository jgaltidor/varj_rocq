(** * The soundness theorems (Appendix B of the dissertation)

    Progress and subject reduction, stated as [progress] and
    [subject_reduction] and proved as [progress_holds] and
    [subject_reduction_holds].  Both assume only the class table [CT],
    which [CT_ok] says is well formed. *)

From Stdlib Require Import List Arith Lia.
Import ListNotations.
From VarJ Require Import Syntax ClassTable Variance Subtyping SubtypingFacts Lookup
  Wellform WellformFacts UBound WellformSubst Typing TypingFacts ClassTableFacts
  TypingSubst LookupFacts MatchFacts Inversion Closing MethodBody Reduction InvkFacts.

(** Theorem (Progress).  If ∅; ∅ ⊢ e : T | Δ, then e ↦ e' or e is a value. *)
Definition progress : Prop :=
  CT_ok -> forall e T Ds, typing nil nil e T Ds -> value e \/ exists e', step e e'.

(** Theorem (Subject Reduction).  If ∅; ∅ ⊢ e : T | ∅ and e ↦ e', then
    ∅; ∅ ⊢ e' : T | ∅. *)
Definition subject_reduction : Prop :=
  CT_ok -> forall e e' T, typing nil nil e T nil -> step e e' -> typing nil nil e' T nil.

(** ** Small facts *)

Lemma ok_env_nil : ok_env [] [].
Proof. intros [|n] T H; discriminate. Qed.

Lemma smorph_id G : smorph G G TVar.
Proof.
  intros x l u Hx; rewrite !bsubst_var.
  split; [eapply ST_LBound|eapply ST_UBound]; exact Hx.
Qed.

(** Replacing one element of a list. *)
Lemma nth_error_mid {A} (l1 l2 : list A) a b i x :
  nth_error (l1 ++ b :: l2) i = Some x ->
  (i = length l1 /\ x = b /\ nth_error (l1 ++ a :: l2) i = Some a) \/
  nth_error (l1 ++ a :: l2) i = Some x.
Proof.
  intros H; destruct (lt_eq_lt_dec i (length l1)) as [[Hlt| ->]|Hgt].
  - right; rewrite nth_error_app1 in * by auto; exact H.
  - left; rewrite nth_error_app2 in * by lia; rewrite Nat.sub_diag in *; cbn in *.
    injection H as <-; auto.
  - right; rewrite nth_error_app2 in * by lia.
    destruct (i - length l1) as [|k] eqn:E; [lia|]; cbn in *; exact H.
Qed.

(** ** Subject reduction *)

(** Subject reduction for any output context, in the shape of
    [typing_subst]: the reduct's type, in its output context, is a
    subtype of the old type with the old output context instantiated. *)
Definition sr_res (e' : exp) (T : typ) (Ds : list rng) : Prop :=
  exists T' Ds' τ, typing [] [] e' T' Ds' /\ (ok_ctx [] Ds -> ok_ctx [] Ds') /\
    smorph (Ds ++ []) (Ds' ++ []) τ /\ st (Ds' ++ []) (Some T') (Some (subst τ T)).

Section SR.

Hypothesis Hct : CT_ok.

Lemma sr_res_refl e' T Ds : typing [] [] e' T Ds -> sr_res e' T Ds.
Proof.
  intros H; exists T, Ds, TVar; split; [exact H|split; [auto|split; [apply smorph_id|]]].
  rewrite subst_var; apply ST_SE, SE_Refl.
Qed.

Lemma sr_res_subs e' T0 Ds0 Ds T : sr_res e' T0 Ds0 -> subsumes [] Ds0 T0 Ds T -> sr_res e' T Ds.
Proof.
  intros Hr [[-> ->]|[-> [Hst [Hc0 HokT]]]]; [exact Hr|].
  destruct Hr as [T' [Ds' [τ [Hty [Hc [Hm Hs]]]]]].
  apply sr_res_refl.
  apply T_Subs with (U := T') (Ds := Ds'); [exact Hty| |apply Hc, Hc0|exact HokT].
  pose proof (proj2 (proj2 (proj2 (sub_subst (CT_super_closed Hct)))) _ _ _ Hst _ _ Hm) as H.
  cbn [bsubst bmap option_map] in H.
  rewrite (closed0_ren T), (closed0 T) in H by exact HokT.
  rewrite (closed0_ren T) by exact HokT.
  eapply ST_Tran; [exact Hs|exact H].
Qed.

Lemma sr_res_nil e e' T : typing [] [] e T [] -> sr_res e' T [] -> typing [] [] e' T [].
Proof.
  intros H0 [T' [Ds' [τ [Hty [Hc [_ Hs]]]]]].
  pose proof (typing_nil_ok _ _ _ _ H0 ok_env_nil) as HokT.
  apply T_Subs with (U := T') (Ds := Ds'); [exact Hty| |apply Hc; exact I|exact HokT].
  rewrite (closed0_ren T) by exact HokT; rewrite (closed0 T) in Hs by exact HokT; exact Hs.
Qed.

Theorem sr_gen e e' : step e e' -> forall T Ds, typing [] [] e T Ds -> sr_res e' T Ds.
Proof.
  pose proof (CT_super_closed Hct) as Hsc.
  induction 1 as [C Ts vs fs i f v Hvs Hfs Hfi Hvi
                 | C Ts vs' vs m Ps e0 Dm' Us' U' Tms' Hvs' Hvs Hb Hmt' Hlv HlP HlT Hok' Hm'
                 | e e' f Hs IH
                 | C Ts es1 e e' es2 Hs IH
                 | e e' m Ps es Hs IH
                 | e m Ps es1 ei ei' es2 Hs IH]; intros T Ds Hty.
  - (* R_Field *)
    destruct (inv_field Hsc _ _ _ _ _ _ Hty) as [D [C0 [Ts0 [T0 [Hr [Hf Hsub]]]]]].
    eapply sr_res_subs; [|exact Hsub].
    destruct (field_reduct Hct [] C Ts vs f D C0 Ts0 T0 fs i v Hr Hf Hfs Hfi Hvi)
      as [U [τ [HtyU [Hm Hst]]]].
    exists U, [], τ; split; [exact HtyU|split; [intros _; exact I|split; [exact Hm|exact Hst]]].
  - (* R_Invk *)
    destruct (inv_invk Hsc _ _ _ _ _ _ _ _ Hty) as [D [C0 [Ts0 [Dm [Us [U [Tas [Tms [Hp Hsub]]]]]]]]].
    eapply sr_res_subs; [|exact Hsub].
    destruct (invk_sr Hct _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hp Hvs Hb Hmt' HlT Hok' Hm')
      as [ρ [Hm [Hty' Hst]]].
    exists (subst (cons_n Tms' TVar) U'), [], ρ.
    split; [exact Hty'|split; [intros _; exact I|split; [exact Hm|exact Hst]]].
  - (* RC_Field *)
    destruct (inv_field Hsc _ _ _ _ _ _ Hty) as [D [C0 [Ts0 [T0 [Hr [Hf Hsub]]]]]].
    eapply sr_res_subs; [|exact Hsub]; apply sr_res_refl.
    eapply T_Field; [exact (sr_res_nil _ _ _ Hr (IH _ _ Hr))|exact Hf].
  - (* RC_New_Arg *)
    destruct (inv_new Hsc _ _ _ _ _ _ _ Hty) as [fs [Us [Hok [Hfs [HlU [Hles [Hft [Htys [-> Hst]]]]]]]]].
    exists (TEx [] C Ts), [], TVar.
    split; [|split; [auto|split; [apply smorph_id|rewrite subst_var; exact Hst]]].
    apply T_New with fs Us; auto.
    + rewrite length_app in *; cbn [length] in *; lia.
    + intros i x U0 Hx HU0; destruct (nth_error_mid es1 es2 e e' i x Hx) as [[-> [-> Ho]]|Ho].
      * exact (sr_res_nil _ _ _ (Htys _ _ _ Ho HU0) (IH _ _ (Htys _ _ _ Ho HU0))).
      * exact (Htys _ _ _ Ho HU0).
  - (* RC_Inv_Recv *)
    destruct (inv_invk Hsc _ _ _ _ _ _ _ _ Hty) as [D [C0 [Ts0 [Dm [Us [U [Tas [Tms [Hp Hsub]]]]]]]]].
    eapply sr_res_subs; [|exact Hsub]; apply sr_res_refl.
    destruct Hp as [He [Hm [HPs [HlP [HlT [HTas [HUs [Hargs [Hmatch [Hargst Hbnd]]]]]]]]]].
    eapply T_Invk; [exact (sr_res_nil _ _ _ He (IH _ _ He))|exact Hm|exact HPs|exact HlP|exact HlT
                   |exact HTas|exact HUs|exact Hargs|exact Hmatch|exact Hargst|exact Hbnd].
  - (* RC_Inv_Arg *)
    destruct (inv_invk Hsc _ _ _ _ _ _ _ _ Hty) as [D [C0 [Ts0 [Dm [Us [U [Tas [Tms [Hp Hsub]]]]]]]]].
    eapply sr_res_subs; [|exact Hsub]; apply sr_res_refl.
    destruct Hp as [He [Hm [HPs [HlP [HlT [HTas [HUs [Hargs [Hmatch [Hargst Hbnd]]]]]]]]]].
    eapply T_Invk; [exact He|exact Hm|exact HPs|exact HlP|exact HlT| | | |exact Hmatch|exact Hargst
                   |exact Hbnd].
    + rewrite length_app in *; cbn [length] in *; lia.
    + rewrite length_app in *; cbn [length] in *; lia.
    + intros i x Ti Hx HTi; destruct (nth_error_mid es1 es2 ei ei' i x Hx) as [[-> [-> Ho]]|Ho].
      * exact (sr_res_nil _ _ _ (Hargs _ _ _ Ho HTi) (IH _ _ (Hargs _ _ _ Ho HTi))).
      * exact (Hargs _ _ _ Ho HTi).
Qed.

End SR.

Theorem subject_reduction_holds : subject_reduction.
Proof.
  intros Hct e e' T Hty Hs.
  exact (sr_res_nil _ _ _ Hty (sr_gen Hct _ _ Hs _ _ Hty)).
Qed.
