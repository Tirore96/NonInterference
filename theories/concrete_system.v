
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Require Import RelationClasses.
From mathcomp Require Import all_ssreflect.
From mathcomp Require Import order.
From HB Require Import structures.
From deriving Require Import deriving.
Require Import Coq.Classes.DecidableClass.
Import Order.TTheory.
Open Scope order_scope.

Require Export NonInterference.theories.generic_model.

(* Concrete user processes, scheduler, and trace machinery. *)

Notation GetRequest := tt (only parsing).
Notation Syscall := true (only parsing).
Notation Idle := false (only parsing).

(* === 1. Concrete system === *)

Definition p_pub_concrete := @out Empty Unit GetRequest.

Definition alternate (A B C : Ty) (x y : [B]) (z : [C]) (pred : [A] -> bool) :=
  @map _ (Sum _ _) (Sum _ (Times Bool C)) B
                        inl
                        (fun o => if o is inr (true,z) then x else y)
                        (@loop (Sum A (Times Bool C))
                        (@map (Sum A _) _ _ (Sum _ _) id (fun o => inr o)
                        ((@sta (Sum _ _) _ Bool
                           (fun i v => match i with | inl i' => v || pred i' | _ => false end)
                           (fun o v => v)
                           false
                           (@out (Times Bool _ ) C z)
                        )))).
Definition p_priv_concrete := @alternate Bool Bool Unit Syscall Idle tt (fun i => i == Notify).

Definition scheduler : Proc Empty Bool :=
  map (O := Times Nat Unit) (O' := Bool) id
    (fun o => o.1 == 0)
    (sta (V := Nat) (O := Unit)
       (fun _ v => v) (fun _ v => v.+1 %% 2)
       1
       (out (O := Unit) tt)).

Definition handler_runtime := 2.

Definition pool_concrete := pool handler_runtime p_pub_concrete p_priv_concrete scheduler.

(* === 2. Example traces === *)

Definition Tsum' := ([T_in] + [T_out])%type.
Definition Tsum := Sum T_in T_out_userview.

Definition dI' : Tsum' := inl disk_in.
Definition tI' : Tsum' := inl timer_in.
Definition low_out x : [T_out] := (Some x,(None,(None,(None,(None,None))))).
Definition high_out x : [T_out] := (None,(Some x,(None,(None,(None,None))))).
Definition sched_o x : [T_out] := (None,(None,(Some x,(None,(None,None))))).
Definition nop_o x : [T_out] := (None,(None,(None,(Some x,(None,None))))).
Definition dI_o x : [T_out] := (None,(None,(None,(None,(Some x,None))))).
Definition tI_o x : [T_out] := (None,(None,(None,(None,(None,Some x))))).

Definition tmr_done' : Tsum' :=  inr (tI_o (Notify)).
Definition tmr_step' : Tsum' :=  inr (tI_o (Nothing)).

Definition dsk_done' : Tsum' :=  inr (dI_o (Notify)).
Definition dsk_step' : Tsum' :=  inr (dI_o (Nothing)).

Definition out_get' : Tsum' := inr (low_out GetRequest).
Definition out_nop' : Tsum' := inr (high_out Idle).
Definition out_syscall' : Tsum' := inr (high_out Syscall).

Definition sched_pub' : Tsum' := inr (sched_o false).
Definition sched_priv' : Tsum' := inr (sched_o true).

Definition nop_step' : Tsum' :=  inr (nop_o (Nothing)).
Definition nop_done' : Tsum' :=  inr (nop_o (Notify)).

Definition out_get : [Tsum] := inr (Some (inl (GetRequest))).
Definition out_nop : [Tsum] := inr (Some (inr Idle)).
Definition out_syscall : [Tsum] := inr (Some (inr Syscall)).
Definition w_None : [Tsum] := inr None.
Definition tI : [Tsum] := inl timer_in.
Definition dI : [Tsum] := inl disk_in.

Definition seqtype' := seq Tsum'.
Definition seqtype := seq ([T_in] + [T_out_userview]).

Ltac rewr := rewrite /model /reactive_system /pool_concrete /pool /slot /no_input /p_pub_concrete /alternate /p_priv_concrete /tI_o /ir_handler /scheduler /low_out.

Ltac lsolv := try solve [ reduce_tac;reduce_tac | reduce_tac;try solve [reduce_once | econ];simpl;first (reduce_tac;reduce_tac)];simpl.
Ltac reduce_tac2 :=
  (try rewr);
   (repeat
      reduce_once);(try swi_instans); rewrite ?eqxx /= /xor /=.

Ltac sta_state_reduce :=
  match goal with
  | |- context [(@sta T_event T_out state_type _ (output_update _ _) ?state _)] =>let reduced := eval cbv in state in
                                                                                                          pattern state; match goal with |- ?F state => change (F reduced) end; cbv beta
  end.

Ltac tecon := first [right; reflexivity | econ].

Ltac trace_step := (first [econ;[idtac | tecon | idtac] | econ];
  reduce_tac;try solve [reflexivity| reduce_tac;reduce_tac];simpl;try swi_instans;sta_state_reduce).
Ltac trace_last := (first [econ;[idtac | tecon | idtac] | econ];
  reduce_tac2;try solve [reflexivity| reduce_tac2;reduce_tac2];simpl;try swi_instans);
  econ; reduce_tac2;reduce_tac2; tecon; tecon; reduce_tac; tecon; tecon;
  reduce_tac; tecon; tecon; reduce_tac; tecon; tecon; reduce_tac; tecon;
  tecon; reduce_tac; tecon; tecon; reduce_tac; tecon.

Definition event_of (x : Tsum') : [T_event] :=
  match x with inl i => tag_in i | inr o => tag_out o end.
Definition run_states (init : [state_type])
  (observe : [T_out] -> [state_type] -> [state_type])
  (advance : [state_type] -> [state_type]) (es : seqtype') :=
  scanl (fun v e => state_step observe advance (event_of e) v) init es.
Definition state_row (v : [state_type]) :=
  (get_slice_count v, get_ir_mask v timer_irq, get_ir_mask v disk_irq,
   get_ir_pending v disk_irq, get_ir_pending v nop_irq).

Inductive Steps (I O : Ty) : seq ([I] + [O]) -> Proc I O -> Proc I O -> Prop :=
| Steps0 p : Steps nil p p
| StepsI p i p' t p'' : reduceI p i p' -> Steps t p' p'' -> Steps (inl i :: t) p p''
| StepsO p o p' t p'' : reduceO p o p' -> Steps t p' p'' -> Steps (inr o :: t) p p''.

Lemma Trace_Steps l (es : seqtype') (p : Proc T_in T_out) n :
  Trace (public_equiv _) l es p -> exists p', Steps (take n es) p p'.
Proof.
move=> H; elim: H n => [p0|p0 i p1 t Hr _ IH|p0 o' o p1 t Hr Ho _ IH] [|n] /=;
  try by exists p0; constructor.
- by case: (IH n) => p' Hs; exists p'; econstructor; eauto.
- by move/public_equiv_eq: Ho => Ho; subst; case: (IH n) => p' Hs; exists p'; econstructor; eauto.
Qed.

Section ModelStates.
Variables (observe : [T_out] -> [state_type] -> [state_type])
          (advance : [state_type] -> [state_type]).

Definition system (v : [state_type]) (q : Proc T_pool_in T_out) : Proc T_in T_out :=
  reactive_system v (output_update observe advance) q.

Lemma system_stepI v q i p :
  reduceI (system v q) i p -> exists q', p = system (state_step observe advance (tag_in i) v) q'.
Proof. by move/reduceI_fun => ->; case: i => [[]|] /=; eexists. Qed.

Lemma system_stepO v q o p :
  reduceO (system v q) o p -> exists q', p = system (state_step observe advance (tag_out o) v) q'.
Proof.
move/reduceO_fun; rewrite /system /reactive_system /=.
case: (stepO q) => o0 q0 /= [-> ->].
by eexists.
Qed.

Lemma system_steps (es : seqtype') v q p :
  Steps es (system v q) p ->
  exists q', p = system (foldl (fun v e => state_step observe advance (event_of e) v) v es) q'.
Proof.
elim: es v q p => [|[i|o] es IH] v q p H; inversion H; subst; clear H.
- by exists q.
- match goal with Hr : reduceI _ _ _, Hs : Steps _ _ _ |- _ =>
    case: (system_stepI Hr) => q' E; subst; exact: (IH _ _ _ Hs) end.
- match goal with Hr : reduceO _ _ _, Hs : Steps _ _ _ |- _ =>
    case: (system_stepO Hr) => q' E; subst; exact: (IH _ _ _ Hs) end.
Qed.

Theorem run_states_model init q l (es : seqtype') n :
  Trace (public_equiv _) l es (system init q) -> n < size es ->
  exists q', Steps (take n.+1 es) (system init q)
                   (system (nth init (run_states init observe advance es) n) q').
Proof.
move=> Ht Hn; case: (Trace_Steps n.+1 Ht) => p Hs.
case: (system_steps Hs) => q' E; exists q'.
by rewrite /run_states nth_scanl // -E.
Qed.

End ModelStates.

Definition map_tr (I O O' : Ty) (f : [O] -> [O']) (s : seq ([I] + [O])) := seq.map (fun x => match x with | inl x' => inl x' | inr y => inr (f y) end) s.
Lemma Trace_map : forall (A B B' : Ty) (p : Proc A B) (f : [B] -> [B']) (s : seq ([A] + [B])) (BRel : cEquiv [B]) (BRel' : cEquiv [B']) l,
    f_NI BRel BRel' f ->
    Trace BRel l s p -> Trace BRel' l (map_tr f s) (map id f p).
Proof.
  intros.
  elim : H0;ssa.
  econ. econ. econ. eauto. done.
  econ. econ. econ. eauto. apply H. done. done.
Qed.

