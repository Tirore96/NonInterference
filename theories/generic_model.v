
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

Require Export NonInterference.theories.theorems.

(* Generic process-scheduling model shared by all interrupt policies. *)

(* === 0. Input and output types === *)

Definition T_in := Option Unit.
Notation timer_in := (Some tt) (only parsing).
Notation disk_in := None (only parsing).
Notation Notify := true (only parsing).
Notation Nothing := false (only parsing).
Definition T_out := Times (Option Unit) (Times (Option Bool) (Times (Option Bool)
                      (Times (Option Bool) (Times (Option Bool) (Option Bool))))).
Definition T_out_userview := Option (Sum Unit Bool).

(* === 1. Interrupt handler and process identifiers === *)

Definition handler_type := Proc Empty Bool.

Definition ir_handler (runtime : nat) : handler_type :=
  map (O := Times Nat Unit) (O' := Bool) id
    (fun o => if o.1 == 0 then Notify else Nothing)
    (sta (V := Nat) (O := Unit)
       (fun _ v => v) (fun _ v => v.+1 %% runtime)
       0
       (out (O := Unit) tt)).

Definition cur_pid := Sum Bool Nat.
Definition disk_pid      : [cur_pid] := inl true.
Definition nop_pid       : [cur_pid] := inl false.
Definition timer_pid     : [cur_pid] := inr 0.
Definition scheduler_pid : [cur_pid] := inr 1.
Definition priv_pid      : [cur_pid] := inr 2.
Definition pub_pid       : [cur_pid] := inr 3.
Definition initial_pid   : [cur_pid] := pub_pid.

(* === 2. Model state === *)
Definition mask := Bool.
Definition pending := Bool.
Definition ir_bits := Times pending mask.
Definition slice_count := Nat.
Definition ic := Times ir_bits (Times ir_bits ir_bits).
Definition count := Nat.
Definition re_sched := Bool.
Definition prev_pid := Bool.
Definition pids := Times cur_pid prev_pid.
Definition ic_count := Times slice_count ic.
Definition bool_state := Times re_sched ic_count.
Definition irq := Option (Sum Unit Unit).
Notation timer_irq := (Some (inl tt)).
Notation disk_irq := (Some (inr tt)).
Notation nop_irq := None (only parsing).
Definition irq_of_input (i : [T_in]) : [irq] :=
  if i is Some _ then timer_irq else disk_irq.
Definition all_interrupts : seq [irq] :=
  [:: timer_irq; disk_irq; nop_irq].
Definition sans_timer : seq [irq] :=
  [:: disk_irq; nop_irq].
Definition state_type := Times pids bool_state.

Definition get_pids (v : [state_type]) := v.1.
Definition get_bool_state (v : [state_type]) := v.2.
Definition get_cur_pid (v : [state_type]) := (get_pids v).1.
Definition get_prev_pid (v : [state_type]) := (get_pids v).2.
Definition get_re_sched (v : [state_type]) := (get_bool_state v).1.
Definition get_ic_count (v : [state_type]) := (get_bool_state v).2.
Definition get_slice_count (v : [state_type]) := (get_ic_count v).1.
Definition get_ic (v : [state_type]) := (get_ic_count v).2.

Definition get_ir_bits' (ic : [ic]) (ir : [irq]) : [ir_bits] :=
  match ir with
  | nop_irq   => ic.1
  | disk_irq  => ic.2.1
  | timer_irq => ic.2.2
  end.
Definition get_ir_bits (v : [state_type]) (ir : [irq]) := get_ir_bits' (get_ic v) ir.

Definition get_pending' (bits : [ir_bits]) := bits.1.
Definition get_mask' (bits : [ir_bits]) := bits.2.

Definition get_ir_pending (v : [state_type]) (ir : [irq]) := get_pending' (get_ir_bits v ir).
Definition get_ir_mask (v : [state_type]) (ir : [irq]) := get_mask' (get_ir_bits v ir).

Definition update_pids (v : [state_type]) pids : [state_type] := (pids,v.2).
Definition update_bool_state (v : [state_type]) bs : [state_type] := (v.1,bs).
Definition update_cur_pid (v : [state_type]) cur_pid : [state_type] := update_pids v (cur_pid,(get_pids v).2).
Definition update_prev_pid (v : [state_type]) prev_pid : [state_type] := update_pids v ((get_pids v).1,prev_pid).
Definition update_re_sched (v : [state_type]) re_sched : [state_type] := update_bool_state v (re_sched,(get_bool_state v).2).

Definition update_ir_bits' (myic : [ic]) (ir : [irq]) (bits : [ir_bits]) : [ic] :=
  match ir with
  | nop_irq   => (bits, myic.2)
  | disk_irq  => (myic.1, (bits, myic.2.2))
  | timer_irq => (myic.1, (myic.2.1, bits))
  end.

Definition update_ic_count (v : [state_type]) icc : [state_type] := update_bool_state v ((get_bool_state v).1,icc).
Definition update_slice_count (v : [state_type]) c : [state_type] := update_ic_count v (c,(get_ic_count v).2).
Definition update_ic (v : [state_type]) ic : [state_type] := update_ic_count v ((get_ic_count v).1,ic).
Definition update_ir_bits (v : [state_type]) (ir : [irq]) (bits : [ir_bits]) := update_ic v (update_ir_bits' (get_ic v) ir bits).

Definition update_ir_pending (v : [state_type]) (ir : [irq]) pending : [state_type] :=
  update_ir_bits v ir (pending,get_ir_mask v ir).
Definition update_ir_mask (v : [state_type]) (ir : [irq]) mask : [state_type] :=
  update_ir_bits v ir (get_ir_pending v ir,mask).

Definition or_ir_bits (b1 b2 : [ir_bits]) : [ir_bits] := (b1.1 || b2.1, b1.2 || b2.2).
Definition or_ic (c1 c2 : [ic]) : [ic] :=
  (or_ir_bits c1.1  c2.1,
   (or_ir_bits c1.2.1 c2.2.1,
    or_ir_bits c1.2.2 c2.2.2)).
Definition or_bool_state (s1 s2 : [bool_state]) : [bool_state] := (s1.1 || s2.1, (s1.2.1, or_ic s1.2.2 s2.2.2)).

Definition set_masks (v : [state_type]) : [state_type] :=
  foldr (fun I v' => update_ir_mask v' I true) v all_interrupts.
Definition unset_masks (v : [state_type]) : [state_type] :=
  foldr (fun I v' => update_ir_mask v' I false) v all_interrupts.
Definition unset_masks_sans (v : [state_type]) : [state_type] :=
  foldr (fun I v' => update_ir_mask v' I false) v sans_timer.
Definition unset_tI (v : [state_type]) : [state_type] := update_ir_mask v timer_irq false.
Definition set_tI (v : [state_type]) : [state_type] := update_ir_mask v timer_irq true.
Definition masks_set (v : [state_type]) :=
  foldr (fun I b => (get_ir_mask v I) && b) true all_interrupts.

(* === 3. Reading the pool's output === *)

Definition tI_out (o : [T_out]) :=
  match o with
  | (_,(_,(_,(_,(_,x))))) => x
  end.

Definition dI_out (o : [T_out]) : [Option Bool] :=
  match o with
  | (_,(_,(_,(_,(x,_))))) => x
  end.

Definition nop_ir_out (o : [T_out]) :=
  match o with
  | (_,(_,(_,(x,(_,_))))) => x
  end.

Definition is_ir_out_done (o : [T_out]) : [Option irq] :=
  if tI_out o is Some Notify then Some timer_irq
  else if dI_out o is Some Notify then Some disk_irq
  else if nop_ir_out o is Some Notify then Some nop_irq
  else None.

Definition no_output : [T_out] := (None,(None,(None,(None,(None,None))))).

Definition parse_output (o : [T_out]) : [T_out_userview] :=
  match o with
  | (Some public,_) => Some (inl public)
  | (None,(Some prv,_)) => Some (inr prv)
  | _ => None
  end.

(* === 4. Slots and the process pool === *)

Definition T_event := Option (Sum Unit T_out).

Definition tag_in (i : [T_in]) : [T_event] := if i is Some u then Some (inl u) else None.
Definition tag_out (o : [T_out]) : [T_event] := Some (inr o).
Definition untag_in (e : [T_event]) : [T_in] := if e is Some (inl u) then Some u else None.
Definition untag_out (e : [T_event]) : [T_out] := if e is Some (inr o) then o else no_output.

Definition T_pool_in := Times state_type T_event.

Definition slot (A O : Ty) (pid : [cur_pid]) (proj : [T_out] -> [Option A]) (p : Proc A O)
  : Proc T_pool_in (Option O) :=
  map ((fun x => if x.2 is Some (inr o) then (get_cur_pid x.1 == pid, proj o) else (false, None))
         : [T_pool_in] -> [Times Bool (Option A)]) id
    (swi (pid == initial_pid)
       (maybe (map id ((fun o => (true, o)) : [O] -> [Times Bool O]) p))).

Definition no_input (o : [T_out]) : [Option Empty] := None.

Definition pool (runtime : nat)
  (p_pub : Proc Empty Unit) (p_priv : Proc Bool Bool) (p_sched : Proc Empty Bool)
  : Proc T_pool_in T_out :=
  par (slot pub_pid no_input p_pub)
  (par (slot priv_pid dI_out p_priv)
  (par (slot scheduler_pid no_input p_sched)
  (par (slot nop_pid no_input (ir_handler runtime))
  (par (slot disk_pid no_input (ir_handler runtime))
       (slot timer_pid no_input (ir_handler runtime)))))).

(* === 5. State transitions === *)

Definition set_pending (i : [T_in]) (v : [state_type]) : [state_type] :=
  update_ir_pending v (irq_of_input i) true.

Definition input_update  (e : [T_event]) (v : [state_type]) : [state_type] :=
  if e is Some (inr _) then v else set_pending (untag_in e) v.

Definition user_pid (b : bool) : [cur_pid] := if b then priv_pid else pub_pid.

Definition is_sched_out (o : [T_out]) :=
  match o with
  | (None,(None,(Some b,_))) => Some b
  | _ => None
  end.
Definition apply_scheduler_choice (o : [T_out]) (v : [state_type])  :=
  if is_sched_out o is Some b then update_cur_pid v (user_pid b) else v.

Definition ir_handler_pid (ir : [irq]) : [cur_pid] :=
  match ir with
  | timer_irq => timer_pid
  | disk_irq  => disk_pid
  | nop_irq   => nop_pid
  end.

Definition is_handler_pid (v : [state_type]) :=
    match get_cur_pid v with
    | inr 0 => true
    | inr _ => false
    | _ => true
    end.

Definition save_cur_to_prev (v : [state_type]) : [state_type] :=
  match get_cur_pid v with
  | inr 2 => update_prev_pid v true
  | inr 3 => update_prev_pid v false
  | _ => v
  end.

Definition initiate_handler (ir : [irq]) (v : [state_type]) :=
  update_ir_pending (set_masks (update_cur_pid (save_cur_to_prev v) (ir_handler_pid ir))) ir false.

Definition ir_ready (v : [state_type]) (ir : [irq]) : bool :=
  get_ir_pending v ir && ~~ get_ir_mask v ir.

Definition first_ready (v : [state_type]) : option [irq] :=
  ohead [seq ir <-  all_interrupts | (ir_ready v ir) ].

Definition initiate_scheduler  (v : [state_type]) := update_re_sched (update_cur_pid v scheduler_pid) false.

Definition initiate_prev_pid  (v : [state_type]) := update_cur_pid v (user_pid (get_prev_pid v)).

Definition initiate_next  (o : [T_out]) (v : [state_type]) : [state_type] :=
  let v := apply_scheduler_choice o v in
  if (masks_set v) then v  else
             if first_ready v is Some ir then initiate_handler ir v  else
               if is_handler_pid v then if get_re_sched v then initiate_scheduler v else initiate_prev_pid v   else
                 v .

Definition output_update  (observe_policy : [T_out] -> [state_type] -> [state_type])
  (advance_policy : [state_type] -> [state_type])
  (o : [T_out]) : [state_type] -> [state_type] :=
  initiate_next o \o (advance_policy \o observe_policy o).

Definition state_step  (observe_policy : [T_out] -> [state_type] -> [state_type])
  (advance_policy : [state_type] -> [state_type])
  (e : [T_event]) (v : [state_type]) : [state_type] :=
  if e is Some (inr o) then output_update observe_policy advance_policy o v
  else input_update e v.

(* === 6. Stateful wrapper === *)

Definition reactive_system
  (state : [state_type])
  (output_update : [T_out] -> [state_type] -> [state_type])
  (p : Proc T_pool_in T_out)
  : Proc T_in T_out :=
  @map T_in T_event T_event T_out tag_in untag_out
    (@loop T_event
       (@map T_event T_event (Times state_type T_out) T_event
          id (fun x => tag_out x.2)
          (@sta T_event T_out state_type input_update output_update state p))).

(* === 7. The generic model === *)
Definition model (runtime : nat) (init_policy : [state_type])
  (observe_policy : [T_out] -> [state_type] -> [state_type])
  (advance_policy : [state_type] -> [state_type])
  (p_pub : Proc Empty Unit)
  (p_priv : Proc Bool Bool)
  (p_sched : Proc Empty Bool) : Proc T_in T_out :=
  reactive_system init_policy (output_update observe_policy advance_policy)
    (pool runtime p_pub p_priv p_sched).

Definition userview (p : Proc T_in T_out) : Proc T_in T_out_userview :=
  map id parse_output p.

Definition out_equiv : cEquiv [T_out_userview] :=
  eqmaybe_nonbot (eqsum (public_equiv Unit) (private_equiv Bool)).

Definition public_output (o : [T_out]) : [Option Unit] := o.1.

Definition publicview (p : Proc T_in T_out) : Proc T_in (Option Unit) :=
  map id public_output p.

Definition out_equiv_publicview : cEquiv [Option Unit] := eqmaybe_nobody (public_equiv Unit).

