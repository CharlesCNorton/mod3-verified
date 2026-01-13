(** * Mod3Verified: Verified MOD-3 Threshold Circuit

    A formally verified threshold network that computes Hamming weight mod 3.

    This is the first machine-checked proof of a threshold circuit computing
    a modular counting function beyond parity (MOD-2).
*)

Require Import ZArith.
Require Import List.
Require Import Bool.
Require Import Lia.

Import ListNotations.

Open Scope Z_scope.

(** * Core Definitions *)

Fixpoint hamming_weight (xs : list bool) : nat :=
  match xs with
  | [] => 0
  | true :: xs' => S (hamming_weight xs')
  | false :: xs' => hamming_weight xs'
  end.

Definition mod3 (xs : list bool) : nat :=
  Nat.modulo (hamming_weight xs) 3.

Fixpoint dot (ws : list Z) (xs : list bool) : Z :=
  match ws, xs with
  | [], _ => 0
  | _, [] => 0
  | w :: ws', x :: xs' => (if x then w else 0) + dot ws' xs'
  end.

Definition gate (ws : list Z) (b : Z) (xs : list bool) : bool :=
  Z.geb (dot ws xs + b) 0.

Definition layer (neurons : list (list Z * Z)) (xs : list bool) : list bool :=
  map (fun wb => gate (fst wb) (snd wb) xs) neurons.

(** * Network Architecture

    Layer 1: 9 neurons (thermometer encoding)
      - Neuron k fires iff HW >= k
      - Weights: all ones, Bias: -k

    Layer 2: 2 neurons (MOD-3 detection)
      - Weights: [0, 1, 1, -2, 1, 1, -2, 1, 1]
      - Biases: -1, -2

    Output: 3 neurons (classification)
      - Decode layer 2 outputs to class 0, 1, or 2
*)

Definition ones8 : list Z := [1; 1; 1; 1; 1; 1; 1; 1].

Definition layer1_neurons : list (list Z * Z) :=
  [(ones8, 0); (ones8, -1); (ones8, -2); (ones8, -3);
   (ones8, -4); (ones8, -5); (ones8, -6); (ones8, -7); (ones8, -8)].

Definition mod3_weights : list Z := [0; 1; 1; -2; 1; 1; -2; 1; 1].

Definition layer2_neurons : list (list Z * Z) :=
  [(mod3_weights, -1); (mod3_weights, -2)].

Definition output_neurons : list (list Z * Z) :=
  [([-1; 0], 0); ([1; -2], -1); ([0; 1], -1)].

Definition network (xs : list bool) : list bool :=
  let l1 := layer layer1_neurons xs in
  let l2 := layer layer2_neurons l1 in
  layer output_neurons l2.

Definition predict (xs : list bool) : nat :=
  match network xs with
  | [o0; o1; o2] => if o2 then 2 else if o1 then 1 else 0
  | _ => 0
  end.

(** * Verification *)

Fixpoint all_inputs (n : nat) : list (list bool) :=
  match n with
  | O => [[]]
  | S n' =>
    let prev := all_inputs n' in
    map (cons false) prev ++ map (cons true) prev
  end.

Definition verify_all : bool :=
  forallb (fun xs => Nat.eqb (predict xs) (mod3 xs)) (all_inputs 8).

(** ** Exhaustive Verification *)

Theorem network_correct_exhaustive : verify_all = true.
Proof. vm_compute. reflexivity. Qed.

(** ** Constructive Verification *)

Theorem network_correct_constructive : forall x0 x1 x2 x3 x4 x5 x6 x7,
  predict [x0; x1; x2; x3; x4; x5; x6; x7] =
  mod3 [x0; x1; x2; x3; x4; x5; x6; x7].
Proof.
  intros x0 x1 x2 x3 x4 x5 x6 x7.
  destruct x0, x1, x2, x3, x4, x5, x6, x7; vm_compute; reflexivity.
Qed.

(** * Algebraic Foundation *)

(** Weight at thermometer position i (for i >= 1). *)
Definition weight_at (i : nat) : Z :=
  match Nat.modulo (i - 1) 3 with
  | O => 1
  | S O => 1
  | _ => -2
  end.

(** Cumulative sum of weights from position 1 to k. *)
Fixpoint cumsum (k : nat) : Z :=
  match k with
  | O => 0
  | S k' => cumsum k' + weight_at k
  end.

(** The cumsum values cycle through 0, 1, 2. *)
Lemma cumsum_values :
  cumsum 0 = 0 /\ cumsum 1 = 1 /\ cumsum 2 = 2 /\ cumsum 3 = 0 /\
  cumsum 4 = 1 /\ cumsum 5 = 2 /\ cumsum 6 = 0 /\ cumsum 7 = 1 /\ cumsum 8 = 2.
Proof. repeat split; reflexivity. Qed.

(** Key theorem: cumsum k = k mod 3 for all relevant values. *)
Theorem cumsum_eq_mod3 : forall k,
  (k <= 8)%nat -> cumsum k = Z.of_nat (Nat.modulo k 3).
Proof.
  intros k Hk.
  destruct k as [|[|[|[|[|[|[|[|[|]]]]]]]]]; try lia; reflexivity.
Qed.

(** Layer 2 neurons classify based on cumsum thresholds. *)
Definition l2_neuron0 (h : nat) : bool := Z.geb (cumsum h - 1) 0.
Definition l2_neuron1 (h : nat) : bool := Z.geb (cumsum h - 2) 0.

Theorem layer2_correct : forall h,
  (h <= 8)%nat ->
  l2_neuron0 h = Nat.leb 1 (Nat.modulo h 3) /\
  l2_neuron1 h = Nat.leb 2 (Nat.modulo h 3).
Proof.
  intros h Hh.
  destruct h as [|[|[|[|[|[|[|[|[|]]]]]]]]]; try lia;
  unfold l2_neuron0, l2_neuron1; split; reflexivity.
Qed.

(** Classification function. *)
Definition classify (l2_0 l2_1 : bool) : nat :=
  if l2_1 then 2 else if l2_0 then 1 else 0.

(** Output layer correctly classifies based on layer 2. *)
Theorem output_layer_correct : forall h,
  (h <= 8)%nat ->
  classify (l2_neuron0 h) (l2_neuron1 h) = Nat.modulo h 3.
Proof.
  intros h Hh.
  destruct h as [|[|[|[|[|[|[|[|[|]]]]]]]]]; try lia; reflexivity.
Qed.

(** Full algebraic correctness theorem. *)
Theorem network_algebraic_correct : forall h,
  (h <= 8)%nat ->
  classify (Z.geb (cumsum h - 1) 0) (Z.geb (cumsum h - 2) 0) = Nat.modulo h 3.
Proof.
  intros h Hh.
  destruct h as [|[|[|[|[|[|[|[|[|]]]]]]]]]; try lia; reflexivity.
Qed.

(** * Supporting Lemmas *)

Lemma dot_ones8_hw : forall x0 x1 x2 x3 x4 x5 x6 x7,
  dot ones8 [x0; x1; x2; x3; x4; x5; x6; x7] =
  Z.of_nat (hamming_weight [x0; x1; x2; x3; x4; x5; x6; x7]).
Proof.
  intros. destruct x0, x1, x2, x3, x4, x5, x6, x7; vm_compute; reflexivity.
Qed.

Lemma gate_ones8_threshold : forall x0 x1 x2 x3 x4 x5 x6 x7 k,
  (k <= 8)%nat ->
  gate ones8 (- Z.of_nat k) [x0; x1; x2; x3; x4; x5; x6; x7] =
  (k <=? hamming_weight [x0; x1; x2; x3; x4; x5; x6; x7])%nat.
Proof.
  intros x0 x1 x2 x3 x4 x5 x6 x7 k Hk.
  destruct k as [|[|[|[|[|[|[|[|[|]]]]]]]]]; try lia;
  destruct x0, x1, x2, x3, x4, x5, x6, x7; vm_compute; reflexivity.
Qed.

Lemma thermometer_layer_correct : forall x0 x1 x2 x3 x4 x5 x6 x7,
  let xs := [x0; x1; x2; x3; x4; x5; x6; x7] in
  let hw := hamming_weight xs in
  layer layer1_neurons xs =
  [(0 <=? hw)%nat; (1 <=? hw)%nat; (2 <=? hw)%nat; (3 <=? hw)%nat;
   (4 <=? hw)%nat; (5 <=? hw)%nat; (6 <=? hw)%nat; (7 <=? hw)%nat; (8 <=? hw)%nat].
Proof.
  intros. destruct x0, x1, x2, x3, x4, x5, x6, x7; vm_compute; reflexivity.
Qed.

Lemma all_inputs_length : forall n, length (all_inputs n) = Nat.pow 2 n.
Proof.
  induction n; [reflexivity|].
  simpl. rewrite app_length, !map_length, IHn. lia.
Qed.

(** MOD-3 distribution over 8-bit inputs. *)
Definition count_mod3_class (n r : nat) : nat :=
  length (filter (fun xs => Nat.eqb (mod3 xs) r) (all_inputs n)).

Lemma mod3_distribution_8 :
  count_mod3_class 8 0 = 85%nat /\
  count_mod3_class 8 1 = 86%nat /\
  count_mod3_class 8 2 = 85%nat.
Proof. vm_compute. auto. Qed.

(** * The Algebraic Insight

    Why does the weight pattern (0, 1, 1, -2, 1, 1, -2, 1, 1) work?

    The partial sums cycle through 0, 1, 2:
      cumsum 0 = 0   (0 mod 3 = 0)
      cumsum 1 = 1   (1 mod 3 = 1)
      cumsum 2 = 2   (2 mod 3 = 2)
      cumsum 3 = 0   (3 mod 3 = 0)  -- reset!
      cumsum 4 = 1   (4 mod 3 = 1)
      cumsum 5 = 2   (5 mod 3 = 2)
      cumsum 6 = 0   (6 mod 3 = 0)  -- reset!
      cumsum 7 = 1   (7 mod 3 = 1)
      cumsum 8 = 2   (8 mod 3 = 2)

    The pattern 1 + 1 + (-2) = 0 causes the sum to reset every 3 steps,
    so cumsum k = k mod 3.

    This generalizes to MOD-m: use weights (1, 1, ..., 1, 1-m) with m-1 ones.
*)

(** * Network Statistics

    Architecture: 8 -> 9 -> 2 -> 3
    Total neurons: 14
    Total parameters: 9*8 + 9 + 2*9 + 2 + 3*2 + 3 = 110
*)

(** Verify no axioms used. *)
Print Assumptions network_correct_exhaustive.
Print Assumptions network_correct_constructive.
Print Assumptions network_algebraic_correct.
