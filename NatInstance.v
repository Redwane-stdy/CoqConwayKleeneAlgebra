Require Import Class.

(* DEFINITIONS *)

Inductive nat_union_inf : Type :=
  | Fini : nat -> nat_union_inf
  | Infini : nat_union_inf.

(* Addition des éléments de nat_union_inf *)
Fixpoint plus_nat_union_inf (a b : nat_union_inf) : nat_union_inf :=
  match a, b with
  | Fini n, Fini m => Fini (plus n m)          (* Addition des entiers naturels *)
  | _, _ => Infini                          (* Si l'un des deux est Infini *)
  end.

Fixpoint mult_nat (x y : nat) : nat :=
  match x with
  | 0 => 0                          (* 0 * y = 0 *)
  | 1 => y                          (* 1 * y = y *)
  | S x' => y + mult_nat x' y       (* x * y = y + (x-1) * y *)
  end.

(* Multiplication des éléments de nat_union_inf *)
Fixpoint mult_nat_union_inf (x y : nat_union_inf) : nat_union_inf :=
  match x, y with
  | Fini n, Fini m => Fini (mult n  m)          (* Multiplication des entiers naturels *)
  | Fini 0, _ => Fini 0                     (* 0 * anything = 0 *)
  | _, Fini 0 => Fini 0                     (* anything * 0 = 0 *)
  | _, _ => Infini                          (* Si l'un des deux est Infini, le résultat est Infini *)
  end.

(* PLUS MONOID *)
  
Lemma nat_zero_right : forall a : nat, plus a 0 = a.
Proof.
  intros n.
induction n as [| n' IHn'].
- reflexivity.
- simpl. rewrite IHn'. reflexivity.
Qed.

Lemma nat_inf_zero_right : forall a : nat_union_inf, plus_nat_union_inf a (Fini 0) = a.
Proof.
  intros n.
  induction n.
  induction n as [| n' IHn'].
  - reflexivity.
  - cbn. rewrite nat_zero_right. reflexivity.
  - cbn. reflexivity.
Qed.

Lemma nat_inf_zero_left : forall a : nat_union_inf, plus_nat_union_inf (Fini 0) a = a.
Proof.
  intros n.
  induction n.
  induction n as [| n' IHn'].
  - reflexivity.
  - cbn. reflexivity.
  - cbn. reflexivity.
Qed.

Lemma plus_n_Sm : forall n m : nat, S (plus n m) = plus n (S m).
Proof.
  intros n m.
  induction n as [|n' IHn'].
  -simpl. reflexivity.
  -simpl. rewrite -> IHn'. reflexivity.
Qed.

Lemma nat_plus_comm : forall n m : nat, plus n m = plus m n.
Proof.
  intros n m.
  induction n as [|n' IHn'].
  -simpl. rewrite nat_zero_right. reflexivity.
  -simpl. rewrite <- plus_n_Sm. simpl. rewrite -> IHn'. reflexivity.
Qed.

Lemma nat_plus_assoc : forall n m p : nat,
  plus n  (plus m  p) = plus (plus n  m)  p.
Proof.
  intros n m p.
  induction n as [|n' IHn'].
  -simpl. reflexivity.
  -simpl. rewrite -> IHn'. reflexivity. 
Qed.

Lemma nat_inf_plus_assoc : forall n m p : nat_union_inf,
plus_nat_union_inf n  (plus_nat_union_inf m  p) = plus_nat_union_inf (plus_nat_union_inf n  m)  p.
Proof.
intros x y z. 
    induction x.
    destruct y.
    destruct z. 
    cbn. rewrite nat_plus_assoc. reflexivity.
    reflexivity.
    reflexivity.
    reflexivity.
Qed.

Lemma nat_inf_plus_comm : forall n m : nat_union_inf,
 plus_nat_union_inf n m = plus_nat_union_inf m n.
Proof.
intros n y. induction n. 
  destruct y. cbn. rewrite nat_plus_comm. reflexivity.
  cbn. reflexivity.
  cbn. destruct y. reflexivity. reflexivity.
Qed.

Instance NatinfPlusMonoid : Plus_Monoid nat_union_inf plus_nat_union_inf (Fini 0).
Proof.
  split.
  - intros n y. apply nat_inf_plus_comm.
  - intros x y z. apply nat_inf_plus_assoc.
  - intros x. apply nat_inf_zero_left.
  - intros x. apply nat_inf_zero_right.
Qed.

(*mult monoid*)

Lemma remove_S : forall n m: nat,
  n = m -> S n = S m.
Proof.
  intros n m H.
  inversion H.
  reflexivity.
Qed.

Lemma nat_one_left : forall x : nat, mult 1 x = x.
Proof. intros n.
  induction n as [|n' IHn'].
  - reflexivity.
  - simpl. rewrite nat_zero_right. reflexivity.
Qed.

Lemma nat_inf_one_left : forall x : nat_union_inf, mult_nat_union_inf (Fini 1) x = x.
Proof. intros n.
induction n.
  - unfold mult_nat_union_inf. rewrite nat_one_left. reflexivity.
  - reflexivity. 
Qed. 

Lemma nat_one_right : forall x : nat, mult x 1 = x.
Proof. intros n.
induction n as [|n' IHn'].
  - reflexivity.
  - simpl. apply remove_S . rewrite IHn'. reflexivity.
Qed.

Lemma nat_inf_one_right : forall x : nat_union_inf, mult_nat_union_inf x (Fini 1) = x.
Proof. intros n.
induction n.
  - destruct n. reflexivity.
    unfold mult_nat_union_inf. rewrite nat_one_right. reflexivity.
  - reflexivity.
Qed. 

Lemma mult_plus_distr_r : forall n m p : nat,
  mult (plus n  m)  p = plus (mult n  p) (mult m  p).
Proof. intros a b c.
  induction a as [| a' IHa'].
  - simpl. reflexivity.
  - simpl. rewrite IHa'. rewrite nat_plus_assoc. reflexivity.
Qed.

Lemma nat_mult_assoc : forall x y z : nat, mult x (mult y z) = mult (mult x y) z.
Proof. intros n m p.
  induction n as [|n' IHn']. 
  - reflexivity.
  - cbn. rewrite IHn'. rewrite mult_plus_distr_r. reflexivity.
Qed.

Lemma nat_inf_mult_assoc : forall x y z : nat_union_inf,
mult_nat_union_inf x (mult_nat_union_inf y z) = mult_nat_union_inf (mult_nat_union_inf x y) z.
Proof.



Instance NatinfMultMonoid : Mult_Monoid nat_union_inf mult_nat_union_inf (Fini 1)..
Proof
  split.














