Require Import Class.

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
  | Fini n, Fini m => Fini (mult_nat n  m)          (* Multiplication des entiers naturels *)
  | Fini 0, _ => Fini 0                     (* 0 * anything = 0 *)
  | _, Fini 0 => Fini 0                     (* anything * 0 = 0 *)
  | _, _ => Infini                          (* Si l'un des deux est Infini, le résultat est Infini *)
  end.


  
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
  -simpl. rewrite -> IHn'. reflexivity. Qed.

Lemma nat_plus_comm : forall n m : nat, plus n m = plus m n.
Proof.
  intros n m.
  induction n as [|n' IHn'].
  -simpl. rewrite nat_zero_right. reflexivity.
  -simpl. rewrite <- plus_n_Sm. simpl. rewrite -> IHn'. reflexivity. Qed.

Lemma nat_plus_assoc : forall n m p : nat,
  plus n  (plus m  p) = plus (plus n  m)  p.
Proof.
  intros n m p.
  induction n as [|n' IHn'].
  -simpl. reflexivity.
  -simpl. rewrite -> IHn'. reflexivity. Qed.

Lemma nat_fini_plus_assoc : forall n m p : nat,
    plus_nat_union_inf (Fini n)  (plus_nat_union_inf (Fini m) (Fini p)) = plus_nat_union_inf (plus_nat_union_inf (Fini n) (Fini m)) (Fini p).

Instance NatPlusMonoid : Plus_Monoid nat_union_inf plus_nat_union_inf (Fini 0).
Proof.
  split.
  
  - intros n y. induction n. 
  destruct y. cbn. rewrite nat_plus_comm. reflexivity.
  cbn. reflexivity.
  cbn. destruct y. reflexivity. reflexivity.

  - intros x y z. 
    induction x.
    simpl. destruct y.
    destruct z. rewrite nat_plus_assoc. reflexivity. Qed.
  - intros x. apply Bool.orb_false_l.
  - intros x. apply Bool.orb_false_r.
Qed.












