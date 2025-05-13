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


(* Multiplication des éléments de nat_union_inf *)
Fixpoint mult_nat_union_inf (x y : nat_union_inf) : nat_union_inf :=
  match x, y with
  | Fini n, Fini m => Fini (mult n  m)          (* Multiplication des entiers naturels *)
  | Fini 0, _ => Fini 0                     (* 0 * anything = 0 *)
  | _, Fini 0 => Fini 0                     (* anything * 0 = 0 *)
  | _, _ => Infini                          (* Si l'un des deux est Infini, le résultat est Infini *)
  end.

Fixpoint natinf_star (x : nat_union_inf) : nat_union_inf :=
  match x with
  | Fini 0 => Fini 1
  | _ => Infini
  end.

Fixpoint natinf_omega (x : nat_union_inf) : nat_union_inf :=
  match x with
  |Fini 0 => Fini 0
  |Fini 1 => Fini 1
  |_ => Infini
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

Lemma zero_mult_right : forall n : nat, mult n 0 = 0.
  Proof.
    induction n as [|n' IHn'].
    - reflexivity.
    - simpl. rewrite IHn'. reflexivity.
Qed.

Lemma plusone : forall n m : nat, mult (S n) m = plus m (mult n m).
Proof.
  intros n m.  
  simpl. reflexivity.
Qed.

Lemma nat_inf_mult_assoc : forall x y z : nat_union_inf,
mult_nat_union_inf x (mult_nat_union_inf y z) = mult_nat_union_inf (mult_nat_union_inf x y) z.
Proof.
  intros n m p.
  induction n. induction m. induction p.
  induction n. induction n0. induction n1.
  - simpl. reflexivity.
  - simpl. reflexivity.
  - simpl. reflexivity.
  - induction n0. induction n1. 
    + cbn. rewrite zero_mult_right. reflexivity.
    + cbn. rewrite zero_mult_right. reflexivity.
    + change (mult_nat_union_inf (Fini (S n)) (Fini (S n0)))
      with (Fini (mult (S n) (S n0))). simpl.
      rewrite mult_plus_distr_r. rewrite nat_plus_assoc.
      rewrite <- plusone. rewrite <- plusone. rewrite plusone.
      rewrite nat_mult_assoc. reflexivity.
  - destruct n0. destruct n.
    + simpl. reflexivity. 
    + change (mult_nat_union_inf (Fini (S n)) (Fini 0)) with (Fini (mult (S n) 0)).
    rewrite zero_mult_right. simpl. rewrite zero_mult_right. reflexivity.
    + destruct n.  simpl. reflexivity.
      reflexivity.
  - destruct n. induction p. destruct n. reflexivity.
    simpl. reflexivity.
    simpl. reflexivity.
    induction p. destruct n0. simpl. rewrite zero_mult_right. reflexivity.
    simpl. reflexivity.
    simpl. reflexivity.
  - destruct m. destruct n. induction p. destruct n. reflexivity.
    simpl. reflexivity.
    simpl. reflexivity.
    induction p. destruct n0. simpl. rewrite zero_mult_right. reflexivity.
    simpl. reflexivity.
    simpl. reflexivity.
    induction p. destruct n. simpl. reflexivity.
    simpl. reflexivity.
    simpl. reflexivity.
Qed.    


Instance NatinfMultMonoid : Mult_Monoid nat_union_inf mult_nat_union_inf (Fini 1).
Proof.
  split.
  apply nat_inf_mult_assoc.
  apply nat_inf_one_left.
  apply nat_inf_one_right.
Qed.




Lemma nat_inf_mult_plus_distrib_r : forall n m p : nat_union_inf,
mult_nat_union_inf (plus_nat_union_inf n m) p =
plus_nat_union_inf (mult_nat_union_inf n p) (mult_nat_union_inf m p).
Proof.
  induction n. induction m. induction p.
  - change (plus_nat_union_inf (Fini n) (Fini n0)) with (Fini (plus n n0)).
    destruct n1. destruct n. destruct n0. reflexivity.
    reflexivity. destruct n0. rewrite nat_inf_zero_right. rewrite nat_zero_right. reflexivity.
    simpl. rewrite zero_mult_right. destruct n. destruct n0. reflexivity. simpl. rewrite zero_mult_right. reflexivity.
    simpl. rewrite zero_mult_right. simpl. rewrite zero_mult_right. reflexivity.
    destruct n. destruct n0. reflexivity. reflexivity. destruct n0. simpl. rewrite nat_zero_right. rewrite nat_zero_right. reflexivity.
    simpl. rewrite mult_plus_distr_r. rewrite nat_plus_assoc. rewrite plusone. simpl. reflexivity.
  - destruct n. destruct n0. reflexivity. reflexivity.
    destruct n0. reflexivity. reflexivity.
  - induction p. destruct n. destruct n0. reflexivity. reflexivity.
    destruct n0. simpl. rewrite nat_zero_right. rewrite zero_mult_right. reflexivity.
    reflexivity. destruct n. reflexivity. reflexivity.
  - induction m. induction p. destruct n. destruct n0.
    reflexivity. reflexivity. destruct n0. simpl. rewrite zero_mult_right. reflexivity.
    reflexivity. destruct n. reflexivity. reflexivity.
    induction p. destruct n. reflexivity. reflexivity. reflexivity.
Qed.

Lemma mult_plus_distr_l : forall n m p : nat,
  mult p (plus n  m) = plus (mult p  n) (mult p m ).
Proof. intros a b c.
  induction c as [| c' IHc'].
  - simpl. reflexivity.
  - simpl. rewrite IHc'. rewrite <- nat_plus_assoc. rewrite (nat_plus_comm b (plus (mult c' a) (mult c' b))).
   rewrite nat_plus_assoc. rewrite (nat_plus_comm b (mult c' b)). rewrite nat_plus_assoc.
rewrite nat_plus_assoc. reflexivity.
Qed.

Lemma mult_succ_r : forall n m : nat,
  mult n (S m) = plus  (mult n  m)  n.
Proof.
  intros n m.
  induction n as [| n' IHn'].
  - simpl. reflexivity.
  - simpl. rewrite IHn'. rewrite nat_plus_assoc. rewrite plus_n_Sm. reflexivity.
Qed.

Lemma nat_inf_mult_plus_distrib_l : forall n m p : nat_union_inf,
mult_nat_union_inf p (plus_nat_union_inf n m) =
plus_nat_union_inf (mult_nat_union_inf p n) (mult_nat_union_inf p m).
Proof.
  induction n. induction m. induction p.
  - change (plus_nat_union_inf (Fini n) (Fini n0)) with (Fini (plus n n0)).
    destruct n1. destruct n. destruct n0. reflexivity.
    reflexivity. destruct n0. rewrite nat_inf_zero_right. rewrite nat_zero_right. reflexivity.
    simpl. reflexivity. destruct n. destruct n0. rewrite nat_zero_right. simpl. rewrite zero_mult_right. reflexivity. simpl. rewrite zero_mult_right. reflexivity.
    simpl. rewrite <- plusone. rewrite  plus_n_Sm. rewrite plus_n_Sm. rewrite mult_plus_distr_l. rewrite <- plus_n_Sm. simpl. rewrite <- nat_plus_assoc.
    rewrite (nat_plus_comm n0 (mult n1 n0)). rewrite (nat_plus_comm n0 (plus (mult n1 n) (mult n1 (S n0)))).  rewrite nat_plus_assoc.
    rewrite nat_plus_assoc. rewrite nat_plus_assoc. f_equal. f_equal. rewrite mult_succ_r. rewrite mult_succ_r.
    rewrite (nat_plus_comm (mult n1 n0) n1). rewrite nat_plus_assoc. rewrite nat_plus_assoc. reflexivity.
  - destruct n. destruct n0. reflexivity. reflexivity.
    destruct n0. reflexivity. reflexivity.
  - induction p. destruct n. destruct n0. reflexivity. reflexivity.
    destruct n0. simpl. reflexivity.
    reflexivity. destruct n. reflexivity. reflexivity.
  - induction m. induction p. destruct n. destruct n0.
    reflexivity. reflexivity. destruct n0. simpl. reflexivity.
    reflexivity. destruct n. reflexivity. reflexivity.
    induction p. destruct n. reflexivity. reflexivity. reflexivity.
Qed.

Lemma zero_mult_left : forall n : nat, mult 0 n = 0.
  Proof.
    reflexivity.
Qed.

Lemma nat_inf_zero_mult_left : forall n : nat_union_inf,
mult_nat_union_inf (Fini 0) n = Fini 0.
Proof.
  destruct n. unfold mult_nat_union_inf. simpl. reflexivity.
  simpl. reflexivity.
Qed.

Lemma nat_inf_zero_mult_right : forall n : nat_union_inf,
mult_nat_union_inf n (Fini 0) = Fini 0.
Proof.
  destruct n. destruct n. unfold mult_nat_union_inf. reflexivity.
  unfold mult_nat_union_inf. rewrite zero_mult_right. reflexivity.
  reflexivity.
Qed. 


Instance NatinfSemiRing : SemiRing nat_union_inf NatinfPlusMonoid NatinfMultMonoid.
Proof.
   split.
    - intros n m p. apply nat_inf_mult_plus_distrib_l.
    - intros n m p. apply nat_inf_mult_plus_distrib_r.
    - intros n. apply nat_inf_zero_mult_left.
    - intros n. apply nat_inf_zero_mult_right.
Qed.

Lemma nat_inf_sum_star : forall a b : nat_union_inf,
natinf_star (plus_nat_union_inf a b) = mult_nat_union_inf (natinf_star (mult_nat_union_inf (natinf_star a)  b)) (natinf_star a).
Proof.
  intros n m.
  destruct n.
  - destruct m.
    + destruct n0.
       * destruct n. simpl. reflexivity. simpl. reflexivity.
       * destruct n. reflexivity. simpl. reflexivity.
    + destruct n. reflexivity. reflexivity.
  - destruct m.
    + destruct n. reflexivity. reflexivity. 
    + reflexivity.
Qed.

Lemma nat_inf_prod_star : forall a b : nat_union_inf,
natinf_star (mult_nat_union_inf a b) = plus_nat_union_inf (Fini 1) (mult_nat_union_inf a (mult_nat_union_inf (natinf_star (mult_nat_union_inf b a )) b)).
Proof.
  intros n m.
  destruct n.
  - destruct m.
    + destruct n0.
       * destruct n. simpl. reflexivity.  simpl. rewrite zero_mult_right. 
         change (mult_nat_union_inf (Fini 1) (Fini 0)) with (Fini 0). simpl. reflexivity.
       * destruct n. simpl. rewrite zero_mult_right. reflexivity. simpl. reflexivity.
    + destruct n. reflexivity. reflexivity.
  - destruct m.
    + destruct n. reflexivity. reflexivity. 
    + reflexivity.
Qed.


Instance NatinfStarSemiRing : ConwaySemiRing NatinfSemiRing natinf_star.
Proof.
  split.
  intros n m. apply nat_inf_sum_star.
  intros n m. apply nat_inf_prod_star.
Qed.

Lemma nat_inf_omega_sum : forall  a b : nat_union_inf,
natinf_omega (plus_nat_union_inf a b) =
plus_nat_union_inf (natinf_omega (mult_nat_union_inf (natinf_star a) b)) (mult_nat_union_inf (natinf_star (mult_nat_union_inf (natinf_star a) b)) (natinf_omega a)).
Proof.
  intros n m.
  destruct n.
  - destruct m.
    + destruct n0.
       * { destruct n.
            - reflexivity.
            - destruct n.
                + simpl. reflexivity.
                + simpl. reflexivity.
          }
       * { destruct n.
            - destruct n0.
                + reflexivity.
                + reflexivity.
            - destruct n.
                + simpl. reflexivity.
                + simpl. reflexivity.
          }
    + destruct n.
        * reflexivity.
        * reflexivity.
  - destruct m.
    + destruct n. reflexivity. reflexivity. 
    + reflexivity.
Qed.

Lemma nat_inf_omega_product : forall  a b : nat_union_inf,
natinf_omega (mult_nat_union_inf a b) =
mult_nat_union_inf a (natinf_omega(mult_nat_union_inf b a)).
Proof.
  intros n m.
  destruct n.
  - destruct m.
    + destruct n0.
       * { destruct n.
            - reflexivity.
            - destruct n.
                + simpl. reflexivity.
                + simpl. rewrite zero_mult_right. reflexivity.
          }
       * { destruct n.
            - destruct n0.
                + reflexivity.
                + simpl. rewrite zero_mult_right. reflexivity.
            - destruct n.
                + simpl. destruct n0.
                      * rewrite nat_zero_right. rewrite nat_one_right. simpl. reflexivity.
                      * simpl. reflexivity.
                + destruct n0.  
                      *  simpl. reflexivity.
                      *  simpl. reflexivity.
          }
    + destruct n.
        * reflexivity.
        * reflexivity.
  - destruct m.
    + destruct n. reflexivity. reflexivity. 
    + reflexivity.
Qed.



Instance NatinfOmegaSemiRing : OmegaSemiRing NatinfStarSemiRing NatinfPlusMonoid natinf_omega mult_nat_union_inf.
Proof.
  split.
  intros n. apply nat_inf_zero_mult_right.
  intros n. apply nat_inf_zero_mult_left.
  intros n m p. apply nat_inf_mult_plus_distrib_l.
  intros n m p. apply nat_inf_mult_plus_distrib_r.
  intros n m p. apply nat_inf_mult_assoc.
  intros n. apply nat_inf_one_left.
  intros n m. apply nat_inf_omega_sum.
  intros n m. apply nat_inf_omega_product.
Qed.



   















 