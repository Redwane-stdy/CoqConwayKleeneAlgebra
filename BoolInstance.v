Require Import Bool.
Require Import Class.



Fixpoint bool_star (x : bool) : bool :=
  match x with
  | false => true
  | true => true   
  end.

Fixpoint bool_omega (x : bool) : bool :=
  match x with
  | false => false
  | true => true
  end.

Instance BoolMultMonoid : Mult_Monoid bool andb true.
Proof.
 split.
  - intros x y z. apply Bool.andb_assoc.
  - intros x. apply Bool.andb_true_l.
  - intros x. apply Bool.andb_true_r.
Qed.

Instance BoolPlusMonoid : Plus_Monoid bool orb false.
Proof.
  split.
  - intros x y. apply Bool.orb_comm.
  - intros x y z. apply Bool.orb_assoc.
  - intros x. apply Bool.orb_false_l.
  - intros x. apply Bool.orb_false_r.
Qed.

Lemma andb_orb_distribute_l : forall x y z : bool,
  andb x (orb y z) = orb (andb x y) (andb x z).
Proof.
  intros x y z.
  destruct x, y, z; simpl; try reflexivity.
Qed.

Lemma andb_orb_distribute_r : forall x y z : bool,
  andb (orb x y) z = orb (andb x z) (andb y z).
Proof.
  intros x y z.
  destruct x, y, z; simpl; try reflexivity.
Qed.

Instance BoolSemiRing : SemiRing bool BoolPlusMonoid BoolMultMonoid.
Proof.
  split.
  - intros x y z. apply andb_orb_distribute_l.
  - intros x y z. apply andb_orb_distribute_r.
  - intros x. apply Bool.andb_false_l.
  - intros x. apply Bool.andb_false_r.
Qed.

Instance BoolStarSemiRing : ConwaySemiRing BoolSemiRing bool_star.
Proof.
  split.
  - intros x. simpl. destruct x. destruct b. reflexivity. reflexivity.
 destruct b. reflexivity. reflexivity.  (* Proof of star_unroll *)
  - intros x. simpl. destruct x.  destruct b. reflexivity. reflexivity.
 destruct b. reflexivity. reflexivity. (* Proof of star_absorb *)
Qed.


Instance BoolOmegaSemiRing : OmegaSemiRing BoolStarSemiRing BoolPlusMonoid bool_omega andb.
Proof.
  split.
  - intros x. apply Bool.andb_false_r.
  - intros x. apply Bool.andb_false_l.
  - intros x y z. apply andb_orb_distribute_l.
  - intros x y z. apply andb_orb_distribute_r.
  - intros x y z. apply Bool.andb_assoc.
  - intros x. apply Bool.andb_true_l.
  - intros a b. destruct a. destruct b. reflexivity. reflexivity.
    destruct b. reflexivity. reflexivity.
  - intros a b. destruct a. destruct b. reflexivity. reflexivity.
    destruct b. reflexivity. reflexivity.
Qed.


  
    




