Require Import Class.
Require Import Bool.

Inductive fuzzy_bool : Type :=
  |True : fuzzy_bool
  |Maybe : fuzzy_bool
  |False : fuzzy_bool.

Definition or_fuzzy (a b : fuzzy_bool) : fuzzy_bool :=
  match a, b with 
  |True,_ => True
  |_, True => True
  |Maybe, _ => Maybe
  |False, _ => b
  end.

Definition and_fuzzy ( a b : fuzzy_bool) : fuzzy_bool :=  
  match a,b with
  |False, _ => False
  |_, False => False
  |True, True => True
  |_,_ => Maybe
  end.

Definition and_scal (a : fuzzy_bool) (b : bool) : bool :=
  match a,b with
  |True,true => true
  |_,_ => false
  end.

Definition changing_star (a : fuzzy_bool) : fuzzy_bool :=
  match a with
  |_ => True
  end.

Definition fuzzy_omega (a : fuzzy_bool) : bool :=
  match a with
  |True => true
  |_ => false
  end.

Lemma fuzzy_bool_and_assoc : forall a b c :fuzzy_bool, 
and_fuzzy a (and_fuzzy b c) = and_fuzzy (and_fuzzy a b) c.
Proof.
  try destruct a; try destruct b; try destruct c; auto.
Qed.

Lemma fuzzy_bool_one_right: forall a : fuzzy_bool, and_fuzzy a True = a.
Proof.
  try destruct a; auto.
 Qed.

Lemma fuzzy_bool_one_left: forall a : fuzzy_bool, and_fuzzy True a = a.
Proof.
  try destruct a; auto.
 Qed.

Lemma fuzzy_bool_or_assoc : forall a b c :fuzzy_bool, 
or_fuzzy a (or_fuzzy b c) = or_fuzzy (or_fuzzy a b) c.
Proof.
  try destruct a; try destruct b; try destruct c; auto.
Qed.

Lemma fuzzy_bool_zero_right: forall a : fuzzy_bool, or_fuzzy a False = a.
Proof.
  try destruct a; auto.
 Qed.

Lemma fuzzy_bool_zero_left: forall a : fuzzy_bool, or_fuzzy False a = a.
Proof.
  try destruct a; auto.
 Qed.

Lemma fuzzy_bool_or_comm : forall a b : fuzzy_bool, or_fuzzy a b = or_fuzzy b a.
Proof.
  try destruct a; try destruct b; auto.
Qed.

Lemma fuzzy_bool_distrib_l : forall x y z : fuzzy_bool,
  and_fuzzy (or_fuzzy x y) z = or_fuzzy (and_fuzzy x z) (and_fuzzy y z).
Proof.
  try destruct x; try destruct y; try destruct z; auto.
Qed.

Lemma fuzzy_bool_distrib_r : forall x y z : fuzzy_bool,
  and_fuzzy x (or_fuzzy y z) = or_fuzzy (and_fuzzy x y) (and_fuzzy x z).
Proof.
  try destruct x; try destruct y; try destruct z; auto.
Qed.

Lemma fuzzy_bool_and_zero_right :forall a : fuzzy_bool, and_fuzzy a False = False.
Proof.
  try destruct a; auto.
 Qed.

Lemma fuzzy_bool_and_zero_left :forall a : fuzzy_bool, and_fuzzy False a = False.
Proof.
  try destruct a; auto.
 Qed.


Ltac fuzzy_bool_rw :=
  rewrite fuzzy_bool_and_assoc ||
  rewrite fuzzy_bool_one_right ||
  rewrite fuzzy_bool_one_left ||
  rewrite fuzzy_bool_or_assoc ||
  rewrite fuzzy_bool_zero_right ||
  rewrite fuzzy_bool_zero_left ||
  rewrite fuzzy_bool_distrib_l ||
  rewrite fuzzy_bool_distrib_r ||
  rewrite fuzzy_bool_and_zero_right ||
  rewrite fuzzy_bool_and_zero_left ||
  simpl.

Ltac fuzzy_bool_simpl :=
  repeat fuzzy_bool_rw.

Instance FuzzyBoolMultMonoid : Mult_Monoid fuzzy_bool and_fuzzy True.
Proof.
 split.
  - intros x y z. fuzzy_bool_simpl. auto.
  - intros x.  fuzzy_bool_simpl. auto.
  - intros x.  fuzzy_bool_simpl. auto.
Qed.


Instance FuzzyBoolPlusMonoid : Plus_Monoid fuzzy_bool or_fuzzy False.
Proof.
 split.
  - intros x y. rewrite fuzzy_bool_or_comm. auto.
  - intros x y z. fuzzy_bool_simpl. auto.
  - intros x.  fuzzy_bool_simpl. auto.
  - intros x.  fuzzy_bool_simpl. auto.
Qed.

Instance FuzzyBoolSemiRing : SemiRing fuzzy_bool FuzzyBoolPlusMonoid FuzzyBoolMultMonoid.
Proof.
  split.
  - intros x y z. fuzzy_bool_simpl. auto.
  - intros x y z. fuzzy_bool_simpl. auto.
  - intros x. fuzzy_bool_simpl. auto.
  - intros x. fuzzy_bool_simpl. auto.
Qed.

Lemma fuzzy_sum_star : forall a b : fuzzy_bool ,
changing_star (or_fuzzy a b) = and_fuzzy (changing_star (and_fuzzy (changing_star a)  b)) (changing_star a). 
Proof.
  try destruct a; try destruct b; auto.
Qed.

Lemma fuzzy_prod_star : forall a b : fuzzy_bool,
changing_star (and_fuzzy a b) = or_fuzzy True (and_fuzzy a (and_fuzzy (changing_star (and_fuzzy b a )) b)).
Proof.
  try destruct a; try destruct b; auto.
Qed.

Instance FuzzyBoolStarSemiRing : ConwaySemiRing FuzzyBoolSemiRing changing_star.
Proof.
  split.
  intros a b. apply fuzzy_sum_star.
  intros a b. apply fuzzy_prod_star.
Qed.

Instance BoolPlusMonoid : Plus_Monoid bool orb false.
Proof.
  split.
  - intros x y. apply Bool.orb_comm.
  - intros x y z. apply Bool.orb_assoc.
  - intros x. apply Bool.orb_false_l.
  - intros x. apply Bool.orb_false_r.
Qed.

Lemma zero_scal_right : forall a : fuzzy_bool , 
  and_scal a false = false.
Proof.
  try destruct a; auto.
Qed.

Lemma zero_scal_left : forall a : bool ,
  and_scal False a = false.
Proof.
  try destruct a; auto.
Qed.

Lemma scal_distrib_left : forall (a : fuzzy_bool) (b c: bool),
and_scal a (orb b c) = orb (and_scal a b) (and_scal a c).
Proof.
try destruct a; try destruct b; try destruct c; auto.
Qed.

Lemma scal_distrib_right : forall (b c: fuzzy_bool) (a : bool),
and_scal (or_fuzzy b c) a = orb (and_scal b a) (and_scal c a).
Proof.
try destruct a; try destruct b; try destruct c; auto.
Qed.

Lemma scal_assoc : forall (a b : fuzzy_bool) (c: bool),
and_scal a (and_scal b c) = and_scal (and_fuzzy a b) c.
Proof.
try destruct a; try destruct b; try destruct c; auto.
Qed.

Lemma one_scal : forall a : bool,
and_scal True a = a.
Proof.
try destruct a; auto.
Qed.

Lemma fuzzy_omega_sum : forall a b : fuzzy_bool,
fuzzy_omega (or_fuzzy a b) =
orb (fuzzy_omega (and_fuzzy (changing_star a) b)) (and_scal (changing_star (and_fuzzy (changing_star a) b)) (fuzzy_omega a)).
Proof.
try destruct a; try destruct b; auto.
Qed.

Lemma fuzzy_omega_prod : forall a b : fuzzy_bool,
fuzzy_omega (and_fuzzy a b) =
and_scal a (fuzzy_omega(and_fuzzy b a)).
Proof.
try destruct a; try destruct b; auto.
Qed.

Instance FuzzyBoolOmegaSemiRing : OmegaSemiRing FuzzyBoolStarSemiRing BoolPlusMonoid fuzzy_omega and_scal.
Proof.
  split.
  - apply zero_scal_right.
  - apply zero_scal_left.
  - apply scal_distrib_left.
  - apply scal_distrib_right.
  - apply scal_assoc.
  - apply one_scal.
  - apply fuzzy_omega_sum.
  - apply fuzzy_omega_prod.
Qed.
  









