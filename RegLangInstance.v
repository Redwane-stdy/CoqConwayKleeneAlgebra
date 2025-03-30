Require Import Class.

Instance BoolMultMonoid : Mult_Monoid bool andb true.
Proof.
 split.
  - intros x y z. apply Bool.andb_assoc.
  - intros x. apply Bool.andb_true_l.
  - intros x. apply Bool.andb_true_r.
Qed.