(* Définition du semi-anneau étoilé de Conway *)
Record ConwayStarSemiAnneau : Type := {
  K : Type;
  zero : K;
  un : K;
  add : K -> K -> K;
  mult : K -> K -> K;
  star : K -> K;

  (* Propriétés du semi-anneau *)
  add_assoc : forall a b c : K, add a (add b c) = add (add a b) c;
  add_comm : forall a b : K, add a b = add b a;
  add_zero_neutre_g : forall a : K, add zero a = a;
(* Ajout de cette opération pour les preuves ^^^*)
  add_zero_neutre_d : forall a : K, add a zero = a;
  mult_assoc : forall a b c : K, mult a (mult b c) = mult (mult a b) c;
  mult_un_neutre_g : forall a : K, mult un a = a;
  mult_un_neutre_d : forall a : K, mult a un = a;
  distributivite_gauche : forall a b c : K, mult a (add b c) = add (mult a b) (mult a c);
  distributivite_droite : forall a b c : K, mult (add a b) c = add (mult a c) (mult b c);
  mult_zero_absorbant_g : forall a : K, mult zero a = zero;
  mult_zero_absorbant_d : forall a : K, mult a zero = zero;


  sum_star : forall a b : K, mult (star (mult (star a) b)) (star a) = star (add a b);
  product_star : forall a b : K, add un (mult a (mult (star (mult b a)) b)) = star (mult a b);
}.

Declare Scope ConwayStarSemiAnneau.

Section ConwayStarSemiAnneau_Notations.
  Variable S : ConwayStarSemiAnneau.
  Notation K := (K S).
  Notation "x ⊕ y" := (add S x y) (at level 50).
  Notation "x ⊗ y" := (mult S x y) (at level 40).
  Notation "0" := (zero S).
  Notation "1" := (un S).
  Notation "x *" := (star S x) (at level 30).

  (* Preuve que 1 ⊗ a = a *)
  Lemma mult_un_gauche : forall a : K, 1 ⊗ a = a.
  Proof.
    intro a.
    exact (mult_un_neutre_g S a).
  Qed.

  (* Preuve que a ⊕ 0 = a *)
  Lemma add_zero_droite : forall a : K, a ⊕ 0 = a.
  Proof.
    intro a.
    exact (add_zero_neutre_d S a). 
  Qed.

  (* Preuve principale *)
  Lemma example : forall a : K, 1 ⊗ a = a ⊕ 0.
  Proof.
    intro a.
    rewrite mult_un_gauche. (* 1 ⊗ a = a *)
    rewrite add_comm.        (* a ⊕ 0 = 0 ⊕ a *)
    rewrite add_zero_neutre_g. (* 0 ⊕ a = a *)
    reflexivity.
  Qed.


Lemma conway_plus_star : forall a : K, 1 ⊕ (a ⊗ a*) = a*.
  Proof.
  intro a.

  specialize (product_star S a 1) as H.
 
  rewrite mult_un_neutre_d in H.  
  rewrite mult_un_neutre_g in H.  
  rewrite mult_un_neutre_d in H.
  exact H.
Qed.

End ConwayStarSemiAnneau_Notations.
