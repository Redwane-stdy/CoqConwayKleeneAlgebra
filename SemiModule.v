(* Structures algébriques de base *)
Class Semiring := {
  K : Type;
  zero : K;
  one : K;
  add : K -> K -> K;
  mul : K -> K -> K;

  (* Propriétés du semiring *)
  add_assoc : forall a b c : K, add a (add b c) = add (add a b) c;
  add_comm : forall a b : K, add a b = add b a;
  add_zero_neutral : forall a : K, add a zero = a;
  mul_assoc : forall a b c : K, mul a (mul b c) = mul (mul a b) c;
  mul_one_neutral : forall a : K, mul a one = a;
  distrib_left : forall a b c : K, mul a (add b c) = add (mul a b) (mul a c);
  distrib_right : forall a b c : K, mul (add a b) c = add (mul a c) (mul b c);
  mul_zero_absorb : forall a : K, mul a zero = zero;
}.

(* Semimodule pour les éléments infinis *)
Class Semimodule `{Semiring} := {
  K2 : Type;
  add_omega : K2 -> K2 -> K2;
  zero_omega : K2;
  scalar_mul : K -> K2 -> K2;

  (* Propriétés du semimodule *)
  add_omega_assoc : forall x y z : K2, 
    add_omega x (add_omega y z) = add_omega (add_omega x y) z;
  add_omega_comm : forall x y : K2, 
    add_omega x y = add_omega y x;
  add_omega_zero : forall x : K2, 
    add_omega x zero_omega = x;
  scalar_mul_distrib : forall (a b : K) (x : K2),
    scalar_mul (add a b) x = add_omega (scalar_mul a x) (scalar_mul b x);
  scalar_mul_assoc : forall (a b : K) (x : K2),
    scalar_mul a (scalar_mul b x) = scalar_mul (mul a b) x;
  scalar_mul_one : forall x : K2,
    scalar_mul one x = x;
}.

(* Conway semiring avec étoile de Kleene *)
Class ConwaySemiring `{Semiring} := {
  kleene_star : K -> K;

  (* Axiomes de Conway *)
  star_unfoldr : forall a : K, kleene_star a = add one (mul a (kleene_star a));
  star_induct : forall a b : K, 
    add b (mul a b) = b -> mul (kleene_star a) b = b;
}.

(* ω-Conway semiring avec opérations infinies *)
Class OmegaConwaySemiring `{Semiring} `{Semimodule} `{ConwaySemiring} := {
  omega_power : K -> K2;

  (* Axiomes ω-Conway 
  sum_omega : forall a b : K,
    omega_power (add a b) = 
   

  product_omega : forall a b : K,
    o
  omega_fixpoint : forall a : K,
    omega_power a = scalar_mul a (omega_power a); *)
}.