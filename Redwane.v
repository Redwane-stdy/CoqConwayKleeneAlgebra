(**

Redwane:
Liste de questions TRES IMPORTANTE pour la fin du projet, qui n'ont pas encore de r\u00e9ponse satisfaisante dans ma tete.

Qu'est ce qu'un Automate ?
Qu'est ce qu'un Langage ?
Qu'est ce qu'un Expression r\u00e9guli\u00e8re ?
A quoi servent toutes ces notions en pratique, en th\u00e9orie ?
Quels sont les liens entre toutes ces notions ?

Quel est le but de notre projet Cassiop\u00e9 ?

C'est quoi COQ ?

On commence par cr\u00e9er un Semi-Anneau pour d\u00e9finir certaines op\u00e9rations sur les langages. 
Le Semi est une structure abstraite avec deux op\u00e9rations ?

Quelles sont les diff\u00e9rences entre la structure d'Anneau et celle de Semi-Anneau ?
Et pourquoi utilise-t-on les Semi-Anneaux pour travailler avec les expressions r\u00e9guli\u00e8res et la th\u00e9orie des automates ?

Comme expliquer dans notre entretien avec Sven, au d\u00e9part nous allons \u00e9tuider les propri\u00e9t\u00e9s du Semi-Anneau sur un cas 
tr\u00e8s simple : ({true, false}, or, and, false, true)

Attention il ne faut pas confondre les Semi-Anneaux avec les Semi-Anneaux d'ensemble d'apr\u00e8s Wikip\u00e9dia. Mais quelle
est la diff\u00e9rence entre les deux. 


Et comme premi\u00e8re exercice, vous pouvez d\u00e9j\u00e0 faire la preuve que
a*=1+aa* est aussi satisfait. (C'est la deuxi\u00e8me r\u00e8gle avec b=1.)

Puis, on peut parler d'une structure concr\u00e8te comme cela :
({true, false}, or, and, *, false, true)
avec e* = true.

Dites-moi s'il manque qc. Et tenez-moi au courant si c'est dur et si 
vous trouvez un demi-anneau dans la biblioth\u00e8que de Coq. **)

Inductive mot_a : Type :=
   | mot_vide
   | a
   | astar
   | cons (a : mot_a) (b : mot_a). 

Definition mot := (cons a astar).

Notation "a*" := astar.

Notation "a:a" := (cons a a).
 

(**  Un truc que j'ai vu en vif sur internet

Record SemiRing : Type := mkSemiRing {    
    K: Type;
    ident : K;
    compare : K -> K -> bool;
    (* you might need the property that:
    forall x y, compare x y = true -> x = y
     *)
    op1 : K -> K -> K;
    op2 : K -> K -> K
    (* and all the laws of semiring... *)
}.
**)


Record SemiAnneau : Type := {
  K : Type;
  zero : K;
  un : K;
  addition : K -> K -> K;
  multiplication : K -> K -> K;

  (* Propri\u00e9t\u00e9s *)
  addition_assoc : forall a b c : K, addition a (addition b c) = addition (addition a b) c;
  addition_comm : forall a b : K, addition a b = addition b a;
  addition_zero_neutre : forall a : K, addition a zero = a;
  multiplication_assoc : forall a b c : K, multiplication a (multiplication b c) = multiplication (multiplication a b) c;
  multiplication_un_neutre : forall a : K, multiplication a un = a;
  distributivite_gauche : forall a b c : K, multiplication a (addition b c) = addition (multiplication a b) (multiplication a c);
  distributivite_droite : forall a b c : K, multiplication (addition a b) c = addition (multiplication a c) (multiplication b c);
  multiplication_zero_absorbant : forall a : K, multiplication a zero = zero
}.


(**preuve que a* = 1 + aa*  

a* permet de r\u00e9p\u00e9ter a z\u00e9ro ou plusieurs fois

Comment lire 1 + aa* ? ->  1 repr\u00e9sente le langage qui contient uniquement le mot vide (true dans notre exemple)

L'\u00e9galite signifie que l\u2019ensemble de tous les mots form\u00e9s avec a, y compris le mot vide, 
est \u00e9gal \u00e0 l\u2019union du mot vide et de tous les mots qui commencent par a.

Mais cette d\u00e9nifition de a* ne vaut que pour les bool\u00e9ens.
Si on veut travailler avec des langages r\u00e9guliers, on doit le d\u00e9finir d'une autre mani\u00e8re.

Si on veut travailler avec des langages r\u00e9guliers, il faut travailler avec des ensembles de mots au lieu de bool\u00e9ans.

**)

Require Import Bool.


Lemma kleene_star_bool : forall a : bool, 
  (orb true (andb a true)) = true.
Proof.
  intros a.
  simpl.
  reflexivity.
Qed.

Definition semiAnneauBooleen : SemiAnneau := {|
  K := bool;
  zero := false;
  un := true;
  addition := orb;
  multiplication := andb;

  addition_assoc := orb_assoc;
  addition_comm := orb_comm;
  addition_zero_neutre := orb_false_r;
  multiplication_assoc := andb_assoc;
  multiplication_un_neutre := andb_true_r;
  distributivite_gauche := andb_orb_distrib_r;
  distributivite_droite := andb_orb_distrib_l;
  multiplication_zero_absorbant := andb_false_r
|}.








