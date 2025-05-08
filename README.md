# Projet_COQ

Ce projet Coq a pour objectif de formaliser différentes structures algébriques fondamentales en informatique théorique, notamment les **semi-anneaux**, les **algèbres de Conway** et leurs extensions **oméga**. Ces structures sont utilisées dans des domaines tels que :

- les **expressions régulières**,
- la **théorie des automates**,
- la **vérification de programmes** (invariants de boucles, propriétés infinies).

# Contenu des fichiers
- Class.v
Définitions principales des classes. 
Sert de base abstraite pour le reste du projet.

- BoolInstance.v
Instanciation concrète des structures algébriques pour le type booléen (bool). 
Contient les preuves que bool avec andb et orb forme un semi-anneau.

- lemme.v
Contient des lemmes et preuves génériques sur les structures définies dans Class.v. Permet de démontrer des propriétés valables pour tout semi-anneau ou semi-anneau de Conway.

- SemiModule.v
Définitions et exemples autour des semi-modules (modules sur un semi-anneau), si applicable.

- RegLangInstance.v
Exemples d'instances pour des langages réguliers ou autres structures spécifiques.

- Brouillon.v
Fichier de brouillon pour essais, définitions temporaires ou tests.

# Travaux réalisés

-   Définition complète des structures algébriques de base dans Class.v :
-   Définition des opérations fondamentales (+, ×, *, ⋅, ^ω) à l’aide de classes Coq (monoid_addition, monoid_multiplication, etc.).
-   Construction modulaire des structures algébriques classiques :
-   Plus_Monoid et Mult_Monoid (axiomes des monoïdes : associativité, neutres, commutativité pour l’addition).
-   SemiRing : inclut la distributivité et les annulations par zéro.
-   ConwaySemiRing : ajoute l’étoile de Kleene (x*) avec ses axiomes (sum_star, prod_star), utilisés pour formaliser les expressions régulières.
-   OmegaSemiRing : étend encore avec l’opérateur ω (itération infinie) et des axiomes comme omega_fixpoint, omega_sum, omega_product.
-   Ajout de lemmes génériques (star_unfold, star_parenthesis, omega_fixpoint) qui facilitent les futures démonstrations dans les instances concrètes.
-   Choix d’un encodage par classes (Class) plutôt que des Record pour bénéficier d’une grande flexibilité et réutilisabilité dans les preuves et instances.
-   Mise en place d’une syntaxe personnalisée claire et intuitive :
-   Notations définies pour les opérations : x + y, x × y, x*, x ⋅ y, x ^ω, regroupées dans un scope M_scope pour plus de lisibilité.
-   Base formelle solide pour les prochaines extensions :
-   Le fichier Class.v sert de fondation abstraite sur laquelle reposent toutes les instances concrètes.


# Prochaines étapes
0. Ajouter les axiomes manquant pour le SemiModule.

1. Implémenter l'instance ℕ∪{inf}.

2. Preuves des lemmes ajoutés.

3. Vérifier a^ω = (aa)^ω.

4. Recherche sur des instances utile pour les automates comme les matrices. 


# Auteurs
Groupe 29 : Alexandre SIRET et Redwane AIT BRAHIM

# Compiler le projet
to make the project after cloning run :

make

if make is not working or bugging run:

make clean

coq_makefile -f _CoqProject -o Makefile

make

