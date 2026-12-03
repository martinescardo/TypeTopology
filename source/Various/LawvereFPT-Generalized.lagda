Martin Escardo, 24-25 June 2026.

Modified 3rd December 2026 to use type equivalence, rather than
retracts, in the application to universes.

This file answers a question posed in Various.LawvereFPT by myself on
12th October 2018, specifically in the module generalized-Coquand,
regarding whether a certain diagonalization construction could be
replaced by a second application of Lawvere's fixed point theorem.

The answer is that no, not directly. However, we can generalize
Lawvere's FPT as follows. In the above file, we defined

  lfix : {A : 𝓤 ̇ } {X : 𝓥 ̇ }
       → (A → (A → X))
       → ((A → X) → A)
       → (X → X) → X
  lfix r s f = r (s (λ a → f (r a a))) (s (λ a → f (r a a)))

and then proved various fixed point properties, including

  lfix-is-fixed-point : {A : 𝓤 ̇ } {X : 𝓥 ̇ }
                        (r : A → (A → X))
                      → (s : (A → X) → A)
                      → s is-section·-of r
                      → (f : X → X) → lfix r s f ＝ f (lfix r s f)
and

  LFPT : {A : 𝓤 ̇ } {X : 𝓥 ̇ } (φ : A → (A → X))
       → is-surjection φ
       → (f : X → X) → ∃ x ꞉ X , x ＝ f x

Here we generalize both, by replacing the identity type former _＝_ by
any binary relation _≈_ whatsoever, and by replacing the notions of
section and of surjection accordingly.

We apply the former to get a simplified version of the module
generalized-Coquand, whose conclusions include

  Lemma₄    : ¬ (Σ U ꞉ 𝓤 ̇ , retract 𝓤 ̇ of U)
  corollary : ∀ 𝓤 → ¬ (retract 𝓤 ⁺ ̇ of (𝓤 ̇ ))
  Theorem   : ¬ (Σ U ꞉ 𝓤 ̇ , 𝓤 ̇ ≃ U)
  Corollary : ¬ (𝓤 ⁺ ̇ ≃ 𝓤 ̇ )

At the moment we don't have any application of the second
generalization.

We work in a Martin-Löf type theory with no HoTT/UF axioms other than
propositional truncation, which isn't needed for the main theorem, but
only for the second version of the fixed point theorem.

James E Hanson came up with essentially the second generalization on 11
May 2026, before us, called (⋆⋆) in his post https://mathoverflow.net/a/511183

  (⋆⋆) For any f:A×A→B, g:B→B, and binary relation R⊆B², if there is an
       a such that g(f(x,x)) R f(a,x) for all x∈A, then g(f(a,a)) R f(a,a).

Communicated by him to me on 26th June after I publicly distributed this file:
https://mathstodon.xyz/deck/@jameshanson/116816664171797522

Added 3rd December 2026. Sridhar Ramesh already had the second
generalization in 2023, as Corollary 4.14, called "Relatedly-Fixed
Point Theorem", of his PhD dissertation "Introspective Theories and
Geminal Categories", https://escholarship.org/uc/item/3mn0c475 , which
is mentioned in another answer to the same mathoverflow question.
End of addition.

\begin{code}

{-# OPTIONS --safe --without-K #-}

module Various.LawvereFPT-Generalized where

open import MLTT.Spartan
open import Various.LawvereFPT

\end{code}

We now develop the first generalization, where the assumptions are
given in two nested anonymous submodules.

\begin{code}

module _ {𝓤 𝓥 𝓦 : Universe}
         (A      : 𝓤 ̇ )
         (X      : 𝓥 ̇ )
         (_≈_    : X → X → 𝓦 ̇ )
       where

  private
   𝓕 : 𝓤 ⊔ 𝓥 ̇
   𝓕 = (A → X) → (A → X)

\end{code}

We define (double) pointwise relationship as follows.

\begin{code}

   _≈̇_ : 𝓕 → 𝓕 → 𝓤 ⊔ 𝓥 ⊔ 𝓦 ̇
   ϕ ≈̇ ψ = (g : A → X) (a : A) → ϕ g a ≈ ψ g a

  module _ (r  : A → (A → X))
           (s  : (A → X) → A)
           (rs : (r ∘ s) ≈̇ id)
         where

\end{code}

Notice that the proof of the following is the same as the original
proof of the particular case lfix-is-fixed-point, with _＝_ replaced
by _≈_.

\begin{code}

   lfix-is-relational-fixed-point : (f : X → X)
                                  → lfix r s f ≈ f (lfix r s f)
   lfix-is-relational-fixed-point f = e
    where
     g : A → X
     g a = f (r a a)

     e : lfix r s f ≈ f (lfix r s f)
     e = rs g (s g)

   relational-LFPT : (f : X → X) → Σ x ꞉ X , x ≈ f x
   relational-LFPT f = lfix r s f , lfix-is-relational-fixed-point f

\end{code}

The above generalizes the original theorem in the strong sense that
its proof is definitionally equal when _≈_ is taken to be the identity
type:

\begin{code}

private

 open retract-version

 sanity-check : {A  : 𝓤 ̇ } {X  : 𝓥 ̇ }
              → lfix-is-fixed-point ＝ lfix-is-relational-fixed-point A X _＝_
 sanity-check = by-construction

\end{code}

For the module generalized-Coquand-streamlined below, we use the
following particular case, where B ≈ C is taken to be the type B ≃ C
of equivalences.

\begin{code}

open import UF.Equiv

LFPT-with-equivalence
 : {A : 𝓤 ̇ }
   (r : A → (A → 𝓥 ̇ ))
   (s : (A → 𝓥 ̇ ) → A)
 → ((g : A → 𝓥 ̇ ) (a : A) → r (s g) a ≃ g a)
 → (f : 𝓥 ̇ → 𝓥 ̇ ) → Σ B ꞉ 𝓥 ̇ , B ≃ f B
LFPT-with-equivalence {𝓤} {𝓥} {A}
 = relational-LFPT A (𝓥 ̇ ) _≃_

\end{code}

We now develop the second generalization. In order to have the
existential quantifier available, we need to assume the existence of
propositional truncations.

\begin{code}

open import UF.PropTrunc

module _ (pt : propositional-truncations-exist) where

 open PropositionalTruncation pt

 module _ {𝓤 𝓥 𝓦 : Universe}
          (A      : 𝓤 ̇ )
          (X      : 𝓥 ̇ )
          (_≈_    : X → X → 𝓦 ̇ )
        where

\end{code}

We define (single) pointwise relationship as follows.

\begin{code}

  private
   _≈̇_ : (A → X) → (A → X) → 𝓤 ⊔ 𝓦 ̇
   ϕ ≈̇ ψ = (a : A) → ϕ a ≈ ψ a

  module _ (φ : A → (A → X))
           (s : (g : A → X) → ∃ a ꞉ A , φ a ≈̇ g)
         where

   relational-surjection-LFPT : (f : X → X) → ∃ x ꞉ X , x ≈ f x
   relational-surjection-LFPT f = II
    where
     g : A → X
     g a = f (φ a a)

     I : (Σ a ꞉ A , φ a ≈̇ g) → Σ x ꞉ X , x ≈ f x
     I (a , q) = φ a a , q a

     II : ∃ x ꞉ X , x ≈ f x
     II = ∥∥-functor I (s g)

\end{code}

Again, the proof is literally the same as the original one with the
identity type _＝_ in place of the arbitrary relation _≈_.

As discussed above, we don't yet have any application of the second
generalization.

We conclude with an application of the first, which was its original
motivation. The argument assumes W types in our type theory.

\begin{code}

module generalized-Coquand-streamlined where

 open import UF.EquivalenceExamples
 open import UF.Retracts
 open import W.Type

\end{code}

We begin by showing that certain assumptions are together impossible,
by using two applications of the fixed point theorem, where the first
one is the generalization and the second one is the original (to show
that no type is logically equivalent to its own negation). We use the
same names as in the module generalized-Coquand for the conclusions,
which start from Lemma₂.

\begin{code}

 Lemma₂ : (U : 𝓤 ̇ ) (R : U → 𝓤 ̇ ) (S : 𝓤 ̇ → U)
        → ¬ ((X : 𝓤 ̇ ) → R (S X) ≃ X)
 Lemma₂ {𝓤} U R S ρ = III
  where
   A : 𝓤 ̇
   A = W U R

\end{code}

Thus, an element of the type A is of the form

  ssup u φ

with u : U and φ : R u → A.

\begin{code}

   r : A → (A → 𝓤 ̇ )
   r (ssup u φ) = fiber φ

\end{code}

Notice that, by definition, fiber φ a = Σ x ꞉ R u , φ x ＝ a.

For g : A → 𝓤, we have that the type Σ a ꞉ A , g a (abbreviated Σ g)
lives in 𝓤, and hence we can apply S to get a point of the type U. We
have the equivalence ρ (Σ g) : R (S (Σ g)) ≃ Σ g, and so
post-composition with the first projection gives a function
R (S (Σ g)) → A.

\begin{code}

   s : (A → 𝓤 ̇ ) → A
   s g = ssup (S (Σ g)) (pr₁ ∘ ⌜ ρ (Σ g) ⌝)

   rs : (g : A → 𝓤 ̇ ) (a : A) → r (s g) a ≃ g a
   rs g a =
    r (s g) a                    ≃⟨by-definition⟩
    fiber (pr₁ ∘ ⌜ ρ (Σ g) ⌝) a  ≃⟨ i ⟩
    fiber pr₁ a                  ≃⟨ ii ⟩
    g a                          ■
     where
      i  = precomposition-with-equiv-does-not-change-fibers (ρ (Σ g)) pr₁ a
      ii = pr₁-fiber-equiv a

   I : Σ B ꞉ 𝓤 ̇ , B ≃ ¬ B
   I = LFPT-with-equivalence r s rs ¬_

   II : ¬ (Σ B ꞉ 𝓤 ̇ , B ≃ ¬ B)
   II (B , e) = not-equivalent-to-own-negation'' (⌜ e ⌝ , ⌜ e ⌝⁻¹)

   III : 𝟘
   III = II I

 Lemma₃ : (U : 𝓤 ̇ ) (R : U → 𝓤 ̇ ) (S : 𝓤 ̇ → U)
        → ¬ ((X : 𝓤 ̇ ) → R (S X) ＝ X)
 Lemma₃ U R S p = Lemma₂ U R S (λ X → idtoeq (R (S X)) X (p X))

 Lemma₄ : ¬ (Σ U ꞉ 𝓤 ̇ , retract 𝓤 ̇ of U)
 Lemma₄ (U , R , S , RS) = Lemma₃ U R S RS

 corollary : ∀ 𝓤 → ¬ (retract (𝓤 ⁺ ̇ ) of (𝓤 ̇ ))
 corollary 𝓤 ρ = Lemma₄ ((𝓤 ̇ ) , ρ)

 Theorem : ¬ (Σ U ꞉ 𝓤 ̇ , 𝓤 ̇ ≃ U)
 Theorem (U , e) = Lemma₄ (U , ≃-gives-◁ e)

 Corollary : ¬ (𝓤 ⁺ ̇ ≃ 𝓤 ̇ )
 Corollary {𝓤} e = Theorem ((𝓤 ̇ ) , e)

\end{code}

A variation of this argument was used originally by Coquand to show
that type theory with a judgment Type:Type is inconsistent [1]. This
corresponds to the above theorem, which says that no type in a
universe is equivalent to the universe. We originally developed this
modification on 12 October 2018 in the file Various.LawvereFPT.

  [1] Thierry Coquand, The paradox of trees in type theory
      BIT Numerical Mathematics, March 1992, Volume 32, Issue 1, pp 10–14
      https://pdfs.semanticscholar.org/f2f3/30b27f1d7ca99c2550f96581a4400c209ef8.pdf
