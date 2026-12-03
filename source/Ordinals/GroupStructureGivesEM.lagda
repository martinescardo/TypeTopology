Martin Escardo, 2 December 2026.

A group structure on the type of propositions gives excluded middle,
and so does a group structure on the type of ordinals.

For propositions, this is proved in Higgs.GroupStructureOnOmega under
the weaker assumption of a left-cancellable monoid structure, as an
application of Higgs' Involution Theorem. The proof given here is
much simpler, but uses the existence of inverses.

The common mechanism is the following. The type Ω of propositions has
an element that detects truth and an element that detects falsity,
namely ⊤ and ⊥, in the sense that

  P holds iff P ＝ ⊤, and
  ¬ (P holds) iff P ＝ ⊥.

The type of ordinals has such elements too, namely 𝟙ₒ and 𝟘ₒ, because

  P holds iff prop-ordinal P ＝ 𝟙ₒ, and
  ¬ ⟨ β ⟩ iff β ＝ 𝟘ₒ,

where the second equivalence holds for every ordinal β, since an
ordinal with empty carrier is order-isomorphic to 𝟘ₒ, and hence equal
to it.

Any left-cancellable map that takes the truth detector to the falsity
detector therefore exhibits every proposition as equivalent to a
negation. A proposition equivalent to a negation is ¬¬-stable, so
double negation elimination follows, and with it excluded middle. A
group structure provides such a map, namely left multiplication by
⊥ · ⊤⁻¹, respectively 𝟘ₒ · 𝟙ₒ⁻¹.

This argument is that of Section 3.2 of

  Auke B. Booij, Martín H. Escardó, Peter LeFanu Lumsdaine and
  Michael Shulman. Parametricity, automorphisms of the universe, and
  excluded middle. TYPES 2016 post-proceedings.
  https://arxiv.org/abs/1701.05617

which derives excluded middle from any left-cancellable endomap of
the universe that takes 𝟙 to 𝟘, adapted here to the types of
propositions and of ordinals. The step from propositions-as-negations
to excluded middle is all-props-negative-gives-EM in
UF.ClassicalLogic.

\begin{code}

{-# OPTIONS --safe --without-K #-}

module Ordinals.GroupStructureGivesEM where

open import MLTT.Spartan

open import Groups.Type
      using (Group ; Group-structure ; multiplication ; unit ;
             unit-right ; assoc ; inv ; inv-left ; left-mult-is-lc)
open import UF.ClassicalLogic
open import UF.FunExt
open import UF.SubtypeClassifier
open import UF.Subsingletons
open import UF.UA-FunExt
open import UF.Univalence

module _ (fe : Fun-Ext) (pe : propext 𝓤) where

 lc-map-taking-⊤-to-⊥-gives-EM : (f : Ω 𝓤 → Ω 𝓤)
                               → left-cancellable f
                               → f ⊤ ＝ ⊥
                               → EM 𝓤
 lc-map-taking-⊤-to-⊥-gives-EM f lc μ = all-props-negative-gives-EM fe ϕ
  where
   ϕ : (P : 𝓤 ̇ ) → is-prop P → Σ Q ꞉ 𝓤 ̇ , (P ↔ ¬ Q)
   ϕ P i = f p holds , I , II
    where
     p : Ω 𝓤
     p = (P , i)

     I : P → ¬ (f p holds)
     I h = equal-⊥-gives-fails (f p)
            (f p ＝⟨ ap f (holds-gives-equal-⊤ pe fe p h) ⟩
             f ⊤ ＝⟨ μ ⟩
             ⊥   ∎)

     II : ¬ (f p holds) → P
     II ν = equal-⊤-gives-holds p
             (lc (f p ＝⟨ fails-gives-equal-⊥ pe fe (f p) ν ⟩
                  ⊥   ＝⟨ μ ⁻¹ ⟩
                  f ⊤ ∎))

 group-structure-on-Ω-gives-EM : Group-structure (Ω 𝓤) → EM 𝓤
 group-structure-on-Ω-gives-EM gs =
  lc-map-taking-⊤-to-⊥-gives-EM (w ·_) (left-mult-is-lc G w) key
  where
   G : Group (𝓤 ⁺)
   G = Ω 𝓤 , gs

   _·_ = multiplication G

   ⊤⁻¹ w : Ω 𝓤
   ⊤⁻¹ = inv G ⊤
   w   = ⊥ · ⊤⁻¹

   key : w · ⊤ ＝ ⊥
   key = (⊥ · ⊤⁻¹) · ⊤ ＝⟨ assoc G ⊥ ⊤⁻¹ ⊤ ⟩
         ⊥ · (⊤⁻¹ · ⊤) ＝⟨ ap (⊥ ·_) (inv-left G ⊤) ⟩
         ⊥ · unit G    ＝⟨ unit-right G ⊥ ⟩
         ⊥             ∎

\end{code}

The same argument for the type of ordinals, with 𝟙ₒ and 𝟘ₒ playing
the roles of ⊤ and ⊥.

\begin{code}

module _ (ua : Univalence) where

 private
  fe : FunExt
  fe = Univalence-gives-FunExt ua

  fe' : Fun-Ext
  fe' = Univalence-gives-Fun-Ext ua

 open import Ordinals.Arithmetic fe
 open import Ordinals.OrdinalOfOrdinals ua
 open import Ordinals.Propositions ua
 open import Ordinals.Type
 open import Ordinals.Underlying

 equal-𝟘ₒ-gives-empty : (β : Ordinal 𝓤) → β ＝ 𝟘ₒ → ¬ ⟨ β ⟩
 equal-𝟘ₒ-gives-empty β q b = 𝟘-elim (transport ⟨_⟩ q b)

 empty-gives-equal-𝟘ₒ : (β : Ordinal 𝓤) → ¬ ⟨ β ⟩ → β ＝ 𝟘ₒ
 empty-gives-equal-𝟘ₒ β ν = ⊴-antisym β 𝟘ₒ
                             (to-⊴ β 𝟘ₒ (λ b → 𝟘-elim (ν b)))
                             (to-⊴ 𝟘ₒ β (λ x → 𝟘-elim x))

 lc-map-taking-𝟙ₒ-to-𝟘ₒ-gives-EM : (f : Ordinal 𝓤 → Ordinal 𝓤)
                                 → left-cancellable f
                                 → f 𝟙ₒ ＝ 𝟘ₒ
                                 → EM 𝓤
 lc-map-taking-𝟙ₒ-to-𝟘ₒ-gives-EM {𝓤} f lc μ =
  all-props-negative-gives-EM fe' ϕ
  where
   ϕ : (P : 𝓤 ̇ ) → is-prop P → Σ Q ꞉ 𝓤 ̇ , (P ↔ ¬ Q)
   ϕ P i = ⟨ f Pₒ ⟩ , I , II
    where
     Pₒ : Ordinal 𝓤
     Pₒ = prop-ordinal P i

     I : P → ¬ ⟨ f Pₒ ⟩
     I p = equal-𝟘ₒ-gives-empty (f Pₒ)
            (f Pₒ ＝⟨ ap f (holds-gives-equal-𝟙ₒ i p) ⟩
             f 𝟙ₒ ＝⟨ μ ⟩
             𝟘ₒ   ∎)

     II : ¬ ⟨ f Pₒ ⟩ → P
     II ν = transport ⟨_⟩ (q ⁻¹) ⋆
      where
       q : Pₒ ＝ 𝟙ₒ
       q = lc (f Pₒ ＝⟨ empty-gives-equal-𝟘ₒ (f Pₒ) ν ⟩
               𝟘ₒ   ＝⟨ μ ⁻¹ ⟩
               f 𝟙ₒ ∎)

 group-structure-on-ordinals-gives-EM
  : Group-structure (Ordinal 𝓤)
  → EM 𝓤
 group-structure-on-ordinals-gives-EM {𝓤} gs =
  lc-map-taking-𝟙ₒ-to-𝟘ₒ-gives-EM (w ·_) (left-mult-is-lc G w) key
  where
   G : Group (𝓤 ⁺)
   G = Ordinal 𝓤 , gs

   _·_ = multiplication G

   𝟙ₒ⁻¹ w : Ordinal 𝓤
   𝟙ₒ⁻¹ = inv G 𝟙ₒ
   w   = 𝟘ₒ · 𝟙ₒ⁻¹

   key : w · 𝟙ₒ ＝ 𝟘ₒ
   key = (𝟘ₒ · 𝟙ₒ⁻¹) · 𝟙ₒ ＝⟨ assoc G 𝟘ₒ 𝟙ₒ⁻¹ 𝟙ₒ ⟩
         𝟘ₒ · (𝟙ₒ⁻¹ · 𝟙ₒ) ＝⟨ ap (𝟘ₒ ·_) (inv-left G 𝟙ₒ) ⟩
         𝟘ₒ · unit G     ＝⟨ unit-right G 𝟘ₒ ⟩
         𝟘ₒ              ∎

\end{code}

Added 3rd December 2026. The file Groups.GroupStructureGivesEM
formulates a lemma that isolates what is needed of the type of ordinals
in the above argument, and applies it to the type of ordinals, to the
type of iterative sets and to the set truncation of the universe.
