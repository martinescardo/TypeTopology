Martin Escardo, 3 December 2026.

A group structure on any of the following types gives excluded middle:

 * the type of ordinals,
 * the type of iterative sets,
 * the set truncation of the universe.

The three types are large sets, in the sense that they live in the
universe 𝓤⁺ and have no copy in the universe 𝓤.

The case of ordinals was first proved in the file
Ordinals.GroupStructureGivesEM. Here we formulate a lemma that isolates
what is needed of the type of ordinals, and then apply it to the three
types. As in that file, the argument is adapted from Section 3.2 of

  Auke B. Booij, Martín H. Escardó, Peter LeFanu Lumsdaine and
  Michael Shulman. Parametricity, automorphisms of the universe, and
  excluded middle. TYPES 2016 post-proceedings.
  https://arxiv.org/abs/1701.05617

\begin{code}

{-# OPTIONS --safe --without-K #-}

open import MLTT.Spartan
open import UF.Univalence

module Groups.GroupStructureGivesEM (ua : Univalence) where

open import Groups.Type
      using (Group ; Group-structure ; multiplication ; unit ;
             unit-right ; assoc ; inv ; inv-left ; left-mult-is-lc)
open import UF.ClassicalLogic
open import UF.FunExt
open import UF.NotNotStablePropositions
open import UF.Sets
open import UF.Subsingletons
open import UF.Subsingletons-FunExt
open import UF.Subsingletons-Properties
open import UF.UA-FunExt

private
 fe' : FunExt
 fe' = Univalence-gives-FunExt ua

 fe : Fun-Ext
 fe = Univalence-gives-Fun-Ext ua

 pe : Prop-Ext
 pe = Univalence-gives-Prop-Ext ua

\end{code}

We consider a type X with points x₀ and x₁ such that

 * the equation x ＝ x₀ is ¬¬-stable for every x : X, and
 * every proposition P is logically equivalent to the equation
   ι P ＝ x₁, for a given function ι from propositions to X.

\begin{code}

module _ {X : 𝓥 ̇ }
         (x₀ x₁ : X)
         (x₀-stable : (x : X) → ¬¬-stable (x ＝ x₀))
         (ι : (P : 𝓤 ̇ ) → is-prop P → X)
         (ι-property : (P : 𝓤 ̇ ) (i : is-prop P) → P ↔ (ι P i ＝ x₁))
       where

 lc-map-gives-EM : (f : X → X)
                 → left-cancellable f
                 → f x₁ ＝ x₀
                 → EM 𝓤
 lc-map-gives-EM f lc e = DNE-gives-EM fe III
  where
   module _ (P : 𝓤 ̇ ) (i : is-prop P) where

    I : P → f (ι P i) ＝ x₀
    I p = f (ι P i) ＝⟨ ap f (lr-implication (ι-property P i) p) ⟩
          f x₁      ＝⟨ e ⟩
          x₀        ∎

    II : f (ι P i) ＝ x₀ → P
    II d = rl-implication (ι-property P i)
            (lc (f (ι P i) ＝⟨ d ⟩
                 x₀        ＝⟨ e ⁻¹ ⟩
                 f x₁      ∎))

   III : DNE 𝓤
   III P i = ¬¬-stable-↔ (II P i , I P i) (x₀-stable (f (ι P i)))

 group-structure-gives-EM : Group-structure X → EM 𝓤
 group-structure-gives-EM gs = lc-map-gives-EM (w ·_) (left-mult-is-lc G w) I
  where
   G : Group 𝓥
   G = X , gs

   _·_ = multiplication G

   x₁⁻¹ w : X
   x₁⁻¹ = inv G x₁
   w    = x₀ · x₁⁻¹

   I : w · x₁ ＝ x₀
   I = (x₀ · x₁⁻¹) · x₁ ＝⟨ assoc G x₀ x₁⁻¹ x₁ ⟩
       x₀ · (x₁⁻¹ · x₁) ＝⟨ ap (x₀ ·_) (inv-left G x₁) ⟩
       x₀ · unit G      ＝⟨ unit-right G x₀ ⟩
       x₀               ∎

\end{code}

The type of ordinals, with x₀ = 𝟘ₒ and x₁ = 𝟙ₒ, where a proposition is
regarded as an ordinal with the empty order.

\begin{code}

module _ {𝓤 : Universe} where

 open import Ordinals.Arithmetic fe'
 open import Ordinals.GroupStructureGivesEM
       using (empty-gives-equal-𝟘ₒ ; equal-𝟘ₒ-gives-empty)
 open import Ordinals.Propositions ua
 open import Ordinals.Type
 open import Ordinals.Underlying

 group-structure-on-ordinals-gives-EM : Group-structure (Ordinal 𝓤) → EM 𝓤
 group-structure-on-ordinals-gives-EM =
  group-structure-gives-EM 𝟘ₒ 𝟙ₒ I prop-ordinal II
   where
    I : (α : Ordinal 𝓤) → ¬¬-stable (α ＝ 𝟘ₒ)
    I α ϕ = empty-gives-equal-𝟘ₒ ua α
             (λ a → ϕ (λ e → equal-𝟘ₒ-gives-empty ua α e a))

    II : (P : 𝓤 ̇ ) (i : is-prop P) → P ↔ (prop-ordinal P i ＝ 𝟙ₒ)
    II P i = holds-gives-equal-𝟙ₒ i ,
             (λ e → transport ⟨_⟩ (e ⁻¹) ⋆)

\end{code}

The type of iterative sets, with x₀ = 𝟘ⱽ, the empty set, and x₁ = 𝟙ⱽ,
the set whose only element is the empty set. A proposition P is
regarded as the iterative set with root P all of whose subtrees are the
empty set.

\begin{code}

module _ {𝓤 : Universe} where

 open import Iterative.Multisets-Addendum ua 𝓤
 open import Iterative.Sets ua 𝓤
 open import Iterative.Sets-Addendum ua 𝓤
 open import UF.Embeddings
 open import W.Type

 prop-iset : (P : 𝓤 ̇ ) → is-prop P → 𝕍
 prop-iset P i = 𝕍-ssup P
                  (λ _ → 𝟘ⱽ)
                  (maps-of-props-into-sets-are-embeddings (λ _ → 𝟘ⱽ) i 𝕍-is-set)

 empty-gives-equal-𝟘ⱽ : (A : 𝕍) → ¬ (𝕍-root A) → A ＝ 𝟘ⱽ
 empty-gives-equal-𝟘ⱽ (ssup X φ , i) ν =
  to-𝕍-＝
   (empty-types-are-＝-𝟘 pe ν , dfunext fe (λ x → 𝟘-elim (ν x)))
   i
   𝟘ᴹ-is-iset

 equal-𝟘ⱽ-gives-empty : (A : 𝕍) → A ＝ 𝟘ⱽ → ¬ (𝕍-root A)
 equal-𝟘ⱽ-gives-empty A e x = 𝟘-elim (transport 𝕍-root e x)

 group-structure-on-𝕍-gives-EM : Group-structure 𝕍 → EM 𝓤
 group-structure-on-𝕍-gives-EM =
  group-structure-gives-EM 𝟘ⱽ 𝟙ⱽ I prop-iset II
   where
    I : (A : 𝕍) → ¬¬-stable (A ＝ 𝟘ⱽ)
    I A ϕ = empty-gives-equal-𝟘ⱽ A
             (λ x → ϕ (λ e → equal-𝟘ⱽ-gives-empty A e x))

    II : (P : 𝓤 ̇ ) (i : is-prop P) → P ↔ (prop-iset P i ＝ 𝟙ⱽ)
    II P i = (λ p → to-𝕍-＝ (holds-gives-equal-𝟙 pe P i p , refl) _ _) ,
             (λ e → transport 𝕍-root (e ⁻¹) ⋆)

\end{code}

The set truncation of the universe, with x₀ = ∣ 𝟘 ∣ and x₁ = ∣ 𝟙 ∣. We
use the fact that a proposition-valued function on the universe factors
through the set truncation, because the type of propositions is a set.
We apply this to emptiness and to contractibility.

\begin{code}

open import UF.Truncations

module _ (te : general-truncations-exist fe) {𝓤 : Universe} where

 open general-truncations-exist te
 open import Notation.Decimal
 open import UF.SubtypeClassifier
 open import UF.SubtypeClassifier-Properties
 open import UF.TruncatedTypes fe
 open import UF.TruncationLevels

 private
  ∥𝓤∥₀ : 𝓤 ⁺ ̇
  ∥𝓤∥₀ = ∥ 𝓤 ̇ ∥[ 0 ]

  ∣_∣₀ : 𝓤 ̇ → ∥𝓤∥₀
  ∣ X ∣₀ = ∣ X ∣[ 0 ]



  sets-are-0-truncated : {Y : 𝓥 ̇ } → is-set Y → Y is 0 truncated
  sets-are-0-truncated Y-is-set x y = is-prop-implies-is-prop' Y-is-set

 set-truncation-reflects-properties
  : (A : 𝓤 ̇ → Ω 𝓤) {X Y : 𝓤 ̇ }
  → ∣ X ∣₀ ＝ ∣ Y ∣₀
  → A Y holds
  → A X holds
 set-truncation-reflects-properties A {X} {Y} e = transport _holds (II ⁻¹)
  where
   I : Ω 𝓤 is 0 truncated
   I = sets-are-0-truncated (Ω-is-set fe pe)

   A' : ∥𝓤∥₀ → Ω 𝓤
   A' = ∥∥ₙ-rec I A

   II : A X ＝ A Y
   II = A X       ＝⟨ (∥∥ₙ-rec-comp I A X)⁻¹ ⟩
        A' ∣ X ∣₀ ＝⟨ ap A' e ⟩
        A' ∣ Y ∣₀ ＝⟨ ∥∥ₙ-rec-comp I A Y ⟩
        A Y       ∎

 group-structure-on-set-truncation-of-universe-gives-EM
  : Group-structure ∥𝓤∥₀
  → EM 𝓤
 group-structure-on-set-truncation-of-universe-gives-EM =
  group-structure-gives-EM ∣ 𝟘 ∣₀ ∣ 𝟙 ∣₀ II (λ P _ → ∣ P ∣₀) III
   where
    I : (X : 𝓤 ̇ ) → ∣ X ∣₀ ＝ ∣ 𝟘 ∣₀ → ¬ X
    I X e x = 𝟘-elim
               (set-truncation-reflects-properties
                 (λ X → (X → 𝟘 {𝓤}) , Π-is-prop fe (λ _ → 𝟘-is-prop))
                 e
                 id
                 x)

    II : (t : ∥𝓤∥₀) → ¬¬-stable (t ＝ ∣ 𝟘 ∣₀)
    II = ∥∥ₙ-ind
          (λ t → sets-are-0-truncated
                  (props-are-sets (Π-is-prop fe (λ _ → 0-trunc-is-set))))
          (λ X ϕ → ap ∣_∣₀ (empty-types-are-＝-𝟘 pe (λ x → ϕ (λ e → I X e x))))

    III : (P : 𝓤 ̇ ) (i : is-prop P) → P ↔ (∣ P ∣₀ ＝ ∣ 𝟙 ∣₀)
    III P i = (λ p → ap ∣_∣₀ (holds-gives-equal-𝟙 pe P i p)) ,
              (λ e → center
                      (set-truncation-reflects-properties
                        (λ X → is-singleton X , being-singleton-is-prop fe)
                        e
                        𝟙-is-singleton))

\end{code}
