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
open import UF.Embeddings
open import UF.FunExt
open import UF.NotNotStablePropositions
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

 equal-𝟘ₒ-is-¬¬-stable : (α : Ordinal 𝓤) → ¬¬-stable (α ＝ 𝟘ₒ)
 equal-𝟘ₒ-is-¬¬-stable α ϕ = empty-gives-equal-𝟘ₒ ua α
                              (λ a → ϕ (λ e → equal-𝟘ₒ-gives-empty ua α e a))

 prop-ordinal-equal-𝟙ₒ : (P : 𝓤 ̇ ) (i : is-prop P)
                       → P ↔ (prop-ordinal P i ＝ 𝟙ₒ)
 prop-ordinal-equal-𝟙ₒ P i = holds-gives-equal-𝟙ₒ i ,
                             (λ e → transport ⟨_⟩ (e ⁻¹) ⋆)

 group-structure-on-ordinals-gives-EM : Group-structure (Ordinal 𝓤) → EM 𝓤
 group-structure-on-ordinals-gives-EM =
  group-structure-gives-EM 𝟘ₒ 𝟙ₒ equal-𝟘ₒ-is-¬¬-stable prop-ordinal
   prop-ordinal-equal-𝟙ₒ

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
 open import UF.TruncatedTypes fe
 open import UF.TruncationLevels

 private
  ∥𝓤∥₀ : 𝓤 ⁺ ̇
  ∥𝓤∥₀ = ∥ 𝓤 ̇ ∥[ 0 ]

  ∣_∣₀ : 𝓤 ̇ → ∥𝓤∥₀
  ∣ X ∣₀ = ∣ X ∣[ 0 ]

 group-structure-on-set-truncation-of-universe-gives-EM
  : Group-structure ∥𝓤∥₀
  → EM 𝓤
 group-structure-on-set-truncation-of-universe-gives-EM =
  group-structure-gives-EM ∣ 𝟘 ∣₀ ∣ 𝟙 ∣₀ II (λ P _ → ∣ P ∣₀) III
   where
    I : (X : 𝓤 ̇ ) → ∣ X ∣₀ ＝ ∣ 𝟘 ∣₀ → ¬ X
    I X e x = 𝟘-elim
               (set-truncation-preserves-properties pe
                 (λ X → (X → 𝟘 {𝓤}) , Π-is-prop fe (λ _ → 𝟘-is-prop))
                 (e ⁻¹)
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
                      (set-truncation-preserves-properties pe
                        (λ X → is-singleton X , being-singleton-is-prop fe)
                        (e ⁻¹)
                        𝟙-is-singleton))

\end{code}

We now extend this to further types. The two conditions of the lemma
are preserved by an embedding j : X → Y with decidable fibers, with the
points j x₀ and j x₁ and the function j ∘ ι, because every element of Y
either is j x for a unique x : X or is not in the image of j.

\begin{code}

module _ {X : 𝓥 ̇ } {Y : 𝓦 ̇ }
         (j : X → Y)
         (j-is-embedding : is-embedding j)
         (j-is-decidable : each-fiber-of j is-decidable)
         (x₀ x₁ : X)
         (x₀-stable : (x : X) → ¬¬-stable (x ＝ x₀))
         (ι : (P : 𝓤 ̇ ) → is-prop P → X)
         (ι-property : (P : 𝓤 ̇ ) (i : is-prop P) → P ↔ (ι P i ＝ x₁))
       where

 private
  j-lc : left-cancellable j
  j-lc = embeddings-are-lc j j-is-embedding

 decidable-embedding-preserves-stability : (y : Y) → ¬¬-stable (y ＝ j x₀)
 decidable-embedding-preserves-stability y = γ (j-is-decidable y)
  where
   γ : is-decidable (fiber j y) → ¬¬-stable (y ＝ j x₀)
   γ (inl (x , p)) ϕ = y    ＝⟨ p ⁻¹ ⟩
                       j x  ＝⟨ ap j (x₀-stable x (¬¬-functor I ϕ)) ⟩
                       j x₀ ∎
    where
     I : y ＝ j x₀ → x ＝ x₀
     I q = j-lc (p ∙ q)
   γ (inr ν) ϕ = 𝟘-elim (ϕ II)
    where
     II : ¬ (y ＝ j x₀)
     II q = ν (x₀ , (q ⁻¹))

 decidable-embedding-preserves-ι-property
  : (P : 𝓤 ̇ ) (i : is-prop P)
  → P ↔ (j (ι P i) ＝ j x₁)
 decidable-embedding-preserves-ι-property P i =
  (λ p → ap j (lr-implication (ι-property P i) p)) ,
  (λ e → rl-implication (ι-property P i) (j-lc e))

 group-structure-gives-EM-along-decidable-embedding
  : Group-structure Y → EM 𝓤
 group-structure-gives-EM-along-decidable-embedding =
  group-structure-gives-EM (j x₀) (j x₁)
   decidable-embedding-preserves-stability
   (λ P i → j (ι P i))
   decidable-embedding-preserves-ι-property

\end{code}

In particular, a group structure on the type of words over the
ordinals, which the module Groups.Free quotients to construct the free
group on the ordinals, gives excluded middle.

\begin{code}

module _ {𝓤 : Universe} where

 open import Groups.Free
 open import Ordinals.Arithmetic fe' using (𝟘ₒ ; 𝟙ₒ ; prop-ordinal)
 open import Ordinals.Type using (Ordinal)

 open free-group-construction (Ordinal 𝓤)
       using (FA)
       renaming (η to η₀ ;
                 η-is-embedding to η₀-is-embedding ;
                 η-is-decidable to η₀-is-decidable)

 group-structure-on-words-over-ordinals-gives-EM
  : Group-structure FA → EM 𝓤
 group-structure-on-words-over-ordinals-gives-EM =
  group-structure-gives-EM-along-decidable-embedding
   η₀ η₀-is-embedding η₀-is-decidable 𝟘ₒ 𝟙ₒ equal-𝟘ₒ-is-¬¬-stable
   prop-ordinal prop-ordinal-equal-𝟙ₒ

\end{code}

This does not extend to the quotient. The free group on the ordinals
has a group structure, and the insertion of generators η is an
embedding, so that the second condition of the lemma holds with η 𝟙ₒ
and η ∘ ι. Hence the first condition, for the unit of the group, gives
excluded middle. Equivalently, the equation η (ι P) · (η 𝟙ₒ)⁻¹ ＝ e,
which holds if and only if P holds, is ¬¬-stable for every proposition
P only in the presence of excluded middle.

\begin{code}

module _ {𝓤 : Universe} where

 open import Groups.Type using (⟨_⟩)
 open import Ordinals.Arithmetic fe' using (𝟙ₒ ; prop-ordinal)
 open import Ordinals.Type using (Ordinal)

 unit-stability-gives-EM
  : (G : Group 𝓥) (h : Ordinal 𝓤 → ⟨ G ⟩)
  → left-cancellable h
  → ((g : ⟨ G ⟩) → ¬¬-stable (g ＝ unit G))
  → EM 𝓤
 unit-stability-gives-EM G h h-lc s =
  group-structure-gives-EM (unit G) (h 𝟙ₒ) s
   (λ P i → h (prop-ordinal P i))
   (λ P i → (λ p → ap h (lr-implication (prop-ordinal-equal-𝟙ₒ P i) p)) ,
            (λ e → rl-implication (prop-ordinal-equal-𝟙ₒ P i) (h-lc e)))
   (pr₂ G)

open import UF.PropTrunc

module _ (pt : propositional-truncations-exist) {𝓤 : Universe} where

 open import Groups.Free
 open import Groups.Type using (⟨_⟩)
 open import Ordinals.Equivalence
 open import Ordinals.Type using (Ordinal)

 free-group-on-ordinals : good-freely-generated-group-exists
                           (Ordinal 𝓤) (𝓤 ⁺) 𝓤
 free-group-on-ordinals =
  Theorem₂[free-groups-of-large-locally-small-types] pt fe pe
   (Ordinal 𝓤) (the-type-of-ordinals-is-locally-small (ua 𝓤) fe)

 open good-freely-generated-group-exists free-group-on-ordinals

 unit-stability-in-free-group-on-ordinals-gives-EM
  : ((g : ⟨ 𝓕 ⟩) → ¬¬-stable (g ＝ unit 𝓕))
  → EM 𝓤
 unit-stability-in-free-group-on-ordinals-gives-EM =
  unit-stability-gives-EM 𝓕 η
   (embeddings-are-lc η
     (η-is-embedding (the-type-of-ordinals-is-a-set (ua 𝓤) fe)))

\end{code}
