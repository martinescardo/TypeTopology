Martin Escardo, 28th December 2026.

This is a companion to Ordinals.BrouwerCodesInterpretations.

In that module, four interpretations of Brouwer codes as ordinals are
compared as follows, under the assumption of excluded middle, where
the arrows represent the relation _⊴_ on ordinals.

 ⟦ b ⟧₀ → ⟦ b ⟧₃
   ↓        ↓
 ⟦ b ⟧₂ → ⟦ b ⟧₁

Each of the four comparisons, if it holds for every Brouwer code b,
implies a constructive taboo. The top one gives LPO, as shown in
Ordinals.FailureOfTrichotomy, and the bottom one gives ¬¬ WLPO, as
shown in Ordinals.FailureOfTotalSeparatedness. Here we show that the
left one and the right one both give LPO.

\begin{code}

{-# OPTIONS --safe --without-K --lossy-unification #-}

open import UF.PropTrunc
open import UF.Size
open import UF.Univalence

module Ordinals.FailureOfComparisons
        (ua : Univalence)
        (pt : propositional-truncations-exist)
        (sr : Set-Replacement pt)
       where

open import UF.FunExt
open import UF.UA-FunExt

private
 fe : FunExt
 fe = Univalence-gives-FunExt ua

 fe' : Fun-Ext
 fe' {𝓤} {𝓥} = fe 𝓤 𝓥

open import CoNaturals.Type
open import MLTT.Spartan
open import MLTT.Two-Properties
open import Notation.CanonicalMap
open import Notation.Order
open import NotionsOfDecidability.Complemented
open import NotionsOfDecidability.Decidable
open import Ordinals.AdditionProperties ua
open import Ordinals.Arithmetic fe
open import Ordinals.BrouwerCodes
open import Ordinals.BrouwerCodesInterpretations ua pt sr
open import Ordinals.Injectivity
open import Ordinals.Maps
open import Ordinals.Notions using (irreflexive)
open import Ordinals.OrdinalOfOrdinals ua
open import Ordinals.OrdinalOfOrdinalsSuprema ua
open import Ordinals.ToppedAdditionProperties ua
open import Ordinals.ToppedArithmetic fe
open import Ordinals.ToppedType fe
open import Ordinals.TrichotomousType fe
open import Ordinals.Type
open import Ordinals.Underlying
open import Taboos.LPO
open import TypeTopology.CompactTypes
open import UF.Subsingletons

open PropositionalTruncation pt
open suprema pt sr

\end{code}

We begin with the comparison of the standard interpretation ⟦_⟧₀ with
the compact interpretation ⟦_⟧₂. The code S (L finite-code) alone
gives LPO. Its standard interpretation is ω +ₒ 𝟙ₒ, and its compact
interpretation is σ +ₒ 𝟙ₒ, where σ is the compact interpretation of
L finite-code. A simulation of the former into the latter exhibits ω
as an initial segment of σ +ₒ 𝟙ₒ. There are two cases. If it is σ
itself, then ω is compact, and so LPO holds. If it is an initial
segment of σ, then it is an initial segment of a finite ordinal, which
is impossible.

\begin{code}

comparison₀₂-lemma
 : ⟦ S (L finite-code) ⟧₀ ⊴ ⟦ S (L finite-code) ⟧₂ → LPO
comparison₀₂-lemma s = III (f (inr ⋆)) refl
 where
  open ordinals-injectivity fe

  σ : Ordinal 𝓤₀
  σ = ⟦ L finite-code ⟧₂

  γ : ℕ∞ → Ordinal 𝓤₀
  γ = (λ i → ⟦ finite-code i ⟧₂) ↗ embedding-ℕ-to-ℕ∞ fe'

  compact-finite-code
   : (n : ℕ) → ⟦ finite-code n ⟧₂ ＝ ⟦ finite-code (succ n) ⟧₀
  compact-finite-code 0        = (𝟘ₒ-left-neutral 𝟙ₒ)⁻¹
  compact-finite-code (succ n) = ap (_+ₒ 𝟙ₒ) (compact-finite-code n)

  finite-codes-are-below-ω : (n : ℕ) → ⟦ finite-code n ⟧₀ ⊴ ω
  finite-codes-are-below-ω n =
   transport (⟦ finite-code n ⟧₀ ⊴_)
    ω-is-a-standard-interpretation
    (sup-is-upper-bound (λ i → ⟦ finite-code i ⟧₀) n)

  γ-is-below-ω-at-finite-points : (n : ℕ) → γ (ℕ-to-ℕ∞ n) ⊴ ω
  γ-is-below-ω-at-finite-points n =
   ⊴-trans (γ (ℕ-to-ℕ∞ n)) ⟦ finite-code n ⟧₂ ω
    (≃ₒ-to-⊴ (γ (ℕ-to-ℕ∞ n)) ⟦ finite-code n ⟧₂
      (↗-propertyₒ (λ i → ⟦ finite-code i ⟧₂) (embedding-ℕ-to-ℕ∞ fe') n))
    (transport⁻¹ (_⊴ ω)
      (compact-finite-code n)
      (finite-codes-are-below-ω (succ n)))

  I : (v : ℕ∞) (φ : ⟨ γ v ⟩) → ω ≠ γ v ↓ φ
  I v φ e = I₀ (transport ⟨_⟩ e 0)
   where
    I₀ : ¬ ⟨ γ v ↓ φ ⟩
    I₀ (_ , (n , p) , _) = irreflexive _⊲_ ω (⊲-is-well-founded ω) I₁
     where
      I₁ : ω ⊲ ω
      I₁ = ⊲-⊴-gives-⊲ ω (γ v) ω
            (φ , e)
            (transport (λ - → γ - ⊴ ω) p (γ-is-below-ω-at-finite-points n))

  II : (z : ⟨ σ ⟩) → ω ≠ σ ↓ z
  II z e = ∥∥-rec 𝟘-is-prop II₀
            (initial-segment-of-sup-is-initial-segment-of-some-component γ z)
   where
    II₀ : ¬ (Σ v ꞉ ℕ∞ , Σ φ ꞉ ⟨ γ v ⟩ , σ ↓ z ＝ γ v ↓ φ)
    II₀ (v , φ , p) = I v φ (ω       ＝⟨ e ⟩
                             σ ↓ z   ＝⟨ p ⟩
                             γ v ↓ φ ∎)

  s' : (ω +ₒ 𝟙ₒ) ⊴ (σ +ₒ 𝟙ₒ)
  s' = transport (λ - → (- +ₒ 𝟙ₒ) ⊴ (σ +ₒ 𝟙ₒ)) ω-is-a-standard-interpretation s

  f : ⟨ ω +ₒ 𝟙ₒ ⟩ → ⟨ σ +ₒ 𝟙ₒ ⟩
  f = [ ω +ₒ 𝟙ₒ , σ +ₒ 𝟙ₒ ]⟨ s' ⟩

  e : ω ＝ (σ +ₒ 𝟙ₒ) ↓ f (inr ⋆)
  e = ω                     ＝⟨ (successor-lemma-right ω)⁻¹ ⟩
      (ω +ₒ 𝟙ₒ) ↓ inr ⋆     ＝⟨ simulations-preserve-↓ _ _ s' (inr ⋆) ⟩
      (σ +ₒ 𝟙ₒ) ↓ f (inr ⋆) ∎

  III : (y : ⟨ σ +ₒ 𝟙ₒ ⟩) → f (inr ⋆) ＝ y → LPO
  III (inl z) p = 𝟘-elim (II z
                    (ω                     ＝⟨ e ⟩
                     (σ +ₒ 𝟙ₒ) ↓ f (inr ⋆) ＝⟨ ap ((σ +ₒ 𝟙ₒ) ↓_) p ⟩
                     (σ +ₒ 𝟙ₒ) ↓ inl z     ＝⟨ (+ₒ-↓-left z)⁻¹ ⟩
                     σ ↓ z                 ∎))
  III (inr ⋆) p = compact-ℕ-gives-LPO fe'
                   (transport⁻¹ (λ - → is-compact ⟨ - ⟩)
                     ω-is-σ
                     (compact∙-types-are-compact
                       ⟦ L finite-code ⟧₂-is-compact∙))
   where
    ω-is-σ : ω ＝ σ
    ω-is-σ = ω                     ＝⟨ e ⟩
             (σ +ₒ 𝟙ₒ) ↓ f (inr ⋆) ＝⟨ ap ((σ +ₒ 𝟙ₒ) ↓_) p ⟩
             (σ +ₒ 𝟙ₒ) ↓ inr ⋆     ＝⟨ successor-lemma-right σ ⟩
             σ                     ∎

comparison₀₂-gives-LPO : ((b : B) → ⟦ b ⟧₀ ⊴ ⟦ b ⟧₂) → LPO
comparison₀₂-gives-LPO h = comparison₀₂-lemma (h (S (L finite-code)))

\end{code}

We now consider the comparison of the trichotomous interpretation ⟦_⟧₃
with the compact totally separated interpretation ⟦_⟧₁. The idea is
that it is decidable whether a point of ⟦ b ⟧₁ has a predecessor, where
by a predecessor of a point we mean any point below it. Simulations
preserve and reflect the existence of predecessors, and so the
comparison makes this decidable for ⟦ b ⟧₃ too. With a suitable code,
this decides the finiteness of any given conatural number.

\begin{code}

⟦_⟧₁-having-predecessor-is-complemented
 : (b : B) → is-complemented (has-predecessor [ ⟦ b ⟧₁ ])
⟦ Z ⟧₁-having-predecessor-is-complemented ⋆ = inr (λ (_ , l) → 𝟘-elim l)
⟦ S b ⟧₁-having-predecessor-is-complemented =
 transport⁻¹ (λ - → is-complemented (has-predecessor -))
  (alternative-plus ⟦ b ⟧₁ 𝟙ᵒ)
  (successor-preserves-complementedness-of-having-predecessor [ ⟦ b ⟧₁ ]
    (top ⟦ b ⟧₁)
    ⟦ b ⟧₁-having-predecessor-is-complemented)
⟦ L b ⟧₁-having-predecessor-is-complemented (v , φ) = 𝟚-equality-cases II III
 where
  open topped-ordinals-injectivity fe

  τ : ℕ∞ → Ordinalᵀ 𝓤₀
  τ = (λ i → ⟦ b i ⟧₁) ↗ embedding-ℕ-to-ℕ∞ fe'

  I : is-complemented (has-predecessor [ τ (ι 0) ])
  I = simulations-reflect-complementedness-of-having-predecessor
       [ τ (ι 0) ] [ ⟦ b 0 ⟧₁ ]
       [ [ τ (ι 0) ] , [ ⟦ b 0 ⟧₁ ] ]⟨ s ⟩
       [ [ τ (ι 0) ] , [ ⟦ b 0 ⟧₁ ] ]⟨ s ⟩-is-simulation
       ⟦ b 0 ⟧₁-having-predecessor-is-complemented
   where
    s : [ τ (ι 0) ] ⊴ [ ⟦ b 0 ⟧₁ ]
    s = ≃ₒ-to-⊴ [ τ (ι 0) ] [ ⟦ b 0 ⟧₁ ]
         (↗-propertyₒ (λ i → ⟦ b i ⟧₁) (embedding-ℕ-to-ℕ∞ fe') 0)

  II : ι v 0 ＝ ₀ → is-decidable (has-predecessor [ ⟦ L b ⟧₁ ] (v , φ))
  II z = map-decidable II₀ II₁ (d φ)
   where
    v-is-0 : v ＝ ι 0
    v-is-0 = is-Zero-equal-Zero fe' z

    d : is-complemented (has-predecessor [ τ v ])
    d = transport⁻¹ (λ - → is-complemented (has-predecessor [ τ - ])) v-is-0 I

    II₀ : has-predecessor [ τ v ] φ → has-predecessor [ ⟦ L b ⟧₁ ] (v , φ)
    II₀ (φ' , l) = (v , φ') , inr (refl , l)

    II₁ : has-predecessor [ ⟦ L b ⟧₁ ] (v , φ) → has-predecessor [ τ v ] φ
    II₁ ((v' , φ') , inl l)       = 𝟘-elim
                                     (nothing-is-below-0 v'
                                       (transport (v' ≺_) v-is-0 l))
    II₁ ((v' , φ') , inr (r , l)) = transport (λ - → ⟨ τ - ⟩) r φ' , l

  III : ι v 0 ＝ ₁ → is-decidable (has-predecessor [ ⟦ L b ⟧₁ ] (v , φ))
  III p = inl ((ι 0 , top (τ (ι 0))) , inl (⊏-gives-≺ 0 v p))

comparison₃₁-lemma
 : (u : ℕ∞)
 → Σ b ꞉ B , ([ ⟦ b ⟧₃ ] ⊴ [ ⟦ b ⟧₁ ] → is-decidable (is-finite u))
comparison₃₁-lemma u = S (L k) , III
 where
  one-or-zero : 𝟚 → B
  one-or-zero ₀ = S Z
  one-or-zero ₁ = Z

  k : ℕ → B
  k i = one-or-zero (ι u i)

  α : Ordinal 𝓤₀
  α = [ ⟦ S (L k) ⟧₃ ]

  I : has-predecessor α (inr ⋆) → is-finite u
  I (inl (i , x) , _) = 𝟚-equality-cases I₀ I₁
   where
    I₀ : ι u i ＝ ₀ → is-finite u
    I₀ = bounded-is-finite fe' i u

    I₁ : ι u i ＝ ₁ → is-finite u
    I₁ p = 𝟘-elim (transport (λ - → ⟨ ⟦ one-or-zero - ⟧₃ ⟩) p x)
  I (inr ⋆ , l) = 𝟘-elim l

  II : is-finite u → has-predecessor α (inr ⋆)
  II (n , q) = inl (n , x) , ⋆
   where
    p : ι u n ＝ ₀
    p = transport (λ - → ι - n ＝ ₀) q (ℕ-to-ℕ∞-diagonal₀ n)

    x : ⟨ ⟦ k n ⟧₃ ⟩
    x = transport⁻¹ (λ - → ⟨ ⟦ one-or-zero - ⟧₃ ⟩) p (inr ⋆)

  III : α ⊴ [ ⟦ S (L k) ⟧₁ ] → is-decidable (is-finite u)
  III (f , f-is-simulation) =
   map-decidable I II
    (simulations-reflect-complementedness-of-having-predecessor
      α [ ⟦ S (L k) ⟧₁ ]
      f f-is-simulation
      ⟦ S (L k) ⟧₁-having-predecessor-is-complemented
      (inr ⋆))

comparison₃₁-gives-LPO : ((b : B) → [ ⟦ b ⟧₃ ] ⊴ [ ⟦ b ⟧₁ ]) → LPO
comparison₃₁-gives-LPO h = LPO'-gives-LPO I
 where
  I : (u : ℕ∞) → is-decidable (is-finite u)
  I u = II (comparison₃₁-lemma u)
   where
    II : (Σ b ꞉ B , ([ ⟦ b ⟧₃ ] ⊴ [ ⟦ b ⟧₁ ] → is-decidable (is-finite u)))
       → is-decidable (is-finite u)
    II (b , f) = f (h b)

\end{code}
