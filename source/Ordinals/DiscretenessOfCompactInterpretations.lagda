Martin Escardo, 28th December 2026.

This is a companion to the modules

 * Ordinals.BrouwerCodesDiscreteAndCompactInterpretations and
 * Ordinals.InductiveRecursiveCodesInterpretations.

In both of them, the compact interpretation Κ of ordinal codes is
shown to be discrete for every code if LPO holds, and its discreteness
for every code is shown to imply WLPO. Here we close the gap, by
showing that WLPO is enough to get the discreteness of the compact
interpretation of every code, for both kinds of code.

\begin{code}

{-# OPTIONS --safe --without-K #-}

open import MLTT.Spartan
open import UF.FunExt

module Ordinals.DiscretenessOfCompactInterpretations (fe : FunExt) where

private
 fe' : Fun-Ext
 fe' {𝓤} {𝓥} = fe 𝓤 𝓥

open import CoNaturals.Type
open import Ordinals.ToppedType fe
open import Ordinals.Underlying
open import Taboos.WLPO
open import TypeTopology.CompactTypes
open import TypeTopology.DenseMapsProperties
open import TypeTopology.ExtensionDiscrete
open import TypeTopology.SigmaDiscrete
open import UF.DiscreteAndSeparated
open import UF.Retracts

\end{code}

In both cases, the main step is that the extension of a family of
discrete types along a function into a discrete type is again a family
of discrete types, if the family is indexed by a Π-compact type. This
is proved in the module TypeTopology.ExtensionDiscrete. The families
considered here are indexed by retracts of ℕ, which are Π-compact by
WLPO.

We first consider Brouwer codes. In the case L b, the compact
interpretation is a sum over ℕ∞, which is discrete by WLPO, of the
extension of a family along the embedding of ℕ into ℕ∞.

\begin{code}

module brouwer-codes where

 open import Ordinals.BrouwerCodes
 open import Ordinals.BrouwerCodesDiscreteAndCompactInterpretations fe

 WLPO-gives-Κ-discrete : WLPO → (b : B) → is-discrete ⟨ Κ b ⟩
 WLPO-gives-Κ-discrete wlpo Z     = 𝟙-is-discrete
 WLPO-gives-Κ-discrete wlpo (S b) =
  Σ-is-discrete
   (+-is-discrete 𝟙-is-discrete 𝟙-is-discrete)
   (dep-cases
     (λ _ → WLPO-gives-Κ-discrete wlpo b)
     (λ _ → 𝟙-is-discrete))
 WLPO-gives-Κ-discrete wlpo (L b) =
  Σ-is-discrete
   (WLPO-gives-ℕ∞-discrete fe wlpo)
   (/-is-discrete fe
     ℕ-to-ℕ∞
     (λ i → ⟨ Κ (b i) ⟩)
     (WLPO-gives-Π-Compact-ℕ fe' wlpo)
     (WLPO-gives-ℕ∞-discrete fe wlpo)
     (λ i → WLPO-gives-Κ-discrete wlpo (b i)))

 Κ-discrete-iff-WLPO : ((b : B) → is-discrete ⟨ Κ b ⟩) ↔ WLPO
 Κ-discrete-iff-WLPO = Κ-discrete-gives-WLPO , WLPO-gives-Κ-discrete

\end{code}

We now consider inductive-recursive codes. In the case ⌜Σ⌝ ν A, the
compact interpretation is a sum over Κ ν, which is discrete by
induction, of the extension of a family along the embedding of Δ ν
into Κ ν, and Δ ν is a retract of ℕ.

\begin{code}

module inductive-recursive-codes where

 open import Ordinals.InductiveRecursiveCodesInterpretations fe

 Δ-is-Π-Compact : WLPO → (ν : E) → is-Π-Compact ⟨ Δ ν ⟩ {𝓤}
 Δ-is-Π-Compact {𝓤} wlpo ν =
  retraction-Π-Compact {𝓤₀} {𝓤₀} {𝓤} {ℕ} {⟨ Δ ν ⟩} {retraction ρ}
   (retraction-has-section ρ)
   (WLPO-gives-Π-Compact-ℕ fe' wlpo)
  where
   ρ : retract ⟨ Δ ν ⟩ of ℕ
   ρ = Δ-retract-of-ℕ ν

 WLPO-gives-Κ-discrete : WLPO → (ν : E) → is-discrete ⟨ Κ ν ⟩
 WLPO-gives-Κ-discrete wlpo ⌜𝟙⌝         = 𝟙-is-discrete
 WLPO-gives-Κ-discrete wlpo ⌜ω+𝟙⌝       = WLPO-gives-ℕ∞-discrete fe wlpo
 WLPO-gives-Κ-discrete wlpo (ν₀ ⌜+⌝ ν₁) =
  Σ-is-discrete
   (+-is-discrete 𝟙-is-discrete 𝟙-is-discrete)
   (dep-cases
     (λ _ → WLPO-gives-Κ-discrete wlpo ν₀)
     (λ _ → WLPO-gives-Κ-discrete wlpo ν₁))
 WLPO-gives-Κ-discrete wlpo (ν₀ ⌜×⌝ ν₁) =
  Σ-is-discrete
   (WLPO-gives-Κ-discrete wlpo ν₀)
   (λ _ → WLPO-gives-Κ-discrete wlpo ν₁)
 WLPO-gives-Κ-discrete wlpo (⌜Σ⌝ ν A)   =
  Σ-is-discrete
   (WLPO-gives-Κ-discrete wlpo ν)
   (/-is-discrete fe
     (ι ν)
     (λ x → ⟨ Κ (A x) ⟩)
     (Δ-is-Π-Compact wlpo ν)
     (WLPO-gives-Κ-discrete wlpo ν)
     (λ x → WLPO-gives-Κ-discrete wlpo (A x)))

 Κ-discrete-iff-WLPO : ((ν : E) → is-discrete ⟨ Κ ν ⟩) ↔ WLPO
 Κ-discrete-iff-WLPO = Κ-discrete-gives-WLPO , WLPO-gives-Κ-discrete

\end{code}
