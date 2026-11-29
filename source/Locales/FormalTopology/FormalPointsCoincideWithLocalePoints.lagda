---
title:        Formal points of a formal and the points of the locale it presents
author:       Ayberk Tosun
date-started: 2026-11-25
---

\begin{code}

{-# OPTIONS --safe --without-K #-}

open import UF.FunExt
open import UF.PropTrunc
open import UF.Subsingletons

module Locales.FormalTopology.FormalPointsCoincideWithLocalePoints
        (pt : propositional-truncations-exist)
        (fe : Fun-Ext)
        (pe : Prop-Ext)
       where

open import Locales.FormalTopology.Definition pt fe
open import Locales.FormalTopology.Point pt fe pe
open import Locales.Frame pt fe renaming (⟨_⟩ to ⟨_⟩ᶠ)
open import Locales.Point.Definition pt fe
open import MLTT.Spartan
-- open import Notation.CanonicalMap
open import Notation.UnderlyingType
-- open import UF.Base
open import UF.Powerset
open import UF.Logic
open import UF.SubtypeClassifier
open import UF.Sets
open import Locales.Sublocale.FormalTopologyCoveringNucleus pt fe pe
open import Locales.DownSet pt fe
open import Locales.Sublocale.SublocaleDeterminedByNucleus pt fe
open import Locales.FilterCompletion.Definition

-- open Formal-Topology-Morphism
-- open Quasi-Formal-Topology-Morphism
open AllCombinators pt fe
open PropositionalTruncation pt
open Locale

\end{code}

\begin{code}

module Formal-Points-And-Locale-Points (𝒜 : Formal-Topology 𝓤) where

 open Downward-Closed-Subset-Frame 𝓤 pt fe pe

 P = underlying-poset-of-formal-topology 𝒜

 filt-𝒜 : Locale (𝓤 ⁺) 𝓤 𝓤
 filt-𝒜 = filter-completion (underlying-poset-of-formal-topology 𝒜)

 open Covering-Nucleus-Of-Formal-Topology 𝒜 hiding (↓𝒜)
 open Sublocale-Determined-By-Nucleus
 open singleton-subsets (carrier-of-formal-topology-is-set 𝒜)

 Sat-𝒜 : Locale (𝓤 ⁺) 𝓤 𝓤
 Sat-𝒜 = sublocale-determined-by-nucleus filt-𝒜 ◁-nucleus

 _εₚ_ : ⟨ 𝒜 ⟩ → ⟨ 𝒪 Sat-𝒜 ⟩ᶠ → Ω 𝓤
 a εₚ ((U , _) , _) = a ∈ₚ U

\end{code}

\begin{code}

 open Formal-Point 𝒜

 open DefnOfCPF

 formal-point-to-sat-point-map : 𝓟 ⟨ 𝒜 ⟩ → 𝓟' {𝓤} ⟨ 𝒪 Sat-𝒜 ⟩ᶠ
 formal-point-to-sat-point-map F = λ 𝔘 → Ǝₚ a ꞉ ⟨ 𝒜 ⟩ , (a ∈ₚ F ∧ a εₚ 𝔘)

 open Downward-Closure (λ x y → x ≤[ P ] y)

 ↓ᵢ_ : ⟨ 𝒜 ⟩ → Downward-Closed-Subset (λ x y → x ≤[ P ] y)
 ↓ᵢ a = ↓ a , ↓-is-downward-closed (≤-is-transitive P) a

 ↓ₚ_ : ⟨ 𝒜 ⟩  → ⟨ 𝒪 Sat-𝒜 ⟩ᶠ
 ↓ₚ a = 𝒞 (↓ᵢ a) , †
  where
   † : 𝒞 (𝒞 (↓ᵢ a)) ＝ 𝒞 (↓ᵢ a)
   † = ≤-is-antisymmetric (poset-of (𝒪 filt-𝒜)) (𝒞-is-idempotent (↓ᵢ a)) (𝒞-is-inflationary (𝒞 (↓ᵢ a)))

 sat-point-to-formal-point-map : 𝓟' {𝓤} ⟨ 𝒪 Sat-𝒜 ⟩ᶠ → 𝓟 ⟨ 𝒜 ⟩
 sat-point-to-formal-point-map F = λ a → (↓ₚ a) ∈ₚ F

 formal-point-to-sat-point-map-gives-upward-closed-set
  : {!!}
 formal-point-to-sat-point-map-gives-upward-closed-set = {!!}

 formal-point-to-sat-point : Formal-Point → Point Sat-𝒜
 formal-point-to-sat-point ℱ@(F , p) =
  formal-point-to-sat-point-map F , (α , β) , {!!}
   where
    α : is-upwards-closed Sat-𝒜 (formal-point-to-sat-point-map F) holds
    α U V ι = ∥∥-functor †
     where
      † : Σ a ꞉ ⟨ 𝒜 ⟩ , (F a ∧ a εₚ U) holds
        → Σ a ꞉ ⟨ 𝒜 ⟩ , (F a ∧ a εₚ V) holds
      † (a , φ , υ) = a , (φ , ι a υ)

    β₁ : (𝟏[ 𝒪 Sat-𝒜 ] ∈ₚ formal-point-to-sat-point-map F) holds
    β₁ = ∥∥-functor † (pr₁ p)
     where
      † : Σ (λ x → F x holds) →
           Sigma (Underlying-Type.⟨ Underlying-Type-Formal-Topology ⟩ 𝒜)
           (λ i → (F i ∧ (i εₚ 𝟏[ 𝒪 Sat-𝒜 ])) holds)
      † (a , φ) = a , φ , ⋆

    β₂ : closed-under-binary-meets Sat-𝒜 (formal-point-to-sat-point-map F) holds
    β₂ U₁ U₂ p₁ p₂ = ∥∥-functor₂ † p₁ p₂
     where
      † : Sigma (Underlying-Type.⟨ Underlying-Type-Formal-Topology ⟩ 𝒜)
           (λ i → (F i ∧ (i εₚ U₁)) holds) →
           Sigma (Underlying-Type.⟨ Underlying-Type-Formal-Topology ⟩ 𝒜)
           (λ i → (F i ∧ (i εₚ U₂)) holds) →
           Sigma (Underlying-Type.⟨ Underlying-Type-Formal-Topology ⟩ 𝒜)
           (λ i → (F i ∧ (i εₚ meet-of (𝒪 Sat-𝒜) U₁ U₂)) holds)
      † (a₁ , μ₁) (a₂ , μ₂) = {!!} , {!!}

    β : closed-under-finite-meets Sat-𝒜 (formal-point-to-sat-point-map F) holds
    β = β₁ , β₂

 sat-point-to-formal-point : Point Sat-𝒜 → Formal-Point
 sat-point-to-formal-point (F , p) =
  sat-point-to-formal-point-map F , α , β , γ
   where
    α : is-inhabitedₚ (sat-point-to-formal-point-map F) holds
    α = {!!}

    β : {!!}
    β = {!!}

    γ : is-completely-prime-wrt-covering (sat-point-to-formal-point-map F) holds
    γ = {!!}

\end{code}
