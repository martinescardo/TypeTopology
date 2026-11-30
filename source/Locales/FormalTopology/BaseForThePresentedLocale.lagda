---
title:        Based for the locale presented by a formal topology
author:       Ayberk Tosun
date-started: 2026-11-30
---

\begin{code}

{-# OPTIONS --safe --without-K #-}

open import UF.FunExt
open import UF.PropTrunc
open import UF.Subsingletons
open import UF.Size

module Locales.FormalTopology.BaseForThePresentedLocale
        (pt : propositional-truncations-exist)
        (fe : Fun-Ext)
        (pe : Prop-Ext)
        (sr : Set-Replacement pt)
       where

open import Locales.FormalTopology.Definition pt fe
open import Locales.FormalTopology.Point pt fe pe
open import Locales.Frame pt fe renaming (⟨_⟩ to ⟨_⟩ᶠ)
open import Locales.Point.Definition pt fe
open import Locales.SmallBasis pt fe sr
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
open import Locales.Sublocale.Nucleus pt fe
open import Locales.FilterCompletion.Definition
open import Slice.Family

-- open Formal-Topology-Morphism
-- open Quasi-Formal-Topology-Morphism
open AllCombinators pt fe
open PropositionalTruncation pt
open Locale

\end{code}

\begin{code}

module Formal-Topology-Base-Construction (𝒜 : Formal-Topology 𝓤) where

 open Downward-Closed-Subset-Frame 𝓤 pt fe pe

 P = underlying-poset-of-formal-topology 𝒜

 filt-𝒜 : Locale (𝓤 ⁺) 𝓤 𝓤
 filt-𝒜 = filter-completion (underlying-poset-of-formal-topology 𝒜)

 open Covering-Nucleus-Of-Formal-Topology 𝒜 hiding (↓𝒜)
 open singleton-subsets (carrier-of-formal-topology-is-set 𝒜)
 open Formal-Point 𝒜
 open DefnOfCPF

 Sat-𝒜 : Locale (𝓤 ⁺) 𝓤 𝓤
 Sat-𝒜 =
  Sublocale-Determined-By-Nucleus.sublocale-determined-by-nucleus filt-𝒜 ◁-nucleus

 open Sublocale-Determined-By-Nucleus filt-𝒜 ◁-nucleus using (underlying-open)

 _εₚ_ : ⟨ 𝒜 ⟩ → ⟨ 𝒪 Sat-𝒜 ⟩ᶠ → Ω 𝓤
 a εₚ ((U , _) , _) = a ∈ₚ U

\end{code}

\begin{code}

 open Downward-Closure (λ x y → x ≤[ P ] y)

 ↓ᵢ_ : ⟨ 𝒜 ⟩ → Downward-Closed-Subset (λ x y → x ≤[ P ] y)
 ↓ᵢ a = ↓ a , ↓-is-downward-closed (≤-is-transitive P) a

 principal-saturated-open : ⟨ 𝒜 ⟩  → ⟨ 𝒪 Sat-𝒜 ⟩ᶠ
 principal-saturated-open a = 𝒞 (↓ᵢ a) , †
  where
   † : 𝒞 (𝒞 (↓ᵢ a)) ＝ 𝒞 (↓ᵢ a)
   † = ≤-is-antisymmetric (poset-of (𝒪 filt-𝒜)) (𝒞-is-idempotent (↓ᵢ a)) (𝒞-is-inflationary (𝒞 (↓ᵢ a)))

 reflexivity-of-principal-saturated-open : (a : ⟨ 𝒜 ⟩) → (a εₚ principal-saturated-open a) holds
 reflexivity-of-principal-saturated-open a = reflexivity-of-quasi-cover (underlying-quasi-formal-topology 𝒜) a (↓ a) (≤-is-reflexive P a)

 𝓅𝓈ℴ : Fam 𝓤 ⟨ 𝒪 Sat-𝒜 ⟩ᶠ
 𝓅𝓈ℴ = ⟨ 𝒜 ⟩ , principal-saturated-open

 covering-index-family-for-saturated-subset : ⟨ 𝒪 Sat-𝒜 ⟩ᶠ → Fam 𝓤 ⟨ 𝒜 ⟩
 covering-index-family-for-saturated-subset 𝔘 = (Σ a ꞉ ⟨ 𝒜 ⟩ , (a εₚ 𝔘) holds) , pr₁

 covering-family-for-saturated-subset : ⟨ 𝒪 Sat-𝒜 ⟩ᶠ → Fam 𝓤 ⟨ 𝒪 Sat-𝒜 ⟩ᶠ
 covering-family-for-saturated-subset 𝔘@(U , _) = (Σ a ꞉ ⟨ 𝒜 ⟩ , (a εₚ 𝔘) holds) , α ∘ pr₁
  where
   α : ⟨ 𝒜 ⟩ → ⟨ 𝒪 Sat-𝒜 ⟩ᶠ
   α = principal-saturated-open

 open Sublocale-Determined-By-Nucleus filt-𝒜 ◁-nucleus
  using (underlying-open; underlying-open-is-fixed-point)

 base-for-filt-𝒜 : directed-basis-forᴰ (𝒪 Sat-𝒜) 𝓅𝓈ℴ
 base-for-filt-𝒜 𝔘@((U , dc) , _) = covering-index-family-for-saturated-subset 𝔘  , † , δ
  where
   open Joins (λ x y → x ≤[ poset-of (𝒪 Sat-𝒜) ] y)

   δ : is-directed (𝒪 Sat-𝒜)
        (fmap-syntax (𝓅𝓈ℴ .pr₂)
         (covering-index-family-for-saturated-subset 𝔘))
        holds
   δ = {!!}

   † : (𝔘 is-lub-of covering-family-for-saturated-subset 𝔘) holds
   † = υ , ζ
    where
     υ : (𝔘 is-an-upper-bound-of covering-family-for-saturated-subset 𝔘) holds
     υ (a , μ) = transport (λ V → rel-syntax (poset-of (𝒪 filt-𝒜)) (𝒞 (↓ᵢ a)) V holds) (underlying-open-is-fixed-point 𝔘) υ′
      where
       υ′ : rel-syntax (poset-of (𝒪 filt-𝒜)) (𝒞 (↓ᵢ a)) (Sublocale-Determined-By-Nucleus.j filt-𝒜 ◁-nucleus (Sublocale-Determined-By-Nucleus.underlying-open filt-𝒜 ◁-nucleus 𝔘)) holds
       υ′ = nuclei-are-monotone (𝒪 filt-𝒜) ◁-nucleus (_ , _) λ a′ p → dc a μ a′ p

     ζ : (V : upper-bound (covering-family-for-saturated-subset 𝔘)) → (𝔘 ≤[ poset-of (𝒪 Sat-𝒜) ] pr₁ V) holds
     ζ (𝔘′ , υ) a μ = υ (a , μ) a (reflexivity-of-principal-saturated-open a)

\end{code}
