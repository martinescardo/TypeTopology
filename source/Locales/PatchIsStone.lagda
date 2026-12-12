Ayberk Tosun, 23 April 2022 (date started)

Based on `ayberkt/formal-topology-in-UF`.

Moved to this new module from Locales.PatchProperties by Martin
Escardo, 12th December 2026, for the sake of efficiency.

\begin{code}[hide]

{-# OPTIONS --safe --without-K --lossy-unification #-}

open import UF.FunExt
open import UF.PropTrunc
open import UF.Size

\end{code}

\begin{code}[hide]

module Locales.PatchIsStone
        (pt : propositional-truncations-exist)
        (fe : Fun-Ext)
        (sr : Set-Replacement pt) where

open import Locales.AdjointFunctorTheoremForFrames pt fe
open import Locales.CharacterisationOfContinuity pt fe
open import Locales.Clopen      pt fe sr
open import Locales.CompactRegular pt fe using (∨-is-scott-continuous)
open import Locales.Compactness.Definition pt fe
open import Locales.Complements pt fe
open import Locales.ContinuousMap.Definition pt fe
open import Locales.ContinuousMap.FrameHomomorphism-Definition pt fe
open import Locales.ContinuousMap.FrameHomomorphism-Properties pt fe
open import Locales.Frame pt fe
open import Locales.HeytingImplication pt fe
open import Locales.Sublocale.Nucleus pt fe
open import Locales.PatchLocale pt fe sr
open import Locales.PatchProperties pt fe sr
open import Locales.PerfectMaps pt fe
open import Locales.Regular pt fe sr
open import Locales.SmallBasis pt fe sr
open import Locales.Spectrality.SpectralLocale pt fe
open import Locales.Spectrality.SpectralMap    pt fe
open import Locales.Stone pt fe sr
open import Locales.StoneImpliesSpectral pt fe sr
open import Locales.ZeroDimensionality pt fe sr
open import MLTT.List hiding ([_])
open import MLTT.Spartan hiding (𝟚)
open import Slice.Family
open import UF.EquivalenceExamples
open import UF.Logic
open import UF.SubtypeClassifier

open AllCombinators pt fe
open ContinuousMaps
open FrameHomomorphismProperties
open FrameHomomorphisms hiding (fun)
open Locale
open PropositionalTruncation pt

\end{code}

\begin{code}

module PatchIsStoneᴰ (X : Locale (𝓤 ⁺) 𝓤 𝓤) (σᴰ : spectralᴰ X) where

 open BasisOfPatch X σᴰ
 open PatchConstruction X σ using (_≼_; ⋁ₙ) renaming (Patch to Patch-X)
 open SmallPatchConstruction X σᴰ renaming (SmallPatch to Patchₛ-X)
 open PatchStoneᴰ X σᴰ using (patchₛ-is-compact)

 ℬ-patch-consists-of-clopens : consists-of-clopens (𝒪 Patch-X) ℬ-patch holds
 ℬ-patch-consists-of-clopens (k , l) = (𝔬 k ∨[ 𝒪 Patch-X ] 𝔠 l) , ※
  where
   open PatchComplementation X σᴰ

   † : is-boolean-complement-of (𝒪 Patch-X) (𝔠 k) (𝔬 k) holds
   † = closed-complements-open (ℬ [ k ]) (𝕜 k)

   ‡ : is-boolean-complement-of (𝒪 Patch-X) (𝔬 l) (𝔠 l) holds
   ‡ = open-complements-closed (ℬ [ l ]) (𝕜 l)

   ※ : is-boolean-complement-of
        (𝒪 Patch-X)
        (𝔬 k ∨[ 𝒪 Patch-X ] 𝔠 l)
        (𝔠 k ∧[ 𝒪 Patch-X ] 𝔬 l) holds
   ※ = ∧-complement (𝒪 Patch-X) † ‡

 patch-is-compact : is-compact Patch-X holds
 patch-is-compact S δ p = ∥∥-rec ∃-is-prop γ (patchₛ-is-compact S ζ †)
  where
   γ : (Σ i ꞉ index S , (𝟏[ 𝒪 Patchₛ-X ] ≼ᵏ (S [ i ])) holds)
     → ∃ i ꞉ index S , (𝟏[ 𝒪 Patch-X ] ≼ (S [ i ])) holds
   γ (i , q) = ∣ i , ≼ᵏ-implies-≼ 𝟏[ 𝒪 Patch-X ] (S [ i ]) q ∣

   ζ : is-directed (𝒪 Patchₛ-X) S holds
   ζ = pr₁ δ , †
    where
     † : (i j : index S) → (Ǝ k ꞉ index S , (((S [ i ]) ≼ᵏ (S [ k ]))
                                           ∧ ((S [ j ]) ≼ᵏ (S [ k ]))) holds) holds
     † i j = ∥∥-rec ∃-is-prop ‡ (pr₂ δ i j)
      where
       ‡ : _
       ‡ (k , φ , ψ) = ∣ k
                       , ≼-implies-≼ᵏ (S [ i ]) (S [ k ]) φ
                       , ≼-implies-≼ᵏ (S [ j ]) (S [ k ]) ψ ∣

   † : (𝟏[ 𝒪 Patch-X ] ≼ᵏ ⋁ₙ S) holds
   † = ≼-implies-≼ᵏ 𝟏[ 𝒪 Patch-X ] (⋁ₙ S) p

 ℬ-patch-β↑ : directed-basis-forᴰ (𝒪 Patch-X) ℬ-patch-↑
 ℬ-patch-β↑ U = pr₁ Σ-assoc (β↑ U , δ)
  where
   β↑ : is-basis-for (𝒪 Patch-X) (directify (𝒪 Patch-X) ℬ-patch)
   β↑ = directified-basis-is-basis (𝒪 Patch-X) ℬ-patch ℬ-is-basis-for-patch

   δ : is-directed (𝒪 Patch-X) ⁅ ℬ-patch-↑ [ j ] ∣ j ε pr₁ (β↑ U) ⁆ holds
   δ = covers-of-directified-basis-are-directed
        (𝒪 Patch-X)
        ℬ-patch
        ℬ-is-basis-for-patch
        U

 patch-zero-dimensionalᴰ : zero-dimensionalᴰ (𝒪 Patch-X)
 patch-zero-dimensionalᴰ = ℬ-patch-↑ , ℬ-patch-β↑ , †
  where
   †  : consists-of-clopens (𝒪 Patch-X) ℬ-patch-↑ holds
   † []       = 𝟎-is-clopen (𝒪 Patch-X)
   † (i ∷ is) = clopens-are-closed-under-∨ (𝒪 Patch-X) (ℬ-patch [ i ]) (ℬ-patch-↑ [ is ]) (ℬ-patch-consists-of-clopens i) († is)

 patch-zero-dimensional : is-zero-dimensional (𝒪 Patch-X) holds
 patch-zero-dimensional = ∣ patch-zero-dimensionalᴰ ∣

\end{code}

\begin{code}

{--

module PatchStone (X : Locale (𝓤 ⁺) 𝓤 𝓤) (σ : is-spectral X holds) where

 open PatchConstruction X σ renaming (Patch to Patch-X)

 patch-is-stone : is-stone Patch-X holds
 patch-is-stone = ∥∥-rec (holds-is-prop (is-stone (𝒪 Patch-X))) γ σ
  where
   γ : spectralᴰ X → is-stone Patch-X holds
   γ σᴰ = let
           open PatchStoneᴰ X σᴰ
          in
           patch-is-compact , patch-zero-dimensional

 patch-is-spectral : is-spectral (𝒪 Patch-X) holds
 patch-is-spectral = stone-locales-are-spectral (𝒪 Patch-X) patch-is-stone

--}

\end{code}
