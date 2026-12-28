Martin Escardo, 4th April 2022

See the 2018 file OrdinalBrouwerCodesVariationInterpretations for discussion.

We interpret Brouwer ordinal codes as ordinals in four ways and relate
them.

Only ⟦_⟧₀ and ⟦_⟧₂ and the comparisons use the assumptions of this
module. The other two interpretations need function extensionality
alone, and ⟦_⟧₁ is repeated under the name Κ in the module
Ordinals.BrouwerCodesDiscreteAndCompactInterpretations.

\begin{code}

{-# OPTIONS --safe --without-K --lossy-unification #-}

open import UF.Univalence
open import UF.PropTrunc
open import UF.Size

module Ordinals.BrouwerCodesInterpretations
        (ua : Univalence)
        (pt : propositional-truncations-exist)
        (sr : Set-Replacement pt)
       where

open import UF.FunExt
open import UF.Subsingletons
open import UF.UA-FunExt

private
 fe : FunExt
 fe = Univalence-gives-FunExt ua

 fe' : Fun-Ext
 fe' {𝓤} {𝓥} = fe 𝓤 𝓥

 pe : Prop-Ext
 pe = Univalence-gives-Prop-Ext ua

open PropositionalTruncation pt

open import CoNaturals.Type
open import MLTT.Spartan
open import Notation.CanonicalMap
open import Ordinals.AdditionProperties ua
open import Ordinals.Arithmetic fe
open import Ordinals.BrouwerCodes
open import Ordinals.Fin
open import Ordinals.Injectivity
open import Ordinals.Maps
open import Ordinals.Omega ua pt sr
open import Ordinals.OrdinalOfOrdinals ua
open import Ordinals.OrdinalOfOrdinalsSuprema ua
open import Ordinals.ToppedAdditionProperties ua
open import Ordinals.ToppedArithmetic fe
open import Ordinals.ToppedType fe
open import Ordinals.TrichotomousArithmetic fe
open import Ordinals.TrichotomousType fe
open import Ordinals.Type
open import Ordinals.Underlying
open import Taboos.LPO
open import TypeTopology.CompactTypes
open import TypeTopology.SigmaDiscrete
open import TypeTopology.SquashedSum fe
open import TypeTopology.TotallySeparated
open import UF.DiscreteAndSeparated
open import UF.Retracts

open ordinals-injectivity fe
open suprema pt sr

private
 extension : (ℕ → Ordinal 𝓤₀) → (ℕ∞ → Ordinal 𝓤₀)
 extension α = α ↗ (embedding-ℕ-to-ℕ∞ fe')

\end{code}

The first interpretation is the intended one, and we call it the
standard interpretation. It gives ordinals that are not trichotomous
in general, as shown in the module Ordinals.FailureOfTrichotomy.

\begin{code}

⟦_⟧₀ : B → Ordinal 𝓤₀
⟦ Z   ⟧₀ = 𝟘ₒ
⟦ S b ⟧₀ = ⟦ b ⟧₀ +ₒ 𝟙ₒ
⟦ L b ⟧₀ = sup (λ i → ⟦ b i ⟧₀)

\end{code}

Added by Martin Escardo 2nd September 2026.

They are not compact in general either, as the ordinal ω is in the
range of the standard interpretation, and the compactness of ω amounts
to LPO.

\begin{code}

finite-code : ℕ → B
finite-code 0        = Z
finite-code (succ n) = S (finite-code n)

⟦finite-code⟧₀ : (n : ℕ) → ⟦ finite-code n ⟧₀ ＝ Fin-ordinal n
⟦finite-code⟧₀ 0        = (Fin-ordinal-zero ua)⁻¹
⟦finite-code⟧₀ (succ n) =
 ⟦ finite-code n ⟧₀ +ₒ 𝟙ₒ ＝⟨ ap (_+ₒ 𝟙ₒ) (⟦finite-code⟧₀ n) ⟩
 Fin-ordinal n +ₒ 𝟙ₒ      ＝⟨ (Fin-ordinal-succ' ua n)⁻¹ ⟩
 Fin-ordinal (succ n)     ∎

ω-is-a-standard-interpretation : ⟦ L finite-code ⟧₀ ＝ ω
ω-is-a-standard-interpretation =
 sup (λ n → ⟦ finite-code n ⟧₀) ＝⟨ ap sup (dfunext fe' ⟦finite-code⟧₀) ⟩
 sup (λ n → Fin-ordinal n)      ＝⟨ ω-is-sup-of-Fin ⁻¹ ⟩
 ω                              ∎

⟦_⟧₀-compact-gives-LPO : ((b : B) → is-compact ⟨ ⟦ b ⟧₀ ⟩) → LPO
⟦_⟧₀-compact-gives-LPO κ = compact-ℕ-gives-LPO fe'
                            (transport
                              (λ - → is-compact ⟨ - ⟩)
                              ω-is-a-standard-interpretation
                              (κ (L finite-code)))

\end{code}

End of addition.

The second interpretation is into topped ordinals. It enlarges, in
some sense, the first interpretation, so that we get bigger, and,
importantly for our purposes, compact totally separated ordinals.

\begin{code}

⟦_⟧₁ : B → Ordinalᵀ 𝓤₀
⟦ Z   ⟧₁ = 𝟙ᵒ
⟦ S b ⟧₁ = ⟦ b ⟧₁ +ᵒ 𝟙ᵒ
⟦ L b ⟧₁ = ∑¹ (λ i → ⟦ b i ⟧₁)

⟦_⟧₁-is-compact∙ : (b : B) → is-compact∙ ⟨ ⟦ b ⟧₁ ⟩
⟦ Z   ⟧₁-is-compact∙ = 𝟙-is-compact∙
⟦ S b ⟧₁-is-compact∙ = Σ-is-compact∙ 𝟙+𝟙-is-compact∙
                        (dep-cases
                          (λ _ → ⟦ b ⟧₁-is-compact∙)
                          (λ _ → 𝟙-is-compact∙))
⟦ L b ⟧₁-is-compact∙ = Σ¹-compact∙
                         (λ i → ⟨ ⟦ b i ⟧₁ ⟩)
                         (λ i → ⟦ b i ⟧₁-is-compact∙)

⟦_⟧₁-is-totally-separated : (b : B) → is-totally-separated ⟨ ⟦ b ⟧₁ ⟩
⟦ Z   ⟧₁-is-totally-separated = 𝟙-is-totally-separated
⟦ S b ⟧₁-is-totally-separated = Σ-is-totally-separated-if-index-type-is-discrete
                                 (𝟙 + 𝟙)
                                 (λ x → ⟨ cases (λ _ → ⟦ b ⟧₁) (λ _ → 𝟙ᵒ) x ⟩)
                                 (+-is-discrete 𝟙-is-discrete 𝟙-is-discrete)
                                 (λ {(inl ⋆) → ⟦ b ⟧₁-is-totally-separated ;
                                     (inr ⋆) → 𝟙-is-totally-separated})
⟦ L b ⟧₁-is-totally-separated = Σ¹-is-totally-separated
                                  (λ i → ⟨ ⟦ b i ⟧₁ ⟩)
                                  (λ i → ⟦ b i ⟧₁-is-totally-separated)

\end{code}

The third interpretation enlarges the first one in a different way. It
gives compact ordinals, which are not totally separated in general,
as shown in the module Ordinals.FailureOfTotalSeparatedness.

\begin{code}

⟦_⟧₂ : B → Ordinal 𝓤₀
⟦ Z   ⟧₂ = 𝟙ₒ
⟦ S b ⟧₂ = ⟦ b ⟧₂ +ₒ 𝟙ₒ
⟦ L b ⟧₂ = sup (extension (λ i → ⟦ b i ⟧₂))

⟦_⟧₂-is-compact∙ : (b : B) → is-compact∙ ⟨ ⟦ b ⟧₂ ⟩
⟦ Z   ⟧₂-is-compact∙ = 𝟙-is-compact∙
⟦ S b ⟧₂-is-compact∙ = +-is-compact∙ ⟦ b ⟧₂-is-compact∙ (𝟙-is-compact∙)
⟦ L b ⟧₂-is-compact∙ = codomain-of-surjection-is-compact∙ pt
                        (sum-to-sup (extension (λ i → ⟦ b i ⟧₂)))
                        (sum-to-sup-is-surjection (extension (λ i → ⟦ b i ⟧₂)))
                        (Σ¹-compact∙
                           (λ i → ⟨ ⟦ b i ⟧₂ ⟩)
                           (λ i → ⟦ b i ⟧₂-is-compact∙ ))

\end{code}

The pointedness is absolutely essential in the above proofs by
induction, via the indirect use of micro-tychonoff in Σ¹, because a
version of micro-tychonoff without pointedness implies excluded
middle. And this is why we defined the base cases to be the ordinal 𝟙₀
rather than 𝟘₀.

And the fourth and last interpretation is into trichomotomous
ordinals, where Ordinal₃ 𝓤 is the type of trichotomous ordinals in the
universe 𝓤. We again take sums rather than sups. This interpretation
gives discrete (and hence totally separated) ordinals that are not
compact in general, as ω is in the range of the interpretation
(c.f. discussion above).

\begin{code}

⟦_⟧₃ : B → Ordinal₃ 𝓤₀
⟦ Z   ⟧₃ = 𝟘₃
⟦ S b ⟧₃ = ⟦ b ⟧₃ +₃ 𝟙₃
⟦ L b ⟧₃ = ∑³ ω₃ (λ i → ⟦ b i ⟧₃)

⟦_⟧₃-is-discrete : (b : B) → is-discrete ⟨ ⟦ b ⟧₃ ⟩
⟦ Z   ⟧₃-is-discrete = 𝟘-is-discrete
⟦ S b ⟧₃-is-discrete = +-is-discrete ⟦ b ⟧₃-is-discrete 𝟙-is-discrete
⟦ L b ⟧₃-is-discrete = Σ-is-discrete ℕ-is-discrete (λ i → ⟦ b i ⟧₃-is-discrete)

⟦_⟧₃-is-totally-separated : (b : B) → is-totally-separated ⟨ ⟦ b ⟧₃ ⟩
⟦ b ⟧₃-is-totally-separated = discrete-types-are-totally-separated
                               ⟦ b ⟧₃-is-discrete
\end{code}

The code L (λ _ → S Z) is the promised witness. It is interpreted as
an ordinal whose underlying type has ℕ as a retract, and so its
compactness amounts to LPO.

\begin{code}

⟦_⟧₃-compact-gives-LPO : ((b : B) → is-compact ⟨ ⟦ b ⟧₃ ⟩) → LPO
⟦_⟧₃-compact-gives-LPO κ = compact-ℕ-gives-LPO fe'
                            (retract-is-compact ρ (κ (L (λ _ → S Z))))
 where
  ρ : retract ℕ of ⟨ ⟦ L (λ _ → S Z) ⟧₃ ⟩
  ρ = pr₁ , (λ n → n , inr ⋆) , (λ n → refl)

\end{code}

Added by Martin Escardo, 10th November 2026.

The least element property for complemented subsets of the standard
and of the trichotomous interpretations gives LPO, because in both of
them the ordinal ω + 1 is the interpretation of a code, and the least
element property of ω + 1 amounts to LPO, by
Ordinals.Closure.succₒ-ω-least-roots-gives-LPO.

\begin{code}

open import Ordinals.Closure fe
 using (succₒ-ω-least-roots-gives-LPO ; ≃ₒ-gives-has-least-roots)
open import Ordinals.Equivalence
open import Ordinals.InfProperty using (has-least-roots)
open import UF.Equiv using (qinvs-are-equivs)

⟦_⟧₀-least-roots-gives-LPO
 : ((b : B) → has-least-roots (underlying-weak-order ⟦ b ⟧₀))
 → LPO
⟦_⟧₀-least-roots-gives-LPO h
 = succₒ-ω-least-roots-gives-LPO
    (transport
      (λ - → has-least-roots (underlying-weak-order (- +ₒ 𝟙ₒ)))
      ω-is-a-standard-interpretation
      (h (S (L finite-code))))

\end{code}

For the trichotomous interpretation, the code S (L (λ _ → S Z)) is
interpreted as the sum over ω of the constant family at 𝟘ₒ +ₒ 𝟙ₒ,
followed by a top point, which is order equivalent to ω + 1.

\begin{code}

trichotomous-interpretation-of-ω+𝟙
 : [ ⟦ S (L (λ _ → S Z)) ⟧₃ ] ≃ₒ (ω +ₒ 𝟙ₒ)
trichotomous-interpretation-of-ω+𝟙
 = f ,
   f-is-order-preserving ,
   qinvs-are-equivs f (g , η , ε) ,
   g-is-order-preserving
 where
  α : Ordinal 𝓤₀
  α = [ ⟦ S (L (λ _ → S Z)) ⟧₃ ]

  f : ⟨ α ⟩ → ℕ + 𝟙
  f (inl (n , _)) = inl n
  f (inr ⋆)       = inr ⋆

  g : ℕ + 𝟙 → ⟨ α ⟩
  g (inl n) = inl (n , inr ⋆)
  g (inr ⋆) = inr ⋆

  η : g ∘ f ∼ id
  η (inl (n , inl x)) = 𝟘-elim x
  η (inl (n , inr ⋆)) = refl
  η (inr ⋆)           = refl

  ε : f ∘ g ∼ id
  ε (inl n) = refl
  ε (inr ⋆) = refl

  f-is-order-preserving : is-order-preserving α (ω +ₒ 𝟙ₒ) f
  f-is-order-preserving (inl (n , inl x)) y l = 𝟘-elim x
  f-is-order-preserving (inl (n , inr ⋆)) (inl (m , inl x)) l = 𝟘-elim x
  f-is-order-preserving (inl (n , inr ⋆)) (inl (m , inr ⋆)) (inl l) = l
  f-is-order-preserving (inl (n , inr ⋆)) (inl (m , inr ⋆)) (inr (refl , l))
   = 𝟘-elim l
  f-is-order-preserving (inl (n , inr ⋆)) (inr ⋆) l = ⋆
  f-is-order-preserving (inr ⋆) (inl y) l = 𝟘-elim l
  f-is-order-preserving (inr ⋆) (inr ⋆) l = 𝟘-elim l

  g-is-order-preserving : is-order-preserving (ω +ₒ 𝟙ₒ) α g
  g-is-order-preserving (inl n) (inl m) l = inl l
  g-is-order-preserving (inl n) (inr ⋆) l = ⋆
  g-is-order-preserving (inr ⋆) (inl m) l = 𝟘-elim l
  g-is-order-preserving (inr ⋆) (inr ⋆) l = 𝟘-elim l

⟦_⟧₃-least-roots-gives-LPO
 : ((b : B) → has-least-roots (underlying-weak-order [ ⟦ b ⟧₃ ]))
 → LPO
⟦_⟧₃-least-roots-gives-LPO h
 = succₒ-ω-least-roots-gives-LPO
    (≃ₒ-gives-has-least-roots
      [ ⟦ S (L (λ _ → S Z)) ⟧₃ ]
      (ω +ₒ 𝟙ₒ)
      trichotomous-interpretation-of-ω+𝟙
      (h (S (L (λ _ → S Z)))))

\end{code}

End of addition.

We'll prove the following inequalities, where the arrows represent the
relation _⊴_ on ordinals, under the assumption of excluded middle:

 ⟦ b ⟧₀ → ⟦ b ⟧₃
   ↓        ↓
 ⟦ b ⟧₂ → ⟦ b ⟧₁

The successor function on ordinals is not necessarily monotone, but it
is if excluded middle holds.

\begin{code}

open import UF.ClassicalLogic
open import Ordinals.SupSum ua

comparison₀₃ : Excluded-Middle → (b : B) → ⟦ b ⟧₀ ⊴ [ ⟦ b ⟧₃ ]
comparison₀₃ em Z     = ⊴-refl 𝟘ₒ
comparison₀₃ em (S b) = succ-monotone em ⟦ b ⟧₀ [ ⟦ b ⟧₃ ] (comparison₀₃ em b)
comparison₀₃ em (L b) = IV
 where
  I : (i : ℕ) → ⟦ b i ⟧₀ ⊴ [ ⟦ b i ⟧₃ ]
  I i = comparison₀₃ em (b i)

  II : sup (λ i → ⟦ b i ⟧₀) ⊴ sup (λ i → [ ⟦ b i ⟧₃ ])
  II = sup-monotone (λ i → ⟦ b i ⟧₀) (λ i → [ ⟦ b i ⟧₃ ]) I

  III : sup (λ i → [ ⟦ b i ⟧₃ ])  ⊴ [ ∑³ ω₃ (λ i → ⟦ b i ⟧₃) ]
  III = sup-bounded-by-sum₃ em pt sr _ _

  IV : sup (λ i → ⟦ b i ⟧₀) ⊴ [ ∑³ ω₃ (λ i → ⟦ b i ⟧₃) ]
  IV = ⊴-trans _ _ _ II III

comparison₀₂ : EM 𝓤₁ → (b : B) → ⟦ b ⟧₀ ⊴ ⟦ b ⟧₂
comparison₀₂ em Z     = 𝟘ₒ-least-⊴ 𝟙ₒ
comparison₀₂ em (S b) = succ-monotone em ⟦ b ⟧₀ ⟦ b ⟧₂ (comparison₀₂ em b)
comparison₀₂ em (L b) = VI
 where
  I : (n : ℕ) → ⟦ b n ⟧₀ ⊴ ⟦ b n ⟧₂
  I n = comparison₀₂ em (b n)

  II : (n : ℕ) → extension (λ i → ⟦ b i ⟧₂) (ℕ-to-ℕ∞ n) ＝ ⟦ b n ⟧₂
  II n = ↗-property (ua 𝓤₀) (λ i → ⟦ b i ⟧₂) (embedding-ℕ-to-ℕ∞ fe') n

  III : (n : ℕ) → ⟦ b n ⟧₀ ⊴ extension (λ i → ⟦ b i ⟧₂) (ℕ-to-ℕ∞ n)
  III n = transport (⟦_⟧₀ (b n) ⊴_) ((II n)⁻¹) (I n)

  IV : sup (λ i → ⟦ b i ⟧₀) ⊴ sup (extension (λ i → ⟦ b i ⟧₂) ∘ ℕ-to-ℕ∞)
  IV = sup-monotone _ _ III

  V : sup (extension (λ i → ⟦ b i ⟧₂) ∘ ℕ-to-ℕ∞)
    ⊴ sup (extension (λ i → ⟦ b i ⟧₂))
  V = sup-is-lower-bound-of-upper-bounds _ _
       (λ n → sup-is-upper-bound _ (ℕ-to-ℕ∞ n))

  VI : sup (λ i → ⟦ b i ⟧₀) ⊴ sup (extension (λ i → ⟦ b i ⟧₂))
  VI = ⊴-trans _ _ _ IV V

comparison₂₁ : Excluded-Middle → (b : B) → ⟦ b ⟧₂ ⊴ [ ⟦ b ⟧₁ ]
comparison₂₁ em Z     = ⊴-refl 𝟙ₒ
comparison₂₁ em (S b) = III
 where
  I : (⟦ b ⟧₂ +ₒ 𝟙ₒ) ⊴ ([ ⟦ b ⟧₁ ] +ₒ 𝟙ₒ)
  I = succ-monotone em (⟦ b ⟧₂) [ ⟦ b ⟧₁ ] (comparison₂₁ em b)

  II : [ ⟦ b ⟧₁ +ᵒ 𝟙ᵒ ] ＝ ([ ⟦ b ⟧₁ ] +ₒ 𝟙ₒ)
  II = alternative-plus (⟦ b ⟧₁) 𝟙ᵒ

  III : (⟦ b ⟧₂ +ₒ 𝟙ₒ) ⊴ [ ⟦ b ⟧₁ +ᵒ 𝟙ᵒ ]
  III = transport⁻¹ ((⟦ b ⟧₂ +ₒ 𝟙ₒ) ⊴_) II I

comparison₂₁ em (L b) = V
 where
  α : ℕ∞ → Ordinal 𝓤₀
  α = extension (λ i → ⟦ b i ⟧₂)

  β : ℕ∞ → Ordinal 𝓤₀
  β = extension (λ i → [ ⟦ b i ⟧₁ ])

  τ : ℕ∞ → Ordinalᵀ 𝓤₀
  τ = topped-ordinals-injectivity._↗_ fe
       (λ i → ⟦ b i ⟧₁)
       (embedding-ℕ-to-ℕ∞ fe')

  I : (i : ℕ) →  ⟦ b i ⟧₂ ⊴ [ ⟦ b i ⟧₁ ]
  I i = comparison₂₁ em (b i)

  II : (u : ℕ∞) → α u ⊴ β u
  II = ordinals-injectivity-order.↗-preserves-⊴ ua (embedding-ℕ-to-ℕ∞ fe') _ _ I

  III : sup α ⊴ sup β
  III = sup-monotone α β II

  IV : sup β ⊴ [ ∑ ℕ∞ᵒ τ ]
  IV = sup-bounded-by-sumᵀ em pt sr ℕ∞ᵒ τ

  V : sup α ⊴ [ ∑ ℕ∞ᵒ τ ]
  V = ⊴-trans _ _ _ III IV

map₃₁ : (b : B) → ⟨ ⟦ b ⟧₃ ⟩ → ⟨ ⟦ b ⟧₁ ⟩
map₃₁ Z     x = unique-from-𝟘 x
map₃₁ (S b) (inl x) = inl ⋆ , map₃₁ b x
map₃₁ (S b) (inr x) = inr ⋆ , ⋆
map₃₁ (L b) (i , x) = ℕ-to-ℕ∞ i , f
 where
  f : ((j , p) : fiber ℕ-to-ℕ∞ (ℕ-to-ℕ∞ i)) → ⟨ ⟦ b j ⟧₁ ⟩
  f (j , p) = transport⁻¹ (λ - → ⟨ ⟦ b - ⟧₁ ⟩) (ℕ-to-ℕ∞-lc p) (map₃₁ (b i) x)

map₃₁-is-order-preserving : (b : B)
                          → is-order-preserving [ ⟦ b ⟧₃ ] [ ⟦ b ⟧₁ ] (map₃₁ b)
map₃₁-is-order-preserving Z     x       y       l = 𝟘-elim x
map₃₁-is-order-preserving (S b) (inr x) (inl y) l = 𝟘-elim l
map₃₁-is-order-preserving (S b) (inr x) (inr y) l = 𝟘-elim l
map₃₁-is-order-preserving (S b) (inl x) (inl y) l =
 inr (refl , (map₃₁-is-order-preserving b x y l))
map₃₁-is-order-preserving (S b) (inl x) (inr y) ⋆ = inl ⋆
map₃₁-is-order-preserving (L b) (i , x) (j , y) (inl l) =
 inl (ℕ-to-ℕ∞-order-preserving i j l)
map₃₁-is-order-preserving (L b) (i , x) (j , y) (inr (refl , m)) =
 inr (refl , (i , refl) , γ)
 where
  IH : map₃₁ (b i) x ≺⟨ ⟦ b i ⟧₁ ⟩ map₃₁ (b i) y
  IH = map₃₁-is-order-preserving (b i) x y m

  γ : transport⁻¹ (λ - → ⟨ ⟦ b - ⟧₁ ⟩) (ℕ-to-ℕ∞-lc refl) (map₃₁ (b i) x)
    ≺⟨ ⟦ b i ⟧₁ ⟩
      transport⁻¹ (λ - → ⟨ ⟦ b - ⟧₁ ⟩) (ℕ-to-ℕ∞-lc refl) (map₃₁ (b i) y)
  γ = transport⁻¹
       (λ r → transport⁻¹ (λ - → ⟨ ⟦ b - ⟧₁ ⟩) r (map₃₁ (b i) x) ≺⟨ ⟦ b i ⟧₁ ⟩
              transport⁻¹ (λ - → ⟨ ⟦ b - ⟧₁ ⟩) r (map₃₁ (b i) y))
       (ℕ-to-ℕ∞-lc-refl i)
       IH

comparison₃₁ : EM 𝓤₀ → (b : B) → [ ⟦ b ⟧₃ ] ⊴ [ ⟦ b ⟧₁ ]
comparison₃₁ em b = ≼-gives-⊴ _ _
                     (EM-implies-order-preserving-gives-≼ em _ _
                       (map₃₁ b , map₃₁-is-order-preserving b))
\end{code}

This completes the promised comparisons.

Added 7th September 2026.

TODO (done below). We know from Ordinals.FailureOfTotalSeparatedness
and Ordinals.FailureOfTrichotomy that

 1. ((b : B) → ⟦ b ⟧₀ ⊴ [ ⟦ b ⟧₃ ]) → LPO

 2. ((b : B) → ⟦ b ⟧₂ ⊴ [ ⟦ b ⟧₁ ]) → ¬¬ WLPO

It is likely that the statement

 3. (b : B) → ⟦ b ⟧₀ ⊴ ⟦ b ⟧₂

implies some constructive taboo, and that the statement

 4. (b : B) → [ ⟦ b ⟧₃ ] ⊴ [ ⟦ b ⟧₁ ]

just holds constructively.

End of addition.

Added by Martin Escardo, 28th December 2026.

We complete the above TODO, confirming 3 and refuting 4. We show
in Ordinals.FailureOfComparisons that

 3. ((b : B) → ⟦ b ⟧₀ ⊴ ⟦ b ⟧₂) → LPO

 4. ((b : B) → [ ⟦ b ⟧₃ ] ⊴ [ ⟦ b ⟧₁ ]) → LPO

End of addition.

Unimportant. We also have:

\begin{code}

map₁₂ : (b : B) → ⟨ ⟦ b ⟧₁ ⟩ → ⟨ ⟦ b ⟧₂ ⟩
map₁₂ Z     x           = x
map₁₂ (S b) (inl ⋆ , x) = inl (map₁₂ b x)
map₁₂ (S b) (inr ⋆ , y) = inr ⋆
map₁₂ (L b) (u , f)     = sum-to-sup
                           (extension (λ i → ⟦ b i ⟧₂))
                           (u , g)
 where
  g : ((i , _) : fiber ℕ-to-ℕ∞ u) → ⟨ ⟦ b i ⟧₂ ⟩
  g (i , p) = map₁₂ (b i) (f (i , p))

\end{code}

TODO. Is the function map₁₂ a surjection? Probably not without
classical logic, and we know that LPO is sufficient.
