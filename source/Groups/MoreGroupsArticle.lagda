Marc Bezem, Thierry Coquand, Peter Dybjer and Martín Hötzel Escardó
3rd December 2026.

The main files linked from this file.

   Various.LawvereFPT                5th September 2018
   Ordinals.BuraliForti              21st December 2020 - 18th February 2021
   Ordinals.WellOrderTransport       23rd December 2020
   Groups.Free                       January - February 2021
   Relations.ChurchRosser            3rd February 2021
   Groups.Large                      15th February 2021
   Various.LawvereFPT-Generalized    24th - 25th June 2026
   EGroups.index                     July 2026
   Ordinals.GroupStructureGivesEM    2nd December 2026
   Groups.GroupStructureGivesEM      3rd December 2026


This is an Agda companion for the paper

   There are more groups in the next universe
   ------------------------------------------

   https://arxiv.org/abs/2612.44753v1, 28th December 2026

   Marc Bezem, Thierry Coquand, Peter Dybjer and
   Martín Hötzel Escardó

   This file is
   https://github.com/martinescardo/TypeTopology/blob/master/source/Groups/MoreGroupsArticle.lagda

This file follows the definitions, lemmas, propositions, theorems,
corollaries, examples, remarks and questions of the paper above, in
the same order and with the same numbering, including the claims that
the paper makes in its prose, so that a reader of the paper can walk
this file alongside it. The name of each entry is the number the item
has in the paper, and the comment above it is the LaTeX label of that
item.

Claims that the paper makes in running prose, outside proofs, appear
here too, under names beginning with Prose. Each of them is named in
the LaTeX source by \claim{name}, placed where the claim is made, and
the names are written out in order to the file main.claims when the
paper is typeset, so that the two lists can be compared. A claim that
is about what we do not know, rather than about the theory, is
recorded as a paragraph of prose here, since there is nothing to
formalize.

We include all HoTT/UF assumptions as module parameters. They do not
include function extensionality, because it follows from
univalence. However, the TypeTopology repository is careful to
minimize the number of assumptions for each result, and readers
interested in such foundational issues can follow the definitions
given here to find out exactly what assumptions each result uses. The
entries that use set quotients take them as a parameter, and so do
the entries that use set truncations and replacement.

\begin{code}

{-# OPTIONS --safe --without-K #-}

open import UF.FunExt
open import UF.PropTrunc
open import UF.Subsingletons
open import UF.Univalence

module Groups.MoreGroupsArticle
        (ua : Univalence)
        (pt : propositional-truncations-exist)
       where

open import MLTT.Spartan

open import UF.UA-FunExt

private
 fe : FunExt
 fe = Univalence-gives-FunExt ua

 fe' : Fun-Ext
 fe' = Univalence-gives-Fun-Ext ua

 pe : PropExt
 pe = Univalence-gives-PropExt ua

 pe' : Prop-Ext
 pe' = Univalence-gives-Prop-Ext ua

open PropositionalTruncation pt

open import MLTT.List using (List ; [])
      renaming (_∷_ to _•_ ; _++_ to _◦_)
open import Notation.Decimal
open import UF.ClassicalLogic using (EM)
open import UF.Embeddings
open import UF.Equiv hiding (_≅_)
open import UF.Retracts using (has-section)
open import UF.Sets
open import UF.Size
open import UF.SmallnessProperties
open import UF.SubtypeClassifier using (Ω)
open import UF.Truncations using (general-truncations-exist)
open import UF.TruncationLevels using (Decimal-ℕ-to-ℕ₋₂)
open import UF.UniverseEmbedding
open import UF.Universes using (universes-are-not-sets)

open import EGroups.Setoid using (Setoid ; is-setoid-map ; _≅ˢ_)
                           renaming (∣_∣ to ∣_∣ˢ)

open import Various.LawvereFPT-Generalized
             using (relational-LFPT ; module generalized-Coquand-streamlined)

open import Ordinals.Arithmetic fe using (_+ₒ_ ; 𝟘ₒ ; 𝟙ₒ ; prop-ordinal)
open import Ordinals.AdditionProperties ua
      using (+ₒ-assoc ; 𝟘ₒ-left-neutral ; 𝟘ₒ-right-neutral)
open import Ordinals.BuraliForti ua
open import Ordinals.Equivalence
open import Ordinals.Maps using (is-simulation ; is-initial-segment ;
                                 is-order-preserving ;
                                 at-most-one-simulation)
open import Ordinals.Notions using (is-well-order ; is-prop-valued ;
                                    is-transitive ; is-extensional ;
                                    is-well-founded ; is-accessible ;
                                    being-well-order-is-prop)
open import Ordinals.OrdinalOfOrdinals ua
open import Ordinals.Type
open import Ordinals.Underlying
open import Ordinals.WellOrderTransport using (transfer-structure ;
                                               resizable-order)

open import Groups.Free
open import Groups.GroupStructureGivesEM ua
open import Groups.Type renaming (⟨_⟩ to ⟪_⟫)
open import Quotient.Type using (general-set-quotients-exist ;
                                 set-quotients-exist ;
                                 large-set-quotients-exist ;
                                 are-effective ; EqRel)
open import Relations.SRTclosure using (srt-closure ; iteration ; module psrt)

import Relations.ChurchRosser

import EGroups.Free
import EGroups.Large
import EGroups.Reduction
import EGroups.Size
import EGroups.Type
import Groups.Large
import Iterative.Sets
import Iterative.Sets-Addendum
import Quotient.Effectivity
import Quotient.FromSetReplacement
import Quotient.GivesPropTrunc
import Quotient.GivesSetReplacement
import Quotient.Large
import UF.Size-TruncatedConnected

\end{code}

Section 2. Setting

Labels: Section 2 = sec:setting, Section 2.4 = sec:quotients.

The first subsection of the paper lists the types and the universes we
work with, the lifting of a type to a larger universe, and the notions
of proposition, set, embedding and equivalence. The second lists the
assumptions that the sections of the paper draw on, and has no
entries. The entries below are those of the claim of the first
subsection, of the subsection on size and of the subsection on set
quotients and replacement.

\begin{code}

-- claim lc-into-set-is-embedding
Prose-lc-into-set-is-embedding : {X : 𝓤 ̇ } {Y : 𝓥 ̇ } (f : X → Y)
                               → left-cancellable f
                               → is-set Y
                               → is-embedding f
Prose-lc-into-set-is-embedding = lc-maps-into-sets-are-embeddings

-- def:small
Definition-2-1 : 𝓤 ̇ → (𝓥 : Universe) → 𝓥 ⁺ ⊔ 𝓤 ̇
Definition-2-1 = _is_small

-- claim smallness-closure
Prose-smallness-closure : (X : 𝓤 ̇ ) → X is 𝓤 small
Prose-smallness-closure = native-size

Prose-smallness-closure' : (𝓥 : Universe) (X : 𝓤 ̇ ) → X is (𝓤 ⊔ 𝓥) small
Prose-smallness-closure' 𝓥 X = Lift 𝓥 X , Lift-≃ 𝓥 X

Prose-smallness-closure'' : (X : 𝓤 ̇ ) (𝓥 : Universe) → is-prop (X is 𝓥 small)
Prose-smallness-closure'' = being-small-is-prop ua

Prose-smallness-closure''' : (P : 𝓤 ̇ ) → is-prop P
                           → {𝓥 : Universe} → is-prop (P is 𝓥 small)
Prose-smallness-closure''' = prop-being-small-is-prop pe fe

Prose-smallness-closure-≃ : {X : 𝓤 ̇ } {Y : 𝓥 ̇ }
                          → X is 𝓦 small → X ≃ Y → Y is 𝓦 small
Prose-smallness-closure-≃ = smallness-closed-under-≃

Prose-smallness-closure-Σ : {X : 𝓤 ̇ } {A : X → 𝓥 ̇ }
                          → X is 𝓤' small
                          → ((x : X) → A x is 𝓥' small)
                          → Σ A is 𝓤' ⊔ 𝓥' small
Prose-smallness-closure-Σ = Σ-is-small

Prose-smallness-closure-∥∥ : {X : 𝓤 ̇ } → X is 𝓦 small → ∥ X ∥ is 𝓦 small
Prose-smallness-closure-∥∥ = ∥∥-is-small pt

Prose-smallness-closure-decidable : (P : 𝓤 ̇ ) → is-prop P → is-decidable P
                                  → P is 𝓥 small
Prose-smallness-closure-decidable = decidable-propositions-have-any-size

-- def:small-map
Definition-2-2 : {X : 𝓤 ̇ } {Y : 𝓥 ̇ } → (X → Y) → (𝓦 : Universe) → 𝓤 ⊔ 𝓥 ⊔ 𝓦 ⁺ ̇
Definition-2-2 = _is_small-map

-- lem:size-contravariance
Lemma-2-3 : {X : 𝓤 ̇ } {Y : 𝓥 ̇ } (f : X → Y)
          → f is 𝓦 small-map
          → Y is 𝓦 small
          → X is 𝓦 small
Lemma-2-3 = size-contravariance

-- def:general-set-quotients
Definition-2-4 : (ℓ : Universe → Universe) → 𝓤ω
Definition-2-4 = general-set-quotients-exist

Definition-2-4' : {ℓ : Universe → Universe} → general-set-quotients-exist ℓ → 𝓤ω
Definition-2-4' = are-effective

-- claim quotient-induction
Prose-quotient-induction
 : {ℓ : Universe → Universe}
   (sq : general-set-quotients-exist ℓ)
   {X : 𝓤 ̇ } (≋ : EqRel {𝓤} {𝓥} X)
   {P : general-set-quotients-exist._/_ sq X ≋ → 𝓦 ̇ }
 → ((x' : general-set-quotients-exist._/_ sq X ≋) → is-prop (P x'))
 → ((x : X) → P (general-set-quotients-exist.η/ sq ≋ x))
 → (y : general-set-quotients-exist._/_ sq X ≋) → P y
Prose-quotient-induction sq ≋ i h y =
 general-set-quotients-exist./-induction sq ≋ i h y

-- claim quotient-instances
Prose-quotient-instances-∥∥ : set-quotients-exist
                            → propositional-truncations-exist
Prose-quotient-instances-∥∥ sq =
 Quotient.GivesPropTrunc.propositional-truncations-from-set-quotients sq fe'

Prose-quotient-instances : (sq : set-quotients-exist) → are-effective sq
Prose-quotient-instances = Quotient.Effectivity.effectivity fe' pe'

Prose-quotient-instances' : large-set-quotients-exist
Prose-quotient-instances' = Quotient.Large.large-set-quotients pt fe' pe'

Prose-quotient-instances''
 : are-effective (Quotient.Large.large-set-quotients pt fe' pe')
Prose-quotient-instances'' =
 Quotient.Large.large-effective-set-quotients pt fe' pe'

Prose-quotient-instances''' : Set-Replacement pt → set-quotients-exist
Prose-quotient-instances''' =
 Quotient.FromSetReplacement.set-quotients-from-set-replacement pt fe' pe'

Prose-quotient-instances'''' : (sq : set-quotients-exist) → Set-Replacement pt
Prose-quotient-instances'''' sq =
 Quotient.GivesSetReplacement.set-replacement-from-set-quotients-and-prop-trunc
  sq pt

\end{code}

The claim quotient-instances also says that the set quotients obtained
from set replacement are effective, which is
set-replacement-gives-effective-set-quotients of
Quotient.FromSetReplacement. There is no entry for it here, because
the type of that entry names the quotients it is about, and deciding
the type costs more time than the rest of this file together.

Section 3. More types in the next universe

Labels: Section 3 = sec:more-types.

Corollary 3.3 has two entries. The first follows the proof of the paper,
from the module generalized-Coquand-streamlined, and the second is
universes-are-large of UF.Size, which is proved from the older file
Various.LawvereFPT.

Labels: Corollary 3.3 = cor:universe-no-copy.

\begin{code}

-- claim lift-is-a-copy
Prose-lift-is-a-copy : (𝓥 : Universe) (X : 𝓤 ̇ ) → Lift 𝓥 X ≃ X
Prose-lift-is-a-copy = Lift-≃

-- lem:lawvere-retract
Lemma-3-1 : {A : 𝓤 ̇ } {X : 𝓥 ̇ }
            (_≈_ : X → X → 𝓦 ̇ )
            (r : A → (A → X))
            (s : (A → X) → A)
          → ((g : A → X) (a : A) → r (s g) a ≈ g a)
          → (f : X → X) → Σ x ꞉ X , x ≈ f x
Lemma-3-1 {𝓤} {𝓥} {𝓦} {A} {X} = relational-LFPT A X

-- lem:universe-not-retract
Lemma-3-2 : (A : 𝓤 ̇ ) (S : 𝓤 ̇ → A) (T : A → 𝓤 ̇ )
          → ¬ ((X : 𝓤 ̇ ) → T (S X) ≃ X)
Lemma-3-2 A S T = generalized-Coquand-streamlined.Lemma₂ A T S

-- cor:universe-no-copy
Corollary-3-3 : ¬ ((𝓤 ̇ ) is 𝓤 small)
Corollary-3-3 (X , e) = generalized-Coquand-streamlined.Theorem (X , ≃-sym e)

Corollary-3-3' : ¬ ((𝓤 ̇ ) is 𝓤 small)
Corollary-3-3' = universes-are-large

-- def:universe-embedding
Definition-3-4 : (𝓤 ̇ → 𝓥 ̇ ) → 𝓤 ⁺ ⊔ 𝓥 ̇
Definition-3-4 = is-universe-embedding

-- claim lift-is-universe-embedding
Prose-lift-is-universe-embedding : (𝓥 : Universe)
                                 → is-universe-embedding (Lift {𝓤} 𝓥)
Prose-lift-is-universe-embedding = Lift-is-universe-embedding

-- claim universe-embeddings-unique
Prose-universe-embeddings-unique : (f g : 𝓤 ̇ → 𝓥 ̇ )
                                 → is-universe-embedding f
                                 → is-universe-embedding g
                                 → f ＝ g
Prose-universe-embeddings-unique = at-most-one-universe-embedding ua

Prose-universe-embeddings-unique' : (𝓤 𝓥 : Universe) (f : 𝓤 ̇ → 𝓥 ̇ )
                                  → is-universe-embedding f
                                  → is-embedding f
Prose-universe-embeddings-unique' = universe-embeddings-are-embeddings ua

\end{code}

The paper proves the following from the fact that no universe has a
copy in itself, and so without univalence, whereas the proof in
TypeTopology applies the section to the type of ordinals and uses that
the type of ordinals is large, which needs univalence. The pointer of
the paper says so. We give the univalence-free proof here, in the
paper's form, and record the four entries of TypeTopology after it.

\begin{code}

-- thm:universe-embedding-no-section
Theorem-3-5 : (f : 𝓤 ̇ → 𝓤 ⁺ ̇ )
            → is-universe-embedding f
            → ¬ has-section f
Theorem-3-5 {𝓤} f i (s , η) = universes-are-large (X , e)
 where
  X : 𝓤 ̇
  X = s (𝓤 ̇ )

  p : f X ＝ (𝓤 ̇ )
  p = η (𝓤 ̇ )

  e : X ≃ (𝓤 ̇ )
  e = transport (X ≃_) p (≃-sym (i X))

Theorem-3-5' : (f : 𝓤 ̇ → 𝓤 ⁺ ̇ )
             → is-universe-embedding f
             → ¬ is-equiv f
Theorem-3-5' f i j = Theorem-3-5 f i (equivs-have-sections f j)

Theorem-3-5'' : ¬ has-section (Lift {𝓤} (𝓤 ⁺))
Theorem-3-5'' = Theorem-3-5 (Lift _) (Lift-is-universe-embedding _)

Theorem-3-5''' : ¬ is-equiv (Lift {𝓤} (𝓤 ⁺))
Theorem-3-5''' = Theorem-3-5' (Lift _) (Lift-is-universe-embedding _)

Theorem-3-5-ua : (f : 𝓤 ̇ → 𝓤 ⁺ ̇ )
               → is-universe-embedding f
               → ¬ has-section f
Theorem-3-5-ua = successive-universe-embeddings-dont-have-sections

Theorem-3-5-ua' : (f : 𝓤 ̇ → 𝓤 ⁺ ̇ )
                → is-universe-embedding f
                → ¬ is-equiv f
Theorem-3-5-ua' = successive-universe-embeddings-are-not-equivs

Theorem-3-5-ua'' : ¬ has-section (Lift {𝓤} (𝓤 ⁺))
Theorem-3-5-ua'' = Lift-doesnt-have-section

Theorem-3-5-ua''' : ¬ is-equiv (Lift {𝓤} (𝓤 ⁺))
Theorem-3-5-ua''' = Lift-is-not-equiv

\end{code}

Section 4. More sets in the next universe

Labels: Section 4 = sec:more-sets,
Section 4.4 = sec:iterative-sets,
Section 4.5 = sec:set-truncation-of-universe.

\begin{code}

-- claim universe-not-a-set
Prose-universe-not-a-set : ¬ is-set (𝓤 ̇ )
Prose-universe-not-a-set {𝓤} = universes-are-not-sets (ua 𝓤)

-- def:ordinal
Definition-4-1 : (𝓤 : Universe) → 𝓤 ⁺ ̇
Definition-4-1 = Ordinal

Definition-4-1' : {X : 𝓤 ̇ } → (X → X → 𝓥 ̇ ) → 𝓤 ⊔ 𝓥 ̇
Definition-4-1' _<_ = is-well-order _<_

-- claim underlying-type-is-set
Prose-underlying-type-is-set : (α : Ordinal 𝓤) → is-set ⟨ α ⟩
Prose-underlying-type-is-set = underlying-type-is-set fe

-- claim being-well-order-is-prop
Prose-being-well-order-is-prop : {X : 𝓤 ̇ } (_<_ : X → X → 𝓥 ̇ )
                               → is-prop (is-well-order _<_)
Prose-being-well-order-is-prop _<_ = being-well-order-is-prop _<_ fe

-- def:ordinal-equivalence
Definition-4-2 : Ordinal 𝓤 → Ordinal 𝓥 → 𝓤 ⊔ 𝓥 ̇
Definition-4-2 = _≃ₒ_

-- def:simulation
Definition-4-3 : (α : Ordinal 𝓤) (β : Ordinal 𝓥) → (⟨ α ⟩ → ⟨ β ⟩) → 𝓤 ⊔ 𝓥 ̇
Definition-4-3 = is-simulation

-- claim simulations-compose
Prose-simulations-compose : (α : Ordinal 𝓤) (β : Ordinal 𝓥) (γ : Ordinal 𝓦)
                          → α ⊴ β → β ⊴ γ → α ⊴ γ
Prose-simulations-compose = ⊴-trans

Prose-simulations-compose' : (α : Ordinal 𝓤) (β : Ordinal 𝓥)
                             (f : ⟨ α ⟩ → ⟨ β ⟩)
                           → is-order-equiv α β f
                           → is-simulation α β f
Prose-simulations-compose' = order-equivs-are-simulations

-- lem:at-most-one-simulation
Lemma-4-4 : (α : Ordinal 𝓤) (β : Ordinal 𝓥) (f f' : ⟨ α ⟩ → ⟨ β ⟩)
          → is-simulation α β f
          → is-simulation α β f'
          → f ∼ f'
Lemma-4-4 = at-most-one-simulation

Lemma-4-4' : (α : Ordinal 𝓤) (β : Ordinal 𝓥) → is-prop (α ≃ₒ β)
Lemma-4-4' = ≃ₒ-is-prop-valued fe'

-- lem:ordinal-univalence
Lemma-4-5 : (α β : Ordinal 𝓤) → is-equiv (idtoeqₒ α β)
Lemma-4-5 {𝓤} = UAₒ (ua 𝓤) fe'

Lemma-4-5' : is-set (Ordinal 𝓤)
Lemma-4-5' {𝓤} = the-type-of-ordinals-is-a-set (ua 𝓤) fe'

Lemma-4-5'' : is-locally-small (Ordinal 𝓤)
Lemma-4-5'' {𝓤} = the-type-of-ordinals-is-locally-small (ua 𝓤) fe'

-- claim lower-set-inclusion
Prose-lower-set-inclusion : (α : Ordinal 𝓤) (a : ⟨ α ⟩) → ⟨ α ↓ a ⟩ → ⟨ α ⟩
Prose-lower-set-inclusion = segment-inclusion

Prose-lower-set-inclusion' : (α : Ordinal 𝓤) (a : ⟨ α ⟩)
                           → is-simulation (α ↓ a) α (segment-inclusion α a)
Prose-lower-set-inclusion' = segment-inclusion-is-simulation

-- lem:iterated-lower-set
Lemma-4-6 : (α : Ordinal 𝓤) (a b : ⟨ α ⟩) (l : b ≺⟨ α ⟩ a)
          → ((α ↓ a) ↓ (b , l)) ＝ (α ↓ b)
Lemma-4-6 = iterated-↓

-- lem:lower-set-lc
Lemma-4-7 : (α : Ordinal 𝓤) (a b : ⟨ α ⟩) → α ↓ a ＝ α ↓ b → a ＝ b
Lemma-4-7 = ↓-lc

-- thm:ordinal-of-ordinals
Theorem-4-8 : (𝓤 : Universe) → Ordinal (𝓤 ⁺)
Theorem-4-8 = OO

Theorem-4-8' : is-well-order (_⊲_ {𝓤})
Theorem-4-8' = ⊲-is-well-order

-- lem:resized-order
Lemma-4-9 : (α β : Ordinal 𝓤) → (α ⊲ β) ≃ (α ⊲⁻ β)
Lemma-4-9 = ⊲-is-equivalent-to-⊲⁻

-- lem:ordinals-are-lower-sets
Lemma-4-10 : (α : ⟨ OO 𝓤 ⟩) → α ≃ₒ (OO 𝓤 ↓ α)
Lemma-4-10 = ordinals-in-OO-are-lowersets-of-OO

-- thm:burali-forti
Theorem-4-11 : ¬ (Σ α ꞉ Ordinal 𝓤 , α ≃ₒ OO 𝓤)
Theorem-4-11 = Burali-Forti

-- lem:transfer-structure
Lemma-4-12 : (X : 𝓤 ̇ ) (α : Ordinal 𝓥)
           → X ≃ ⟨ α ⟩
           → resizable-order fe α 𝓤
           → Σ s ꞉ OrdinalStructure X , (X , s) ≃ₒ α
Lemma-4-12 = transfer-structure fe

Lemma-4-12' : (X : 𝓤 ̇ ) (α : Ordinal 𝓥) (𝕗 : X ≃ ⟨ α ⟩)
              (r : resizable-order fe α 𝓤)
            → pr₁ (pr₂ (Lemma-4-12 X α 𝕗 r)) ＝ ⌜ 𝕗 ⌝
Lemma-4-12' X α 𝕗 r = refl

-- thm:ordinals-no-copy
Theorem-4-13 : ¬ (Ordinal 𝓤 is 𝓤 small)
Theorem-4-13 = the-type-of-ordinals-is-large

-- rem:resizing-locally-small
Remark-4-14
 : propositional-resizing (𝓤 ⁺) 𝓤
 → (X : 𝓤 ⁺ ̇ )
 → is-set X
 → is-locally-small X
Remark-4-14 = propositional-resizing-gives-that-sets-are-locally-small

Remark-4-14' : EM (𝓤 ⁺) → propositional-resizing (𝓤 ⁺) 𝓤
Remark-4-14' = EM-gives-PR

\end{code}

The paper writes Set 𝓤 for the type of sets in 𝓤, and TypeTopology
writes hSet 𝓤, because Set is Agda's own name for its universes. The
letter h follows Voevodsky's term h-set, for homotopy set, and his
type hSet in his Foundations library, now part of UniMath [1, 2].

[1] V. Voevodsky. An experimental library of formalized mathematics
    based on the univalent foundations. Mathematical Structures in
    Computer Science 25(5):1278-1294, 2015. The sections on the
    files uu0.v and hSet.v.
    https://doi.org/10.1017/S0960129514000577

[2] UniMath, file UniMath/Foundations/Sets.v.
    https://github.com/UniMath/UniMath/blob/master/UniMath/Foundations/Sets.v

\begin{code}

-- prop:lift-hset-no-section
Proposition-4-15 : ¬ has-section (Lift-hSet {𝓤} (𝓤 ⁺))
Proposition-4-15 = Lift-hSet-doesnt-have-section

Proposition-4-15' : ¬ is-equiv (Lift-hSet {𝓤} (𝓤 ⁺))
Proposition-4-15' = Lift-hSet-is-not-equiv

-- thm:sets-no-copy
Theorem-4-16 : ¬ (hSet 𝓤 is 𝓤 small)
Theorem-4-16 = the-type-of-sets-is-large

Theorem-4-16' : ¬ (hSet 𝓤 ≃ hSet (𝓤 ⁺))
Theorem-4-16' = hSet-is-not-equivalent-to-hSet⁺

-- prop:powerset-resizing
Proposition-4-17 : is-set (𝓤 ̇ → Ω 𝓤)
Proposition-4-17 = the-powerset-of-the-universe-is-a-set

Proposition-4-17' : propositional-resizing (𝓤 ⁺) 𝓤
                  → ¬ ((𝓤 ̇ → Ω 𝓤) is 𝓤 small)
Proposition-4-17' = the-powerset-of-the-universe-is-large pt

Proposition-4-17'' : EM (𝓤 ⁺)
                   → ¬ ((𝓤 ̇ → Ω 𝓤) is 𝓤 small)
Proposition-4-17'' = EM-gives-that-the-powerset-of-the-universe-is-large pt

-- prop:iterative-sets
Proposition-4-18 : (𝓤 : Universe) → is-set (Iterative.Sets.𝕍 ua 𝓤)
Proposition-4-18 = Iterative.Sets.𝕍-is-set' ua

Proposition-4-18' : (𝓤 : Universe)
                  → is-locally-small (Iterative.Sets.𝕍 ua 𝓤)
Proposition-4-18' = Iterative.Sets.𝕍-is-locally-small ua

Proposition-4-18'' : (𝓤 : Universe) → ¬ (Iterative.Sets.𝕍 ua 𝓤 is 𝓤 small)
Proposition-4-18'' = Iterative.Sets-Addendum.𝕍-is-large ua

\end{code}

The set truncation of the universe is taken with respect to an assumed
existence of general truncations, which is an explicit argument of the
entries of Proposition 4.19, and so is replacement in the last of
them. The paper states replacement for images, which is Replacement of
UF.Replacement, and the entry takes it in the form for surjections,
which is Replacement'' of UF.Size-TruncatedConnected. The two forms
are interderivable, by Replacement-to-Replacement' and
Replacement'-to-Replacement of the first file and the two conversions
that follow Replacement'' in the second. Function extensionality is an
explicit argument as well, because with the function extensionality
that univalence gives these entries do not typecheck in reasonable
time.

Labels: Proposition 4.19 = prop:set-truncation-of-universe.

\begin{code}

-- prop:set-truncation-of-universe
Proposition-4-19
 : (fe₀ : Fun-Ext)
   (te : general-truncations-exist fe₀)
 → is-set (general-truncations-exist.∥_∥[_] te (𝓤 ̇ ) 0)
Proposition-4-19 fe₀ te = general-truncations-exist.0-trunc-is-set te

Proposition-4-19'
 : (fe₀ : Fun-Ext)
   (te : general-truncations-exist fe₀)
 → is-locally-small (general-truncations-exist.∥_∥[_] te (𝓤 ̇ ) 0)
Proposition-4-19' {𝓤} fe₀ te =
 UF.Size-TruncatedConnected.set-truncation-of-universe-is-locally-small
  fe₀ te 𝓤 ua

Proposition-4-19''
 : (fe₀ : Fun-Ext)
   (te : general-truncations-exist fe₀)
 → ({𝓥 𝓦 : Universe}
       → UF.Size-TruncatedConnected.Replacement'' fe₀ te 𝓤 {𝓥} {𝓦})
 → ¬ (general-truncations-exist.∥_∥[_] te (𝓤 ̇ ) 0 is 𝓤 small)
Proposition-4-19'' {𝓤} fe₀ te rep =
 UF.Size-TruncatedConnected.set-truncation-of-universe-is-large
  fe₀ te 𝓤 ua rep

\end{code}

The claim hset-automorphism of the paper is that excluded middle gives
an automorphism of the type of sets in a universe that swaps the empty
set and the one-point set and fixes every other set. It is not in
TypeTopology, which is why the paper's pointers name nothing for it and
there is no entry here.

Section 5. More pointed types, magmas and monoids in the next universe

Labels: Section 5 = sec:more-magmas-and-monoids.

\begin{code}

-- prop:lift-structure-no-section
Proposition-5-1 : (S : {𝓤 : Universe} → 𝓤 ̇ → 𝓤 ̇ )
                  (S-lifts : ∀ {𝓤} 𝓥 {X : 𝓤 ̇ } → S X → S (Lift 𝓥 X))
                  (ordinals-have-S : {𝓤 : Universe} → S (Ordinal 𝓤))
                  {𝓤 : Universe}
                → ¬ has-section (Lift-𝓐 S S-lifts ordinals-have-S {𝓤} (𝓤 ⁺))
Proposition-5-1 = Lift-𝓐-doesnt-have-section

Proposition-5-1' : (S : {𝓤 : Universe} → 𝓤 ̇ → 𝓤 ̇ )
                   (S-lifts : ∀ {𝓤} 𝓥 {X : 𝓤 ̇ } → S X → S (Lift 𝓥 X))
                   (ordinals-have-S : {𝓤 : Universe} → S (Ordinal 𝓤))
                   {𝓤 : Universe}
                 → ¬ is-equiv (Lift-𝓐 S S-lifts ordinals-have-S {𝓤} (𝓤 ⁺))
Proposition-5-1' = Lift-𝓐-is-not-equiv

-- claim ordinal-addition-monoid
Prose-ordinal-addition-monoid : (α β γ : Ordinal 𝓤)
                              → (α +ₒ β) +ₒ γ ＝ α +ₒ (β +ₒ γ)
Prose-ordinal-addition-monoid = +ₒ-assoc

Prose-ordinal-addition-monoid' : (α : Ordinal 𝓤) → 𝟘ₒ +ₒ α ＝ α
Prose-ordinal-addition-monoid' = 𝟘ₒ-left-neutral

Prose-ordinal-addition-monoid'' : (α : Ordinal 𝓤) → α +ₒ 𝟘ₒ ＝ α
Prose-ordinal-addition-monoid'' = 𝟘ₒ-right-neutral

-- ex:more-structures (1), item:more-sets-again
Examples-5-2-1 : ¬ is-equiv (Lift-hSet {𝓤} (𝓤 ⁺))
Examples-5-2-1 = examples.Lift-hSet-is-not-equiv-bis

-- ex:more-structures (2), item:more-pointed-types
Examples-5-2-2 : ¬ is-equiv (examples.Lift-PointedType {𝓤} (𝓤 ⁺))
Examples-5-2-2 = examples.Lift-PointedType-is-not-equiv

-- ex:more-structures (3), item:more-infinity-magmas
Examples-5-2-3 : ¬ is-equiv (examples.Lift-∞-Magma {𝓤} (𝓤 ⁺))
Examples-5-2-3 = examples.Lift-∞-Magma-is-not-equiv

-- ex:more-structures (4), item:more-magmas
Examples-5-2-4 : ¬ is-equiv (examples.Lift-Magma {𝓤} (𝓤 ⁺))
Examples-5-2-4 = examples.Lift-Magma-structure-is-not-equiv

-- ex:more-structures (5), item:more-monoids
Examples-5-2-5 : ¬ is-equiv (examples.Lift-Monoid {𝓤} (𝓤 ⁺))
Examples-5-2-5 = examples.Lift-Monoid-structure-is-not-equiv

Examples-5-2-5' : {𝓤 : Universe} → examples.Monoid-structure (Ordinal 𝓤)
Examples-5-2-5' = examples.type-of-ordinals-has-Monoid-structure

\end{code}

Section 6. Types whose group structures give excluded middle

Labels: Section 6 = sec:group-structure-on-ordinals.

The lemma and the theorem of this section live in the module
Groups.GroupStructureGivesEM, which takes univalence as a parameter. The
entry on the set truncation of the universe also takes the existence of
truncations as a parameter.

\begin{code}

-- lem:group-structure-em
Lemma-6-1 : {X : 𝓥 ̇ } (x₀ x₁ : X)
          → ((x : X) → ¬¬ (x ＝ x₀) → x ＝ x₀)
          → (ι : (P : 𝓤 ̇ ) → is-prop P → X)
          → ((P : 𝓤 ̇ ) (i : is-prop P) → P ↔ (ι P i ＝ x₁))
          → Group-structure X
          → EM 𝓤
Lemma-6-1 = group-structure-gives-EM

-- thm:group-structures-em (1), item:em-ordinals
Theorem-6-2-1 : Group-structure (Ordinal 𝓤) → EM 𝓤
Theorem-6-2-1 = group-structure-on-ordinals-gives-EM

-- thm:group-structures-em (2), item:em-iterative-sets
Theorem-6-2-2 : Group-structure (Iterative.Sets.𝕍 ua 𝓤) → EM 𝓤
Theorem-6-2-2 = group-structure-on-𝕍-gives-EM

-- thm:group-structures-em (3), item:em-set-truncation
Theorem-6-2-3 : (te : general-truncations-exist fe')
              → Group-structure (general-truncations-exist.∥_∥[_] te (𝓤 ̇ ) 0)
              → EM 𝓤
Theorem-6-2-3 te = group-structure-on-set-truncation-of-universe-gives-EM te

\end{code}

Section 7. More groups in the next universe

Labels: Section 7 = sec:more-groups,
Section 7.2 = sec:words-and-reduction,
Section 7.3 = sec:the-free-group,
Section 7.4 = sec:free-group-resized,
Section 7.5 = sec:size-of-insertion,
Section 7.6 = sec:without-set-quotients,
Section 7.7 = sec:main-theorem.

The submodules of Groups.Free that the entries of this section refer
to are opened below without their parameters, so that each parameter
becomes an explicit argument of every name they export. The type A of
generators is therefore the first argument of most of what follows,
and the relation ＝₀ that the subsection on the free group on a
locally small type fixes is the second.

\begin{code}

open free-group-construction
      using (X ; _⁻ ; FA ; η ;
             η-is-embedding ; η-is-decidable ; η-has-any-size ;
             _▷_ ; •-▷ ; _▷⋆_ ; _∿_ ;
             Lemma[Church-Rosser] ; Theorem[Church-Rosser] ;
             η-irreducible ; η-irreducible⋆ ;
             η-identifies-∿-related-points ;
             ◦-cong-∿ ; finv ; finv-cong-∿ ; finv-right-∿ ; finv-left-∿ ;
             module free-group-construction-step₁)

open free-group-construction-step₁
      using (_∾_ ; η-identifies-∾-related-points ;
             module free-group-construction-step₂)

open free-group-construction-step₂
      using (∾-is-equiv-rel ; FA/∾ ; η/∾ ; _·_ ; inv/ ; e/ ;
             ·-natural ; inv/-natural ; 𝓕 ; ηᴳʳᵖ)

-- def:group
Definition-7-1 : (𝓤 : Universe) → 𝓤 ⁺ ̇
Definition-7-1 = Group

Definition-7-1' : (G : 𝓤 ̇ ) → group-structure G → 𝓤 ̇
Definition-7-1' = group-axioms

Definition-7-1'' : (G : Group 𝓤) (H : Group 𝓥) → (⟪ G ⟫ → ⟪ H ⟫) → 𝓤 ⊔ 𝓥 ̇
Definition-7-1'' = is-hom

Definition-7-1''' : Group 𝓤 → Group 𝓥 → 𝓤 ⊔ 𝓥 ̇
Definition-7-1''' = _≅_

-- claim group-data-unique
Prose-group-data-unique : (G : 𝓤 ̇ ) (_·_ : group-structure G)
                        → is-prop (group-axioms G _·_)
Prose-group-data-unique {𝓤} = group-axioms-is-prop (fe 𝓤 𝓤)

Prose-group-data-unique' : (G : Group 𝓤) (H : Group 𝓥) (f : ⟪ G ⟫ → ⟪ H ⟫)
                         → is-hom G H f
                         → preserves-unit G H f
Prose-group-data-unique' = homs-preserve-unit

Prose-group-data-unique'' : (G : Group 𝓤) (H : Group 𝓥) (f : ⟪ G ⟫ → ⟪ H ⟫)
                          → is-hom G H f
                          → preserves-inv G H f
Prose-group-data-unique'' = homs-preserve-invs

-- def:free-group
Definition-7-2 : (A : 𝓤 ̇ ) (𝓥 𝓦 : Universe) → 𝓤ω
Definition-7-2 = good-freely-generated-group-exists

-- lem:eta0-any-size
Lemma-7-3 : (A : 𝓤 ̇ ) → is-embedding (η A)
Lemma-7-3 = η-is-embedding

Lemma-7-3' : (A : 𝓤 ̇ ) → each-fiber-of (η A) is-decidable
Lemma-7-3' = η-is-decidable

Lemma-7-3'' : (A : 𝓤 ̇ ) (𝓦 : Universe) → η A is 𝓦 small-map
Lemma-7-3'' = η-has-any-size

-- lem:church-rosser-words
Lemma-7-4 : (A : 𝓤 ̇ ) (u₀ v₀ u₁ v₁ : FA A) (x₀ x₁ : X A)
          → u₀ ◦ x₀ • _⁻ A x₀ • v₀ ＝ u₁ ◦ x₁ • _⁻ A x₁ • v₁
          → (u₀ ◦ v₀ ＝ u₁ ◦ v₁)
          + (Σ t ꞉ FA A , _▷_ A (u₀ ◦ v₀) t × _▷_ A (u₁ ◦ v₁) t)
Lemma-7-4 = Lemma[Church-Rosser]

-- thm:church-rosser-words
Theorem-7-5 : (A : 𝓤 ̇ ) (s t₀ t₁ : FA A)
            → _▷_ A s t₀
            → _▷_ A s t₁
            → (t₀ ＝ t₁) + (Σ t ꞉ FA A , _▷_ A t₀ t × _▷_ A t₁ t)
Theorem-7-5 = Theorem[Church-Rosser]

-- lem:common-reduct
Lemma-7-6 : (A : 𝓤 ̇ ) (s t : FA A)
          → _∿_ A s t
          → Σ u ꞉ FA A , _▷⋆_ A s u × _▷⋆_ A t u
Lemma-7-6 A = Relations.ChurchRosser.from-∿ (_▷_ A) (Theorem-7-5 A)

-- lem:eta0-irreducible
Lemma-7-7 : (A : 𝓤 ̇ ) {a : A} {s : FA A} → ¬ _▷_ A (η A a) s
Lemma-7-7 = η-irreducible

Lemma-7-7' : (A : 𝓤 ̇ ) {a b : A} → _∿_ A (η A a) (η A b) → a ＝ b
Lemma-7-7' = η-identifies-∿-related-points

-- claim words-pre-group
Prose-words-pre-group : (A : 𝓤 ̇ ) {s s' t t' : FA A}
                      → _∿_ A s s'
                      → _∿_ A t t'
                      → _∿_ A (s ◦ t) (s' ◦ t')
Prose-words-pre-group = ◦-cong-∿

Prose-words-pre-group' : (A : 𝓤 ̇ ) (s : FA A) → _∿_ A (s ◦ finv A s) []
Prose-words-pre-group' = finv-right-∿

Prose-words-pre-group'' : (A : 𝓤 ̇ ) (s : FA A) → _∿_ A (finv A s ◦ s) []
Prose-words-pre-group'' = finv-left-∿

Prose-words-pre-group''' : (A : 𝓤 ̇ ) {s t : FA A}
                         → _∿_ A s t
                         → _∿_ A (finv A s) (finv A t)
Prose-words-pre-group''' = finv-cong-∿

-- claim free-group-structure
Prose-free-group-structure
 : {𝓤 : Universe} (A : 𝓤 ̇ )
   (pt : propositional-truncations-exist)
   (fe : Fun-Ext)
   (ℓ : Universe → Universe)
   (sq : general-set-quotients-exist ℓ)
   (ef : are-effective sq)
 → Group (𝓤 ⊔ ℓ 𝓤)
Prose-free-group-structure = 𝓕

Prose-free-group-structure'
 : {𝓤 : Universe} (A : 𝓤 ̇ )
   (pt : propositional-truncations-exist)
   (fe : Fun-Ext)
   (ℓ : Universe → Universe)
   (sq : general-set-quotients-exist ℓ)
   (ef : are-effective sq)
 → A → FA/∾ A pt fe ℓ sq ef
Prose-free-group-structure' = ηᴳʳᵖ

Prose-free-group-structure''
 : {𝓤 : Universe} (A : 𝓤 ̇ )
   (pt : propositional-truncations-exist)
   (fe : Fun-Ext)
   (ℓ : Universe → Universe)
   (sq : general-set-quotients-exist ℓ)
   (ef : are-effective sq)
   (s t : FA A)
 → _·_ A pt fe ℓ sq ef (η/∾ A pt fe ℓ sq ef s) (η/∾ A pt fe ℓ sq ef t)
   ＝ η/∾ A pt fe ℓ sq ef (s ◦ t)
Prose-free-group-structure'' = ·-natural

Prose-free-group-structure'''
 : {𝓤 : Universe} (A : 𝓤 ̇ )
   (pt : propositional-truncations-exist)
   (fe : Fun-Ext)
   (ℓ : Universe → Universe)
   (sq : general-set-quotients-exist ℓ)
   (ef : are-effective sq)
   (s : FA A)
 → inv/ A pt fe ℓ sq ef (η/∾ A pt fe ℓ sq ef s)
   ＝ η/∾ A pt fe ℓ sq ef (finv A s)
Prose-free-group-structure''' = inv/-natural

-- lem:eta-embedding
Lemma-7-8
 : (pt : propositional-truncations-exist)
   (fe : Fun-Ext)
   (ℓ : Universe → Universe)
   (sq : general-set-quotients-exist ℓ)
   (ef : are-effective sq)
   {𝓤 : Universe} (A : 𝓤 ̇ )
 → is-set A
 → is-embedding (FreeGroupInterface.η-free-group pt fe ℓ sq ef A)
Lemma-7-8 = FreeGroupInterface.η-free-group-is-embedding

-- lem:free-group-universal
Lemma-7-9
 : (pt : propositional-truncations-exist)
   (fe : Fun-Ext)
   (ℓ : Universe → Universe)
   (sq : general-set-quotients-exist ℓ)
   (ef : are-effective sq)
   {𝓤 : Universe} (A : 𝓤 ̇ )
   {𝓥 : Universe} (𝓖 : Group 𝓥) (f : A → ⟪ 𝓖 ⟫)
 → ∃! f̅ ꞉ (⟪ FreeGroupInterface.free-group pt fe ℓ sq ef A ⟫ → ⟪ 𝓖 ⟫)
        , is-hom (FreeGroupInterface.free-group pt fe ℓ sq ef A) 𝓖 f̅
        × f̅ ∘ FreeGroupInterface.η-free-group pt fe ℓ sq ef A ∼ f
Lemma-7-9 pt fe ℓ sq ef A 𝓖 f =
 FreeGroupInterface.extension-to-free-group-uniqueness pt fe ℓ sq ef A 𝓖 f

-- thm:free-groups-general-quotients
Theorem-7-10 : propositional-truncations-exist
             → Fun-Ext
             → (ℓ : Universe → Universe)
             → (sq : general-set-quotients-exist ℓ)
             → are-effective sq
             → (A : 𝓤 ̇ )
             → good-freely-generated-group-exists A (𝓤 ⊔ ℓ 𝓤) (𝓤 ⊔ ℓ 𝓤)
Theorem-7-10 = Lemma[free-groups-from-general-set-quotients]

-- cor:free-groups-instances (1), item:free-small-quotients
Corollary-7-11-1 : Fun-Ext
                 → Prop-Ext
                 → set-quotients-exist
                 → (A : 𝓤 ̇ )
                 → good-freely-generated-group-exists A 𝓤 𝓤
Corollary-7-11-1 = Corollary₁[free-groups-from-small-set-quotients]

-- cor:free-groups-instances (2), item:free-set-replacement
Corollary-7-11-2 : (pt : propositional-truncations-exist)
                 → Fun-Ext
                 → Prop-Ext
                 → Set-Replacement pt
                 → (A : 𝓤 ̇ )
                 → good-freely-generated-group-exists A 𝓤 𝓤
Corollary-7-11-2 = Corollary₂[free-groups-from-pt-fe-pe-sr]

-- cor:free-groups-instances (3), item:free-large
Corollary-7-11-3 : propositional-truncations-exist
                 → Fun-Ext
                 → Prop-Ext
                 → (A : 𝓤 ̇ )
                 → good-freely-generated-group-exists A (𝓤 ⁺) (𝓤 ⁺)
Corollary-7-11-3 = Corollary₃[large-free-groups-from-pt-fe-pe]

open free-group-construction-reduction
      using (_＝[X]_ ; from-＝[X] ; to-＝[X] ;
             _＝[FA]_ ; from-＝[FA] ; to-＝[FA] ;
             redex ; reduct ; redex-chain ; chain-reduct ;
             chain-lemma→ ; chain-lemma← ;
             _▶_ ; lemma-reduct→ ; lemma-reduct← ;
             ▶-gives-▷ ; ▷-gives-▶ ;
             generator ; generator-is-small ; ∿→generator)

open resize-universal-map fe' pe' pt
      using (ηᴳʳᵖ-is-tiny ; fiber-ηηᴳʳᵖ-lemma ;
             smallness-of-ηᴳʳᵖ-fibers-is-prop)

open resize-free-group fe' pe' pt
      using (_≏_ ; ≏-gives-∿ ; ∿-gives-≏ ; ∿-is-equivalent-to-∥≏∥ ;
             FA/∾-to-FA/∥≏∥ ; resized-free-group-carrier ;
             small-free-group ; universality⁻ ;
             η⁻-is-embedding ; η⁻-is-tiny)

-- claim small-identity-on-words
Prose-small-identity-on-words
 : {𝓤 : Universe} (A : 𝓤 ⁺ ̇ )
   (_＝₀_ : A → A → 𝓤 ̇ )
   (refl₀ : (a : A) → a ＝₀ a)
   (from-＝₀ : (a b : A) → a ＝₀ b → a ＝ b)
   {x y : X A}
 → _＝[X]_ A _＝₀_ refl₀ from-＝₀ x y
 → x ＝ y
Prose-small-identity-on-words = from-＝[X]

Prose-small-identity-on-words'
 : {𝓤 : Universe} (A : 𝓤 ⁺ ̇ )
   (_＝₀_ : A → A → 𝓤 ̇ )
   (refl₀ : (a : A) → a ＝₀ a)
   (from-＝₀ : (a b : A) → a ＝₀ b → a ＝ b)
   {x y : X A}
 → x ＝ y
 → _＝[X]_ A _＝₀_ refl₀ from-＝₀ x y
Prose-small-identity-on-words' = to-＝[X]

Prose-small-identity-on-words''
 : {𝓤 : Universe} (A : 𝓤 ⁺ ̇ )
   (_＝₀_ : A → A → 𝓤 ̇ )
   (refl₀ : (a : A) → a ＝₀ a)
   (from-＝₀ : (a b : A) → a ＝₀ b → a ＝ b)
   {s t : FA A}
 → _＝[FA]_ A _＝₀_ refl₀ from-＝₀ s t
 → s ＝ t
Prose-small-identity-on-words'' = from-＝[FA]

Prose-small-identity-on-words'''
 : {𝓤 : Universe} (A : 𝓤 ⁺ ̇ )
   (_＝₀_ : A → A → 𝓤 ̇ )
   (refl₀ : (a : A) → a ＝₀ a)
   (from-＝₀ : (a b : A) → a ＝₀ b → a ＝ b)
   {s t : FA A}
 → s ＝ t
 → _＝[FA]_ A _＝₀_ refl₀ from-＝₀ s t
Prose-small-identity-on-words''' = to-＝[FA]

-- def:redex
Definition-7-12
 : {𝓤 : Universe} (A : 𝓤 ⁺ ̇ )
   (_＝₀_ : A → A → 𝓤 ̇ )
   (refl₀ : (a : A) → a ＝₀ a)
   (from-＝₀ : (a b : A) → a ＝₀ b → a ＝ b)
 → FA A → 𝓤 ̇
Definition-7-12 = redex

Definition-7-12'
 : {𝓤 : Universe} (A : 𝓤 ⁺ ̇ )
   (_＝₀_ : A → A → 𝓤 ̇ )
   (refl₀ : (a : A) → a ＝₀ a)
   (from-＝₀ : (a b : A) → a ＝₀ b → a ＝ b)
   (s : FA A)
 → redex A _＝₀_ refl₀ from-＝₀ s → FA A
Definition-7-12' = reduct

Definition-7-12''
 : {𝓤 : Universe} (A : 𝓤 ⁺ ̇ )
   (_＝₀_ : A → A → 𝓤 ̇ )
   (refl₀ : (a : A) → a ＝₀ a)
   (from-＝₀ : (a b : A) → a ＝₀ b → a ＝ b)
 → ℕ → FA A → 𝓤 ̇
Definition-7-12'' = redex-chain

Definition-7-12'''
 : {𝓤 : Universe} (A : 𝓤 ⁺ ̇ )
   (_＝₀_ : A → A → 𝓤 ̇ )
   (refl₀ : (a : A) → a ＝₀ a)
   (from-＝₀ : (a b : A) → a ＝₀ b → a ＝ b)
   (s : FA A) (n : ℕ)
 → redex-chain A _＝₀_ refl₀ from-＝₀ n s → FA A
Definition-7-12''' = chain-reduct

-- lem:redex-chains
Lemma-7-13
 : {𝓤 : Universe} (A : 𝓤 ⁺ ̇ )
   (_＝₀_ : A → A → 𝓤 ̇ )
   (refl₀ : (a : A) → a ＝₀ a)
   (from-＝₀ : (a b : A) → a ＝₀ b → a ＝ b)
   (s : FA A) (n : ℕ) (ρ : redex-chain A _＝₀_ refl₀ from-＝₀ n s)
 → iteration (_▷_ A) n s (chain-reduct A _＝₀_ refl₀ from-＝₀ s n ρ)
Lemma-7-13 = chain-lemma→

Lemma-7-13'
 : {𝓤 : Universe} (A : 𝓤 ⁺ ̇ )
   (_＝₀_ : A → A → 𝓤 ̇ )
   (refl₀ : (a : A) → a ＝₀ a)
   (from-＝₀ : (a b : A) → a ＝₀ b → a ＝ b)
   (s t : FA A) (n : ℕ)
 → iteration (_▷_ A) n s t
 → Σ ρ ꞉ redex-chain A _＝₀_ refl₀ from-＝₀ n s
       , chain-reduct A _＝₀_ refl₀ from-＝₀ s n ρ ＝ t
Lemma-7-13' = chain-lemma←

\end{code}

TypeTopology states the second claim of Lemma 7.14 and the two claims
of Lemma 7.15 in the module resize-universal-map of Groups.Free, as
being-generator-is-small, the-∾-fibers-of-η-are-props and
∾-fiber-η-lemma, with the set quotients of Proposition 7.16 as
parameters. The paper states the two lemmas without set quotients. We
prove these three claims here in the paper's form, from entries of
TypeTopology that have no such parameters.

Labels: Lemma 7.14 = lem:gen-small, Lemma 7.15 = lem:approx-fiber,
Proposition 7.16 = prop:eta-tiny.

\begin{code}

-- lem:gen-small
Lemma-7-14
 : {𝓤 : Universe} (A : 𝓤 ⁺ ̇ )
   (_＝₀_ : A → A → 𝓤 ̇ )
   (refl₀ : (a : A) → a ＝₀ a)
   (from-＝₀ : (a b : A) → a ＝₀ b → a ＝ b)
   (s : FA A)
 → generator A _＝₀_ refl₀ from-＝₀ s is 𝓤 small
Lemma-7-14 = generator-is-small

Lemma-7-14'
 : {𝓤 : Universe} (A : 𝓤 ⁺ ̇ )
   (_＝₀_ : A → A → 𝓤 ̇ )
   (refl₀ : (a : A) → a ＝₀ a)
   (from-＝₀ : (a b : A) → a ＝₀ b → a ＝ b)
   (s : FA A)
 → ∥ generator A _＝₀_ refl₀ from-＝₀ s ∥ is 𝓤 small
Lemma-7-14' A _＝₀_ refl₀ from-＝₀ s =
 ∥∥-is-small pt (Lemma-7-14 A _＝₀_ refl₀ from-＝₀ s)

-- lem:approx-fiber
Lemma-7-15
 : {𝓤 : Universe} (A : 𝓤 ⁺ ̇ )
   (A-is-set : is-set A)
   (s : FA A)
 → is-prop (Σ a ꞉ A , _∾_ A pt (η A a) s)
Lemma-7-15 A A-is-set s (a , e) (b , d) =
 to-subtype-＝ (λ _ → ∥∥-is-prop)
  (η-identifies-∾-related-points A pt A-is-set related)
 where
  open psrt pt (_▷_ A)

  related : _∾_ A pt (η A a) (η A b)
  related = psrt-transitive (η A a) s (η A b) e (psrt-symmetric (η A b) s d)

Lemma-7-15'
 : {𝓤 : Universe} (A : 𝓤 ⁺ ̇ )
   (_＝₀_ : A → A → 𝓤 ̇ )
   (refl₀ : (a : A) → a ＝₀ a)
   (from-＝₀ : (a b : A) → a ＝₀ b → a ＝ b)
   (A-is-set : is-set A)
   (s : FA A)
 → (Σ a ꞉ A , _∾_ A pt (η A a) s)
 ≃ ∥ generator A _＝₀_ refl₀ from-＝₀ s ∥
Lemma-7-15' A _＝₀_ refl₀ from-＝₀ A-is-set s =
 logically-equivalent-props-are-equivalent fiber-is-prop ∥∥-is-prop
  (λ (a , e) → ∥∥-functor (∿→generator A _＝₀_ refl₀ from-＝₀ {a} {s}) e)
  (∥∥-rec fiber-is-prop from-generator)
 where
  fiber-is-prop = Lemma-7-15 A A-is-set s

  from-generator : generator A _＝₀_ refl₀ from-＝₀ s
                 → Σ a ꞉ A , _∾_ A pt (η A a) s
  from-generator (n , ρ , a , p) =
   a , ∣ Relations.ChurchRosser.to-∿ (_▷_ A) (η A a) s
          (chain-reduct A _＝₀_ refl₀ from-＝₀ s n ρ ,
           (0 , p) , (n , chain-lemma→ A _＝₀_ refl₀ from-＝₀ s n ρ)) ∣

-- prop:eta-tiny
Proposition-7-16
 : {𝓤 : Universe} (A : 𝓤 ⁺ ̇ )
   (_＝₀_ : A → A → 𝓤 ̇ )
   (refl₀ : (a : A) → a ＝₀ a)
   (from-＝₀ : (a b : A) → a ＝₀ b → a ＝ b)
   (ℓ : Universe → Universe)
   (sq : general-set-quotients-exist ℓ)
   (ef : are-effective sq)
   (A-is-set : is-set A)
 → FreeGroupInterface.η-free-group pt fe' ℓ sq ef A is 𝓤 small-map
Proposition-7-16 = ηᴳʳᵖ-is-tiny

-- thm:free-group-set-quotients
Theorem-7-17 : Fun-Ext
            → Prop-Ext
            → set-quotients-exist
            → (A : 𝓤 ⁺ ̇ )
            → is-locally-small A
            → good-freely-generated-group-exists A (𝓤 ⁺) 𝓤
Theorem-7-17 = Theorem₁[large-free-groups-from-set-quotients]

-- lem:doteq-equivalent
Lemma-7-18
 : {𝓤 : Universe} (A : 𝓤 ⁺ ̇ )
   (_＝₀_ : A → A → 𝓤 ̇ )
   (refl₀ : (a : A) → a ＝₀ a)
   (from-＝₀ : (a b : A) → a ＝₀ b → a ＝ b)
   (s t : FA A)
 → _≏_ A _＝₀_ refl₀ from-＝₀ s t
 → _∿_ A s t
Lemma-7-18 = ≏-gives-∿

Lemma-7-18'
 : {𝓤 : Universe} (A : 𝓤 ⁺ ̇ )
   (_＝₀_ : A → A → 𝓤 ̇ )
   (refl₀ : (a : A) → a ＝₀ a)
   (from-＝₀ : (a b : A) → a ＝₀ b → a ＝ b)
   (s t : FA A)
 → _∿_ A s t
 → _≏_ A _＝₀_ refl₀ from-＝₀ s t
Lemma-7-18' = ∿-gives-≏

Lemma-7-18''
 : {𝓤 : Universe} (A : 𝓤 ⁺ ̇ )
   (_＝₀_ : A → A → 𝓤 ̇ )
   (refl₀ : (a : A) → a ＝₀ a)
   (from-＝₀ : (a b : A) → a ＝₀ b → a ＝ b)
   (s t : FA A)
 → (_∾_ A pt s t) ≃ ∥ _≏_ A _＝₀_ refl₀ from-＝₀ s t ∥
Lemma-7-18'' = ∿-is-equivalent-to-∥≏∥

-- thm:free-group-no-quotients
Theorem-7-19 : propositional-truncations-exist
            → Fun-Ext
            → Prop-Ext
            → (A : 𝓤 ⁺ ̇ )
            → is-locally-small A
            → good-freely-generated-group-exists A (𝓤 ⁺) 𝓤
Theorem-7-19 = Theorem₂[free-groups-of-large-locally-small-types]

Theorem-7-19' : (G : Group 𝓤) → (Σ Y ꞉ 𝓥 ̇ , Y ≃ ⟪ G ⟫) → Σ H ꞉ Group 𝓥 , H ≅ G
Theorem-7-19' = group-copy

-- thm:large-group-from-set
Theorem-7-20 : (A : 𝓤 ⁺ ̇ )
            → is-set A
            → ¬ (A is 𝓤 small)
            → is-locally-small A
            → Σ F ꞉ Group (𝓤 ⁺) , ((G : Group 𝓤) → ¬ (G ≅ F))
Theorem-7-20 A A-is-set A-is-large A-is-locally-small =
 Groups.Large.large-group-with-no-small-copy fe' pe' pt
  (A , A-is-set , A-is-large , A-is-locally-small)

-- thm:more-groups
Theorem-7-21 : Σ F ꞉ Group (𝓤 ⁺) , ((G : Group 𝓤) → ¬ (G ≅ F))
Theorem-7-21 = there-is-a-large-group pt

-- claim lift-group
Prose-lift-group : (𝓥 : Universe) → Group 𝓤 → Group (𝓤 ⊔ 𝓥)
Prose-lift-group = Lift-Group

Prose-lift-group' : (G : Group 𝓤) → Lift-Group 𝓥 G ≅ G
Prose-lift-group' = Lifted-Group-is-isomorphic

-- cor:lift-group-not-equiv
Corollary-7-22 : ¬ is-equiv (Lift-Group {𝓤} (𝓤 ⁺))
Corollary-7-22 = Lift-Group-structure-is-not-equiv pt

\end{code}

The remark that closes this section is formalized in the module
Groups.GroupStructureGivesEM. Its second entry concerns the type of
words of Section 7.2 on the ordinals, and its third entry the free
group on the ordinals. This free group is given by the same theorem of
the module Groups.Free as the group of the main theorem, in the module
Groups.Large.

Labels: Section 7.2 = sec:words-and-reduction.

\begin{code}

-- rem:group-structures-em-transfer
Remark-7-23 : {X : 𝓥 ̇ } {Y : 𝓦 ̇ } (j : X → Y)
            → is-embedding j
            → each-fiber-of j is-decidable
            → (x₀ x₁ : X)
            → ((x : X) → ¬¬ (x ＝ x₀) → x ＝ x₀)
            → (ι : (P : 𝓤 ̇ ) → is-prop P → X)
            → ((P : 𝓤 ̇ ) (i : is-prop P) → P ↔ (ι P i ＝ x₁))
            → Group-structure Y
            → EM 𝓤
Remark-7-23 = group-structure-gives-EM-along-decidable-embedding

Remark-7-23' : Group-structure (free-group-construction.FA (Ordinal 𝓤))
             → EM 𝓤
Remark-7-23' = group-structure-on-words-over-ordinals-gives-EM

Remark-7-23'' : let 𝓕 = good-freely-generated-group-exists.𝓕
                         (free-group-on-ordinals pt {𝓤})
                in ((g : ⟪ 𝓕 ⟫) → ¬¬ (g ＝ unit 𝓕) → g ＝ unit 𝓕)
                 → EM 𝓤
Remark-7-23'' = unit-stability-in-free-group-on-ordinals-gives-EM pt

\end{code}

Section 8. More groups over setoids in the next universe

Labels: Section 8 = sec:more-egroups.

The modules EGroups.Reduction and EGroups.Free, and the submodule
large-free-egroup of EGroups.Large, are parameterized by a type A
together with an equivalence relation on it, given by its reflexivity,
symmetry and transitivity. The entries below apply their qualified
names to these data, which therefore appear as the first arguments of
every such name.

\begin{code}

-- def:setoid
Definition-8-1 : (𝓤 𝓥 : Universe) → (𝓤 ⊔ 𝓥)⁺ ̇
Definition-8-1 = Setoid

Definition-8-1' : (S : Setoid 𝓤 𝓥) (T : Setoid 𝓤' 𝓥')
                → (∣ S ∣ˢ → ∣ T ∣ˢ) → 𝓤 ⊔ 𝓥 ⊔ 𝓥' ̇
Definition-8-1' = is-setoid-map

Definition-8-1'' : Setoid 𝓤 𝓥 → Setoid 𝓤' 𝓥' → 𝓤 ⊔ 𝓥 ⊔ 𝓤' ⊔ 𝓥' ̇
Definition-8-1'' = _≅ˢ_

-- def:small-setoid
Definition-8-2 : (𝓦 : Universe) → Setoid 𝓤 𝓥 → 𝓦 ⁺ ⊔ 𝓤 ⊔ 𝓥 ̇
Definition-8-2 = EGroups.Size.is-small-setoid

-- def:egroup
Definition-8-3 : (𝓤 𝓥 : Universe) → (𝓤 ⊔ 𝓥) ⁺ ̇
Definition-8-3 = EGroups.Type.EGroup

Definition-8-3' : (G : EGroups.Type.EGroup 𝓤 𝓥)
                  (H : EGroups.Type.EGroup 𝓤' 𝓥')
                → (EGroups.Type.⟨_⟩ G → EGroups.Type.⟨_⟩ H)
                → 𝓤 ⊔ 𝓥 ⊔ 𝓥' ̇
Definition-8-3' = EGroups.Type.is-hom

Definition-8-3'' : EGroups.Type.EGroup 𝓤 𝓥 → EGroups.Type.EGroup 𝓤' 𝓥'
                 → 𝓤 ⊔ 𝓥 ⊔ 𝓤' ⊔ 𝓥' ̇
Definition-8-3'' = EGroups.Type._≅_

-- claim related-generators-convertible
Prose-related-generators-convertible
 : {𝓤 : Universe} (A : 𝓤 ⁺ ̇ )
   (_≈_ : A → A → 𝓤 ̇ )
   (≈r : reflexive _≈_) (≈s : symmetric _≈_) (≈t : transitive _≈_)
   (a b : A)
 → a ≈ b
 → EGroups.Reduction._∿_ A _≈_ ≈r ≈s ≈t
    (EGroups.Reduction.η A _≈_ ≈r ≈s ≈t a)
    (EGroups.Reduction.η A _≈_ ≈r ≈s ≈t b)
Prose-related-generators-convertible A _≈_ ≈r ≈s ≈t =
 EGroups.Large.large-free-egroup.η-∿ A _≈_ ≈r ≈s ≈t

-- lem:church-rosser-modulo (1), item:crm-local
Lemma-8-4-1
 : {𝓤 : Universe} (A : 𝓤 ⁺ ̇ )
   (_≈_ : A → A → 𝓤 ̇ )
   (≈r : reflexive _≈_) (≈s : symmetric _≈_) (≈t : transitive _≈_)
   (s t₀ t₁ : EGroups.Reduction.FA A _≈_ ≈r ≈s ≈t)
 → EGroups.Reduction._▷_ A _≈_ ≈r ≈s ≈t s t₀
 → EGroups.Reduction._▷_ A _≈_ ≈r ≈s ≈t s t₁
 → (EGroups.Reduction._≈[FA]_ A _≈_ ≈r ≈s ≈t t₀ t₁)
 + (Σ z₀ ꞉ EGroups.Reduction.FA A _≈_ ≈r ≈s ≈t ,
    Σ z₁ ꞉ EGroups.Reduction.FA A _≈_ ≈r ≈s ≈t ,
      EGroups.Reduction._▷_ A _≈_ ≈r ≈s ≈t t₀ z₀
    × EGroups.Reduction._▷_ A _≈_ ≈r ≈s ≈t t₁ z₁
    × EGroups.Reduction._≈[FA]_ A _≈_ ≈r ≈s ≈t z₀ z₁)
Lemma-8-4-1 = EGroups.Reduction.Theorem[Church-Rosser≈]

-- lem:church-rosser-modulo (2), item:crm-coherence
Lemma-8-4-2
 : {𝓤 : Universe} (A : 𝓤 ⁺ ̇ )
   (_≈_ : A → A → 𝓤 ̇ )
   (≈r : reflexive _≈_) (≈s : symmetric _≈_) (≈t : transitive _≈_)
   (s s' t : EGroups.Reduction.FA A _≈_ ≈r ≈s ≈t)
 → EGroups.Reduction._≈[FA]_ A _≈_ ≈r ≈s ≈t s s'
 → EGroups.Reduction._▷_ A _≈_ ≈r ≈s ≈t s t
 → Σ t' ꞉ EGroups.Reduction.FA A _≈_ ≈r ≈s ≈t ,
     EGroups.Reduction._▷_ A _≈_ ≈r ≈s ≈t s' t'
   × EGroups.Reduction._≈[FA]_ A _≈_ ≈r ≈s ≈t t t'
Lemma-8-4-2 = EGroups.Reduction.▷-respects-≈

-- lem:church-rosser-modulo (3), item:crm-global
Lemma-8-4-3
 : {𝓤 : Universe} (A : 𝓤 ⁺ ̇ )
   (_≈_ : A → A → 𝓤 ̇ )
   (≈r : reflexive _≈_) (≈s : symmetric _≈_) (≈t : transitive _≈_)
   (s t : EGroups.Reduction.FA A _≈_ ≈r ≈s ≈t)
 → EGroups.Reduction._∿_ A _≈_ ≈r ≈s ≈t s t
 → Σ z₀ ꞉ EGroups.Reduction.FA A _≈_ ≈r ≈s ≈t ,
   Σ z₁ ꞉ EGroups.Reduction.FA A _≈_ ≈r ≈s ≈t ,
     EGroups.Reduction._▷⋆_ A _≈_ ≈r ≈s ≈t s z₀
   × EGroups.Reduction._▷⋆_ A _≈_ ≈r ≈s ≈t t z₁
   × EGroups.Reduction._≈[FA]_ A _≈_ ≈r ≈s ≈t z₀ z₁
Lemma-8-4-3 = EGroups.Reduction.Church-Rosser≈

-- lem:church-rosser-modulo, the last claim
Lemma-8-4-last
 : {𝓤 : Universe} (A : 𝓤 ⁺ ̇ )
   (_≈_ : A → A → 𝓤 ̇ )
   (≈r : reflexive _≈_) (≈s : symmetric _≈_) (≈t : transitive _≈_)
   (a b : A)
 → EGroups.Reduction._∿_ A _≈_ ≈r ≈s ≈t
    (EGroups.Reduction.η A _≈_ ≈r ≈s ≈t a)
    (EGroups.Reduction.η A _≈_ ≈r ≈s ≈t b)
 → EGroups.Reduction._≈[FA]_ A _≈_ ≈r ≈s ≈t
    (EGroups.Reduction.η A _≈_ ≈r ≈s ≈t a)
    (EGroups.Reduction.η A _≈_ ≈r ≈s ≈t b)
Lemma-8-4-last A _≈_ ≈r ≈s ≈t =
 EGroups.Reduction.η-identifies-∿-related-points A _≈_ ≈r ≈s ≈t

Lemma-8-4-last'
 : {𝓤 : Universe} (A : 𝓤 ⁺ ̇ )
   (_≈_ : A → A → 𝓤 ̇ )
   (≈r : reflexive _≈_) (≈s : symmetric _≈_) (≈t : transitive _≈_)
   (a b : A)
 → EGroups.Reduction._∿_ A _≈_ ≈r ≈s ≈t
    (EGroups.Reduction.η A _≈_ ≈r ≈s ≈t a)
    (EGroups.Reduction.η A _≈_ ≈r ≈s ≈t b)
 → a ≈ b
Lemma-8-4-last' A _≈_ ≈r ≈s ≈t a b e =
 EGroups.Large.large-free-egroup.η-≈[FA]→≈ A _≈_ ≈r ≈s ≈t
  (EGroups.Reduction.η-identifies-∿-related-points A _≈_ ≈r ≈s ≈t a b e)

-- claim free-egroup
Prose-free-egroup
 : {𝓤 : Universe} (A : 𝓤 ⁺ ̇ )
   (_≈_ : A → A → 𝓤 ̇ )
   (≈r : reflexive _≈_) (≈s : symmetric _≈_) (≈t : transitive _≈_)
 → EGroups.Type.EGroup (𝓤 ⁺) (𝓤 ⁺)
Prose-free-egroup = EGroups.Free.free-egroup

-- lem:free-egroup-universal
Lemma-8-5
 : {𝓤 : Universe} (A : 𝓤 ⁺ ̇ )
   (_≈_ : A → A → 𝓤 ̇ )
   (≈r : reflexive _≈_) (≈s : symmetric _≈_) (≈t : transitive _≈_)
   {𝓥 𝓦 : Universe} (𝓖 : EGroups.Type.EGroup 𝓥 𝓦)
   (f : A → EGroups.Type.⟨_⟩ 𝓖)
   (f-resp : {a b : A} → a ≈ b
           → EGroups.Type.underlying-relation 𝓖 (f a) (f b))
 → EGroups.Type.is-hom
    (EGroups.Free.free-egroup A _≈_ ≈r ≈s ≈t) 𝓖
    (EGroups.Free.free-egroup-universal-property.free-map
      A _≈_ ≈r ≈s ≈t 𝓖 f f-resp)
Lemma-8-5 A _≈_ ≈r ≈s ≈t 𝓖 f f-resp =
 EGroups.Free.free-egroup-universal-property.free-map-is-hom
  A _≈_ ≈r ≈s ≈t 𝓖 f f-resp

Lemma-8-5'
 : {𝓤 : Universe} (A : 𝓤 ⁺ ̇ )
   (_≈_ : A → A → 𝓤 ̇ )
   (≈r : reflexive _≈_) (≈s : symmetric _≈_) (≈t : transitive _≈_)
   {𝓥 𝓦 : Universe} (𝓖 : EGroups.Type.EGroup 𝓥 𝓦)
   (f : A → EGroups.Type.⟨_⟩ 𝓖)
   (f-resp : {a b : A} → a ≈ b
           → EGroups.Type.underlying-relation 𝓖 (f a) (f b))
   (a : A)
 → EGroups.Type.underlying-relation 𝓖
    (EGroups.Free.free-egroup-universal-property.free-map
      A _≈_ ≈r ≈s ≈t 𝓖 f f-resp
      (EGroups.Reduction.η A _≈_ ≈r ≈s ≈t a))
    (f a)
Lemma-8-5' A _≈_ ≈r ≈s ≈t 𝓖 f f-resp =
 EGroups.Free.free-egroup-universal-property.free-map-triangle
  A _≈_ ≈r ≈s ≈t 𝓖 f f-resp

Lemma-8-5''
 : {𝓤 : Universe} (A : 𝓤 ⁺ ̇ )
   (_≈_ : A → A → 𝓤 ̇ )
   (≈r : reflexive _≈_) (≈s : symmetric _≈_) (≈t : transitive _≈_)
   {𝓥 𝓦 : Universe} (𝓖 : EGroups.Type.EGroup 𝓥 𝓦)
   (f : A → EGroups.Type.⟨_⟩ 𝓖)
   (f-resp : {a b : A} → a ≈ b
           → EGroups.Type.underlying-relation 𝓖 (f a) (f b))
   (g₀ g₁ : EGroups.Type.⟨_⟩ (EGroups.Free.free-egroup A _≈_ ≈r ≈s ≈t)
          → EGroups.Type.⟨_⟩ 𝓖)
 → EGroups.Type.is-hom (EGroups.Free.free-egroup A _≈_ ≈r ≈s ≈t) 𝓖 g₀
 → EGroups.Type.is-hom (EGroups.Free.free-egroup A _≈_ ≈r ≈s ≈t) 𝓖 g₁
 → ((a : A) → EGroups.Type.underlying-relation 𝓖
               (g₀ (EGroups.Reduction.η A _≈_ ≈r ≈s ≈t a)) (f a))
 → ((a : A) → EGroups.Type.underlying-relation 𝓖
               (g₁ (EGroups.Reduction.η A _≈_ ≈r ≈s ≈t a)) (f a))
 → (s : EGroups.Type.⟨_⟩ (EGroups.Free.free-egroup A _≈_ ≈r ≈s ≈t))
 → EGroups.Type.underlying-relation 𝓖 (g₀ s) (g₁ s)
Lemma-8-5'' A _≈_ ≈r ≈s ≈t 𝓖 f f-resp =
 EGroups.Free.free-egroup-universal-property.free-map-is-unique₂
  A _≈_ ≈r ≈s ≈t 𝓖 f f-resp

-- lem:egroup-gen-small
Lemma-8-6
 : {𝓤 : Universe} (A : 𝓤 ⁺ ̇ )
   (_≈_ : A → A → 𝓤 ̇ )
   (≈r : reflexive _≈_) (≈s : symmetric _≈_) (≈t : transitive _≈_)
   (s : EGroups.Reduction.FA A _≈_ ≈r ≈s ≈t)
 → (EGroups.Reduction.generator A _≈_ ≈r ≈s ≈t s) is 𝓤 small
Lemma-8-6 = EGroups.Reduction.generator-is-small

-- thm:small-egroup-copy
Theorem-8-7
 : {𝓤 : Universe} (A : 𝓤 ⁺ ̇ )
   (_≈_ : A → A → 𝓤 ̇ )
   (≈r : reflexive _≈_) (≈s : symmetric _≈_) (≈t : transitive _≈_)
   (𝓖 : EGroups.Type.EGroup 𝓤 𝓤)
 → EGroups.Type._≅_ 𝓖 (EGroups.Free.free-egroup A _≈_ ≈r ≈s ≈t)
 → EGroups.Size.is-small-setoid 𝓤 (A , _≈_ , ≈r , ≈s , ≈t)
Theorem-8-7 = EGroups.Large.large-free-egroup.small-copy-gives-small-setoid

-- prop:universe-setoid
Proposition-8-8 : (𝓤 : Universe) → Setoid (𝓤 ⁺) 𝓤
Proposition-8-8 = EGroups.Size.universe-setoid

Proposition-8-8'
 : (𝓤 : Universe) (X Y : 𝓤 ̇ )
 → (X ≃ Y) is 𝓤 small
Proposition-8-8' = EGroups.Size.universe-setoid-is-locally-small

Proposition-8-8''
 : (𝓤 : Universe)
 → ¬ EGroups.Size.is-small-setoid 𝓤 (EGroups.Size.universe-setoid 𝓤)
Proposition-8-8'' = EGroups.Large.universe-setoid-is-large

-- thm:more-egroups
Theorem-8-9
 : (𝓤 : Universe)
 → Σ 𝓕 ꞉ EGroups.Type.EGroup (𝓤 ⁺) (𝓤 ⁺)
       , ((𝓖 : EGroups.Type.EGroup 𝓤 𝓤) → ¬ EGroups.Type._≅_ 𝓖 𝓕)
Theorem-8-9 = EGroups.Large.large-egroup-in-the-next-universe

\end{code}

Section 9. More algebraic structures in the next universe

Labels: Section 9 = sec:free-structures.

This section is not formalized in TypeTopology, and so there is no entry
for its only numbered item, Theorem 9.1, which is proved in the paper.

Labels: Theorem 9.1 = thm:more-structures.

Section 10. Discussion

Labels: Section 10 = sec:discussion.

Section 10.4 of the paper, on the main theorem without univalence, is
not formalized in TypeTopology, and so there is no entry for its two
numbered items, Proposition 10.1 and Theorem 10.2, which are proved in
the paper.

Labels: Section 10.4 = sec:without-univalence,
Proposition 10.1 = prop:quotient-of-ordinals,
Theorem 10.2 = thm:more-groups-without-univalence.

The other numbered items are three questions, which we record as the
types that they ask to be inhabited.

\begin{code}

-- q:without-univalence
Question-10-3 : (𝓤 : Universe) → 𝓤 ⁺⁺ ̇
Question-10-3 𝓤 = Σ X ꞉ 𝓤 ⁺ ̇ , is-set X × ¬ (X is 𝓤 small)

\end{code}

Question 10.3 asks for an element of this type constructed without any
axioms.

Labels: Question 10.3 = q:without-univalence.

\begin{code}

-- q:decidable-equality
Question-10-4 : (𝓤 : Universe) → 𝓤 ⁺⁺ ̇
Question-10-4 𝓤 = Σ X ꞉ 𝓤 ⁺ ̇ , is-set X
                                × ((x y : X) → is-decidable (x ＝ y))
                                × ¬ (X is 𝓤 small)

-- q:powerset
Question-10-5 : (𝓤 : Universe) → 𝓤 ⁺ ̇
Question-10-5 𝓤 = (𝓤 ̇ → Ω 𝓤) is 𝓤 small

\end{code}
