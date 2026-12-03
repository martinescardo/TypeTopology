Martin Escardo, 3 December 2026.

A mathematical rabbit hole.

In mathematics, some days are good and some days are rabbit holes. I
conjecture something, for good reasons, I work on it, and eventually I
realize that it was wishful thinking. This file tells the story of such a
day, with its technical details. A shorter account of the same story,
with no technical details, is at

  https://mathstodon.xyz/deck/@MartinEscardo/117723949745815761

The story starts from three results that are true and good. Two of the
types they are about are injective, and so I conjecture that injectivity
is the reason for the results. This turns out to be wishful thinking,
twice. Firstly, the conjecture, as I formulate it, is equivalent to
excluded middle. Secondly, when I try to rescue it, by restricting it to
the injective types of interest, I end up with the results I started
from, proved with no use of injectivity.

\begin{code}

{-# OPTIONS --safe --without-K #-}

open import MLTT.Spartan
open import UF.FunExt
open import UF.Subsingletons

module gist.InjectivityAndGroupStructure
        (fe : Fun-Ext)
        (pe : Prop-Ext)
       where

open import Groups.Type
      using (Group ; Group-structure ; multiplication ; unit ;
             unit-right ; assoc ; inv ; inv-left ; left-mult-is-lc)
open import Notation.Decimal
open import Ordinals.GroupStructureGivesEM
      using (group-structure-on-Ω-gives-EM)
open import TypeTopology.TotallySeparated
open import UF.ClassicalLogic
open import UF.DiscreteAndSeparated
open import UF.NotNotStablePropositions
open import UF.PropTrunc
open import UF.Size
open import UF.SubtypeClassifier
open import UF.Subsingletons-FunExt
open import UF.TruncationLevels using (Decimal-ℕ-to-ℕ₋₂)
open import UF.Truncations
open import UF.UA-FunExt
open import UF.Univalence

private
 fe' : FunExt
 fe' 𝓤 𝓥 = fe {𝓤} {𝓥}

open import InjectiveTypes.Blackboard fe'

\end{code}

Before the rabbit hole.

A group structure on any of the following types gives excluded middle.

 1. The type of ordinals.

 2. The type of iterative sets.

 3. The set truncation of the universe.

This is proved in the file Groups.GroupStructureGivesEM, assuming
univalence, and it is true and good.

\begin{code}

module _ (ua : Univalence) (𝓤 : Universe) where

 open import Groups.GroupStructureGivesEM ua
 open import Iterative.Sets ua 𝓤
 open import Ordinals.Type

 _ : Group-structure (Ordinal 𝓤) → EM 𝓤
 _ = group-structure-on-ordinals-gives-EM

 _ : Group-structure 𝕍 → EM 𝓤
 _ = group-structure-on-𝕍-gives-EM

 _ : (te : general-truncations-exist (Univalence-gives-Fun-Ext ua))
   → Group-structure (general-truncations-exist.∥_∥[_] te (𝓤 ̇ ) 0)
   → EM 𝓤
 _ = λ te → group-structure-on-set-truncation-of-universe-gives-EM te

\end{code}

The three results have the same proof, which the file
Groups.GroupStructureGivesEM formulates as a lemma. The lemma considers a
type X with points x₀ and x₁, and a function ι from propositions to X,
such that

 * the equation x ＝ x₀ is ¬¬-stable for every point x of X, and

 * every proposition P is logically equivalent to the equation
   ι P ＝ x₁.

For the type of ordinals, for example, the point x₀ is the ordinal zero,
the point x₁ is the ordinal one, and ι P is the proposition P regarded as
an ordinal. The first condition holds because an ordinal is zero
precisely when it is empty, and emptiness is ¬¬-stable. The second
condition holds because a proposition is the ordinal one precisely when
it holds.

Now suppose that X has a group structure. Left multiplication by
x₀ · x₁⁻¹ is a left-cancellable map that sends x₁ to x₀. So a proposition
P holds if and only if ι P ＝ x₁, which is the case if and only if
(x₀ · x₁⁻¹) · ι P ＝ x₀. The last equation is ¬¬-stable by the first
condition, and hence so is P. So all propositions are ¬¬-stable, which
gives excluded middle.

\begin{code}

 the-lemma : {X : 𝓥 ̇ } (x₀ x₁ : X)
           → ((x : X) → ¬¬-stable (x ＝ x₀))
           → (ι : (P : 𝓤 ̇ ) → is-prop P → X)
           → ((P : 𝓤 ̇ ) (i : is-prop P) → P ↔ (ι P i ＝ x₁))
           → Group-structure X
           → EM 𝓤
 the-lemma = group-structure-gives-EM

\end{code}

So what went wrong?

Nothing so far. But the types in items 1 and 2 are algebraically
injective.

\begin{code}

module _ (ua : Univalence) (𝓤 : Universe) where

 open import Iterative.Sets ua 𝓤
 open import Iterative.Sets-Addendum ua 𝓤
 open import Ordinals.Injectivity
 open import Ordinals.Type

 open ordinals-injectivity fe'

 _ : ainjective-type (Ordinal 𝓤) 𝓤 𝓤
 _ = Ordinal-is-ainjective (ua 𝓤)

 _ : (pt : propositional-truncations-exist)
   → Set-Replacement pt
   → ainjective-type 𝕍 𝓤 𝓤
 _ = 𝕍-is-ainjective

\end{code}

So is the type Ω of propositions, and a group structure on Ω gives
excluded middle too, as proved in the file Ordinals.GroupStructureGivesEM,
and previously in the file Higgs.GroupStructureOnOmega with a different
argument.

\begin{code}

Ω-is-ainjective : ainjective-type (Ω 𝓤) 𝓤 𝓤
Ω-is-ainjective = Ω-ainjective pe

_ : Group-structure (Ω 𝓤) → EM 𝓤
_ = group-structure-on-Ω-gives-EM fe pe

\end{code}

Moreover, injectivity is known to be sensitive to excluded middle. All
pointed types are algebraically injective if and only if excluded middle
holds, as shown in the file InjectiveTypes.Blackboard. And a
decomposition of an algebraically injective type, that is, a function
into the two-point type that takes both values, gives weak excluded
middle, as shown in the file Taboos.Decomposability.

So it is natural to blame injectivity for the fact that a group
structure on any of these types gives excluded middle, and I am
tempted to conjecture that a group structure on an algebraically
injective type with two distinct points gives excluded middle.

This conjecture eventually turned out to be wishful thinking.

I ask for two distinct points because the unit type is algebraically
injective and has a group structure. And I formulate the conjecture for
types in the successor universe 𝓤⁺ that are injective with respect to
embeddings of types in the universe 𝓤, because this is the situation of
the above injective types.

\begin{code}

Wishful-Thinking : (𝓤 : Universe) → 𝓤 ⁺⁺ ̇
Wishful-Thinking 𝓤 = (D : 𝓤 ⁺ ̇ )
                   → ainjective-type D 𝓤 𝓤
                   → has-two-distinct-points D
                   → Group-structure D
                   → EM 𝓤

\end{code}

First step.

I give in to the temptation and look for a proof of the conjecture. But
no, there are non-trivial algebraically injective types with a group
structure, where a type is non-trivial if it has two distinct points, as
required in the conjecture. To find one, I start from the type Ω. In the
presence of excluded middle, the type Ω is a group under logical
equivalence, where the neutral element is the true proposition and every
element is its own inverse. In its absence, all the group laws still
hold, with the exception of associativity. The instance of associativity
that compares (P ↔ 𝟘) ↔ ¬ P with P ↔ (𝟘 ↔ ¬ P) says that P is
¬¬-stable, because the first proposition holds and the second one is
logically equivalent to P ↔ ¬¬ P.

\begin{code}

↔-associativity-gives-DNE
 : ((P Q R : 𝓤 ̇ )
       → is-prop P
       → is-prop Q
       → is-prop R
       → ((P ↔ Q) ↔ R)
       → (P ↔ (Q ↔ R)))
 → DNE 𝓤
↔-associativity-gives-DNE a P i ϕ = rl-implication I III
 where
  II : (P ↔ 𝟘) ↔ ¬ P
  II = (λ (f , _) p → 𝟘-elim (f p)) ,
       (λ ν → (λ p → 𝟘-elim (ν p)) , 𝟘-elim)

  I : P ↔ (𝟘 ↔ ¬ P)
  I = a P 𝟘 (¬ P) i 𝟘-is-prop (negations-are-props fe) II

  III : 𝟘 ↔ ¬ P
  III = 𝟘-elim , (λ ν → 𝟘-elim (ϕ ν))

\end{code}

This is well known, of course, and so is the converse, which I will
not record in Agda code.

So I restrict attention to the ¬¬-stable propositions, for which
logical equivalence is associative. Logical equivalence of ¬¬-stable
propositions is again ¬¬-stable, and so the type Ω¬¬ of ¬¬-stable
propositions has a group structure, with no assumption of excluded
middle.

\begin{code}

¬¬-stable-↔-is-associative : (P : 𝓤 ̇ ) (Q : 𝓥 ̇ ) (R : 𝓦 ̇ )
                           → ¬¬-stable P
                           → ((P ↔ Q) ↔ R)
                           → (P ↔ (Q ↔ R))
¬¬-stable-↔-is-associative P Q R P-stable (h , k) = I , V
 where
  I : P → (Q ↔ R)
  I p = (λ q → h ((λ _ → q) , (λ _ → p))) ,
        (λ r → lr-implication (k r) p)

  V : (Q ↔ R) → P
  V (a , b) = P-stable IV
   where
    II : ¬ P → ¬ Q
    II ν q = ν (rl-implication (k (a q)) q)

    III : ¬ P → (P ↔ Q)
    III ν = (λ p → 𝟘-elim (ν p)) , (λ q → 𝟘-elim (II ν q))

    IV : ¬¬ P
    IV ν = II ν (b (h (III ν)))

¬¬-stable-↔-is-associative' : (P : 𝓤 ̇ ) (Q : 𝓥 ̇ ) (R : 𝓦 ̇ )
                            → ¬¬-stable R
                            → (P ↔ (Q ↔ R))
                            → ((P ↔ Q) ↔ R)
¬¬-stable-↔-is-associative' P Q R R-stable (h , k) =
 (λ e → rl-implication I (↔-sym e)) ,
 (λ r → ↔-sym (lr-implication I r))
 where
  I : R ↔ (Q ↔ P)
  I = ¬¬-stable-↔-is-associative R Q P R-stable
       ((λ e → k (↔-sym e)) , (λ p → ↔-sym (h p)))

_⇔_ : Ω¬¬ 𝓤 → Ω¬¬ 𝓤 → Ω¬¬ 𝓤
((P , i) , σ) ⇔ ((Q , j) , τ) =
 ((P ↔ Q) , ×-is-prop (Π-is-prop fe (λ _ → j)) (Π-is-prop fe (λ _ → i))) ,
 (λ ϕ → (λ p → τ (¬¬-functor (λ e → lr-implication e p) ϕ)) ,
        (λ q → σ (¬¬-functor (λ e → rl-implication e q) ϕ)))

Ω¬¬-extensionality : (𝕡 𝕢 : Ω¬¬ 𝓤) → (𝕡 holds' ↔ 𝕢 holds') → 𝕡 ＝ 𝕢
Ω¬¬-extensionality 𝕡 𝕢 (f , g) = to-Ω¬¬-＝ fe (Ω-extensionality pe fe f g)

Ω¬¬-has-group-structure : Group-structure (Ω¬¬ 𝓤)
Ω¬¬-has-group-structure {𝓤} =
 _⇔_ ,
 Ω¬¬-is-set fe' (λ _ → pe) ,
 ⇔-assoc ,
 ⊤Ω¬¬ ,
 ⊤-left-neutral ,
 ⊤-right-neutral ,
 (λ 𝕡 → 𝕡 , self-inverse 𝕡 , self-inverse 𝕡)
 where
  ⇔-assoc : associative _⇔_
  ⇔-assoc 𝕡@((P , _) , σ) 𝕢@((Q , _) , _) 𝕣@((R , _) , τ) =
   Ω¬¬-extensionality ((𝕡 ⇔ 𝕢) ⇔ 𝕣) (𝕡 ⇔ (𝕢 ⇔ 𝕣))
    (¬¬-stable-↔-is-associative P Q R σ ,
     ¬¬-stable-↔-is-associative' P Q R τ)

  ⊤-left-neutral : left-neutral ⊤Ω¬¬ _⇔_
  ⊤-left-neutral 𝕡 =
   Ω¬¬-extensionality (⊤Ω¬¬ ⇔ 𝕡) 𝕡
    ((λ e → lr-implication e ⋆) ,
     (λ p → (λ _ → p) , (λ _ → ⋆)))

  ⊤-right-neutral : right-neutral ⊤Ω¬¬ _⇔_
  ⊤-right-neutral 𝕡 =
   Ω¬¬-extensionality (𝕡 ⇔ ⊤Ω¬¬) 𝕡
    ((λ e → rl-implication e ⋆) ,
     (λ p → (λ _ → ⋆) , (λ _ → p)))

  self-inverse : (𝕡 : Ω¬¬ 𝓤) → 𝕡 ⇔ 𝕡 ＝ ⊤Ω¬¬
  self-inverse 𝕡 =
   Ω¬¬-extensionality (𝕡 ⇔ 𝕡) ⊤Ω¬¬ ((λ _ → ⋆) , (λ _ → id , id))

\end{code}

And the type Ω¬¬ is algebraically injective, because it is a retract of Ω.
This is part of joint work with Tom de Jong, in the file
InjectiveTypes.Resizing. I repeat the short proof, because that file
has assumptions that I don't need here.

\begin{code}

Ω¬¬-is-ainjective : ainjective-type (Ω¬¬ 𝓤) 𝓤 𝓤
Ω¬¬-is-ainjective {𝓤} =
 retract-of-ainjective (Ω¬¬ 𝓤) (Ω 𝓤)
  Ω-is-ainjective
  (Ω¬¬-is-retract-of-Ω fe pe)

Ω¬¬-has-two-distinct-points : has-two-distinct-points (Ω¬¬ 𝓤)
Ω¬¬-has-two-distinct-points = (⊥Ω¬¬ , ⊤Ω¬¬) , ⊥Ω¬¬-is-not-⊤Ω¬¬

\end{code}

So the conjecture, applied to the type Ω¬¬, gives excluded middle. As
excluded middle trivially gives the conjecture, what I was tempted to
conjecture is another formulation of excluded middle.

\begin{code}

wishful-thinking-is-equivalent-to-EM : Wishful-Thinking 𝓤 ↔ EM 𝓤
wishful-thinking-is-equivalent-to-EM {𝓤} =
 (λ c → c (Ω¬¬ 𝓤)
          Ω¬¬-is-ainjective
          Ω¬¬-has-two-distinct-points
          Ω¬¬-has-group-structure) ,
 (λ em _ _ _ _ → em)

\end{code}

Second step.

The wishful thinking survives a counter-example. Perhaps the type Ω¬¬
is an exception, and injectivity is still to blame for the injective
types of interest. So I try to isolate them. What do the type of
ordinals, the type of iterative sets and the type Ω have that the type
Ω¬¬ lacks?

Each of them has a point x₀ such that the equation x ＝ x₀ is ¬¬-stable
for every point x, namely the ordinal zero, the empty set and the false
proposition. I call such a point ¬¬-separated. A type is
¬¬-separated precisely when all its points are ¬¬-separated.

\begin{code}

is-¬¬-separated-point : {X : 𝓤 ̇ } → X → 𝓤 ̇
is-¬¬-separated-point {𝓤} {X} x₀ = (x : X) → ¬¬-stable (x ＝ x₀)

⊥-is-¬¬-separated-point : is-¬¬-separated-point (⊥ {𝓤})
⊥-is-¬¬-separated-point p ϕ =
 fails-gives-equal-⊥ pe fe p (λ h → ϕ (λ e → equal-⊥-gives-fails p e h))

\end{code}

But this is not the difference, because all the points of Ω¬¬ are
¬¬-separated. The difference is that there is a left-cancellable map from
Ω to each of the three types, which regards a proposition as an ordinal,
as an iterative set, and as itself. For the type Ω¬¬, such a map gives
excluded middle, with no reference to group structures.

\begin{code}

lc-map-from-Ω-to-Ω¬¬-gives-EM : (ι : Ω 𝓤 → Ω¬¬ 𝓤)
                              → left-cancellable ι
                              → EM 𝓤
lc-map-from-Ω-to-Ω¬¬-gives-EM ι ι-lc =
 Ω-¬¬-separated-gives-EM pe fe
  (subtype-is-¬¬-separated ι ι-lc (Ω¬¬-is-¬¬-separated fe pe))

\end{code}

So the injective types of interest are those that have a ¬¬-separated
point and a left-cancellable map from Ω. For them the conjecture holds.
The reason is that a type with a group structure is homogeneous, in the
sense that every point y can be moved to any other point x₀ by a
left-cancellable map, namely left multiplication by x₀ · y⁻¹. So if such
a type has a ¬¬-separated point, then all its points are ¬¬-separated.

\begin{code}

lc-maps-reflect-¬¬-separated-points : {X : 𝓤 ̇ } {Y : 𝓥 ̇ }
                                      (f : X → Y)
                                    → left-cancellable f
                                    → (x₀ : X)
                                    → is-¬¬-separated-point (f x₀)
                                    → is-¬¬-separated-point x₀
lc-maps-reflect-¬¬-separated-points f lc x₀ σ x =
 ¬¬-stable-↔ (lc , ap f) (σ (f x))

group-with-¬¬-separated-point-is-¬¬-separated : {X : 𝓤 ̇ }
                                              → Group-structure X
                                              → (x₀ : X)
                                              → is-¬¬-separated-point x₀
                                              → is-¬¬-separated X
group-with-¬¬-separated-point-is-¬¬-separated {𝓤} {X} gs x₀ σ x y =
 lc-maps-reflect-¬¬-separated-points (w ·_) (left-mult-is-lc G w) y II x
 where
  G : Group 𝓤
  G = X , gs

  _·_ = multiplication G

  y⁻¹ w : X
  y⁻¹ = inv G y
  w   = x₀ · y⁻¹

  I : w · y ＝ x₀
  I = (x₀ · y⁻¹) · y ＝⟨ assoc G x₀ y⁻¹ y ⟩
      x₀ · (y⁻¹ · y) ＝⟨ ap (x₀ ·_) (inv-left G y) ⟩
      x₀ · unit G    ＝⟨ unit-right G x₀ ⟩
      x₀             ∎

  II : is-¬¬-separated-point (w · y)
  II = transport is-¬¬-separated-point (I ⁻¹) σ

\end{code}

The left-cancellable map from Ω then gives that Ω is ¬¬-separated, which
gives excluded middle.

\begin{code}

the-lemma-in-disguise : {X : 𝓥 ̇ }
                        (x₀ : X)
                      → is-¬¬-separated-point x₀
                      → (ι : Ω 𝓤 → X)
                      → left-cancellable ι
                      → Group-structure X
                      → EM 𝓤
the-lemma-in-disguise {𝓥} {𝓤} {X} x₀ σ ι ι-lc gs =
 Ω-¬¬-separated-gives-EM pe fe II
  where
   I : is-¬¬-separated X
   I = group-with-¬¬-separated-point-is-¬¬-separated gs x₀ σ

   II : is-¬¬-separated (Ω 𝓤)
   II = subtype-is-¬¬-separated ι ι-lc I

\end{code}

Done! This looks like a new result about the injective types of interest.

But then, not done.

Firstly, the type X in it is arbitrary. I was looking for the injective
types of interest, and injectivity is nowhere to be seen in the result or
in its proof.

Secondly, I have seen the two conditions before. The first condition is
literally the first condition of the lemma I started from. And the
second condition is logically equivalent to the second condition of that
lemma, because a map ι from Ω to X is left-cancellable if and only if
there is a point x₁ of X such that every proposition p is logically
equivalent to the equation ι p ＝ x₁. If the map ι is left-cancellable,
I take x₁ to be ι ⊤.

\begin{code}

module _ {X : 𝓥 ̇ } (ι : Ω 𝓤 → X) where

 lc-maps-from-Ω-detect-truth : left-cancellable ι
                             → Σ x₁ ꞉ X , ((p : Ω 𝓤) → p holds ↔ (ι p ＝ x₁))
 lc-maps-from-Ω-detect-truth ι-lc =
  ι ⊤ ,
  (λ p → (λ h → ap ι (holds-gives-equal-⊤ pe fe p h)) ,
         (λ e → equal-⊤-gives-holds p (ι-lc e)))

 maps-from-Ω-that-detect-truth-are-lc
  : (Σ x₁ ꞉ X , ((p : Ω 𝓤) → p holds ↔ (ι p ＝ x₁)))
  → left-cancellable ι
 maps-from-Ω-that-detect-truth-are-lc (x₁ , δ) {p} {q} e =
  Ω-extensionality pe fe
   (λ h → rl-implication (δ q) (e ⁻¹ ∙ lr-implication (δ p) h))
   (λ h → rl-implication (δ p) (e ∙ lr-implication (δ q) h))

\end{code}

So what looked like a new result follows directly from the lemma.

\begin{code}

the-lemma-in-disguise-follows-from-the-lemma
 : Univalence
 → {X : 𝓥 ̇ } (x₀ : X)
 → is-¬¬-separated-point x₀
 → (ι : Ω 𝓤 → X)
 → left-cancellable ι
 → Group-structure X
 → EM 𝓤
the-lemma-in-disguise-follows-from-the-lemma {𝓥} {𝓤} ua {X} x₀ σ ι ι-lc =
 the-lemma ua 𝓤 x₀ x₁ σ (λ P i → ι (P , i)) (λ P i → δ (P , i))
 where
  x₁ : X
  x₁ = pr₁ (lc-maps-from-Ω-detect-truth ι ι-lc)

  δ : (p : Ω 𝓤) → p holds ↔ (ι p ＝ x₁)
  δ = pr₂ (lc-maps-from-Ω-detect-truth ι ι-lc)

\end{code}

And the lemma follows directly from it.

\begin{code}

the-lemma-follows-from-the-lemma-in-disguise
 : {X : 𝓥 ̇ } (x₀ x₁ : X)
 → is-¬¬-separated-point x₀
 → (ι : (P : 𝓤 ̇ ) → is-prop P → X)
 → ((P : 𝓤 ̇ ) (i : is-prop P) → P ↔ (ι P i ＝ x₁))
 → Group-structure X
 → EM 𝓤
the-lemma-follows-from-the-lemma-in-disguise {𝓥} {𝓤} {X} x₀ x₁ σ ι δ =
 the-lemma-in-disguise x₀ σ ι' ι'-lc
 where
  ι' : Ω 𝓤 → X
  ι' (P , i) = ι P i

  ι'-lc : left-cancellable ι'
  ι'-lc = maps-from-Ω-that-detect-truth-are-lc ι' (x₁ , (λ (P , i) → δ P i))

\end{code}

So I end up with the result I had before I considered injective types.

Punch line.

Despite the hopeful reasons to blame injectivity, injectivity has
nothing to do with it. The conjecture was wishful thinking, and so was
the attempt to rescue it. What the three types I started from have in
common is the two conditions of the lemma, and I knew that before
entering the rabbit hole.

I come out of it with three things. An injective type with two distinct
points that has a group structure, namely Ω¬¬. The fact that a type with
a group structure and a ¬¬-separated point is ¬¬-separated, which gives
another proof of the lemma. And a question, about the type in item 3 of
my list, which was absent from the list of injective types.

Question. Is the set truncation of the universe algebraically injective?

I don't think so in the absence of excluded middle.

In any case, I wrote a lot of Agda code just to convince myself that
blaming injectivity is a dead end.

But I think I have learned something!
