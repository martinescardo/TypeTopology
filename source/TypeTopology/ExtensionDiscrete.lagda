Martin Escardo, 28th December 2026.

\begin{code}

{-# OPTIONS --safe --without-K #-}

module TypeTopology.ExtensionDiscrete where

open import MLTT.Spartan
open import TypeTopology.CompactTypes
open import UF.DiscreteAndSeparated
open import UF.FunExt

\end{code}

Closure of discrete types under /-extensions, defined in the module
InjectiveTypes.Blackboard. As in the module
TypeTopology.ExtensionTotallySeparated, the function j doesn't need to
be an embedding.

The type (Y / j) k is a product indexed by the fiber of j over k. The
fiber is a sum, indexed by the Π-compact type X, of propositions that
are decidable because K is discrete, and so it is Π-compact. Therefore
the product is discrete, because products of discrete types indexed by
Π-compact types are discrete.

\begin{code}

module _ (fe : FunExt) where

 private
  fe' : Fun-Ext
  fe' {𝓤} {𝓥} = fe 𝓤 𝓥

 open import InjectiveTypes.Blackboard fe

 /-is-discrete : {X : 𝓤 ̇ } {K : 𝓥 ̇ }
                 (j : X → K)
                 (Y : X → 𝓦 ̇ )
               → is-Π-Compact X {𝓥 ⊔ 𝓦}
               → is-discrete K
               → ((x : X) → is-discrete (Y x))
               → (k : K) → is-discrete ((Y / j) k)
 /-is-discrete {𝓤} {𝓥} {𝓦} j Y c d e k = II
  where
   I : is-Π-Compact (fiber j k) {𝓦}
   I = Σ-is-Π-Compact c
        (λ x → decidable-propositions-are-Π-Compact
                (j x ＝ k)
                (discrete-types-are-sets d)
                (d (j x) k))

   II : is-discrete ((Y / j) k)
   II = discrete-to-power-Compact-is-discrete' fe' I (λ (x , _) → e x)

\end{code}
