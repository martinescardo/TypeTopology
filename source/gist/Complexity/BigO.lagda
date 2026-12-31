Added by Theo Hepburn on 24 November 2026.

An Agda formalisation of the definition of Big O, with examples of functions
that are in particular Big O classes.

\begin{code}

{-# OPTIONS --safe --without-K #-}

module gist.Complexity.BigO where

open import MLTT.Spartan hiding (_^_ ; _+_)
open import Naturals.Addition
open import Naturals.Multiplication
open import Naturals.Properties
open import Naturals.Exponentiation
open import Naturals.Order renaming (_≤ℕ_ to _≤_ ; _<ℕ_ to _<_)

\end{code}

Given a function f(n) that has type ℕ → ℕ, we say that f(n) is in O(g(n)) if we
have a function g(n) that has type ℕ → ℕ such that for some positive
constants C and N₀:

∀n ≥ N₀.f(n) ≤ C · f(n)

We formalise this in Agda as:

\begin{code}

_∈O[_] : (f : ℕ → ℕ) → (g : ℕ → ℕ) → 𝓤₀  ̇
f ∈O[ g ] =  Σ c ꞉ ℕ , Σ N₀ ꞉ ℕ , Π n ꞉ ℕ , (N₀ ≤ n → f n ≤ c * (g n))

\end{code}

We prove that a function that always returns 17 is in O(1).

We choose C ＝ 17 and N₀ ＝ 0. We therefore have to show that
17 ≤ 17 * 1 ＝ 17 for all n ≥ 0, but n is not used, and
clearly 17 ≤ 17.

\begin{code}

17-is-constant : (λ _ → 17) ∈O[ (λ _ → 1) ]
17-is-constant = 17 , 0 , λ n → λ _ → ⋆

\end{code}

We prove that a function that always returns 17 is in O(n).

We choose C ＝ 17 and N₀ ＝ 1, as n ＝ 0 would lead to 17 * 0 ＝ 0 on the right
hand side, which is not ≥ 17.

If n ＝ 0, this is invalid as 0 ≤ 1.

If n ≥ 1, we let n ＝ n' + 1.

The left hand side is 17 ＝ 17 + 0, and the right hand side is
17 * (n' + 1) ＝ 17 + 17 * n'

Using ≤-n-monotone-left, we reduce this to 0 ≤ 17 * n',
which is true by definition.

\begin{code}

17-is-linear : (λ _ → 17) ∈O[ (λ n → n) ]
17-is-linear = 17 , 1 , γ
 where
  γ : (n : ℕ) → 1 ≤ n → 17 ≤ (17 * n)
  γ zero ()
  γ (succ n) ⋆ = ≤-n-monotone-left 0 (17 * n) 17 ⋆

\end{code}

We prove that a function that always returns 17 is in O(n ^ k) for any natural
number k.

We choose C ＝ 17 and N₀ ＝ 1, as n ＝ 0 would lead to 17 * 0 ^ k, which would
be 0 for k ≠ 0, on the right hand side, which is not ≥ 17.

If n = 0, this is invalid as 0 ≤ 1.

If n ≥ 1, we let n ＝ n' + 1.

The left hand side is 17 ＝ 17 * 1, and the right hand side is
17 * (n' + 1) ^ k.

Using `multiplication-preserves-order-left`, we reduce this to 1 ≤ (n' + 1) ^ k.

And we prove this using `exponential-positive-if-base-positive`.

\begin{code}

17-is-polynomial : (k : ℕ) →  (λ _ → 17) ∈O[ (λ n → n ^ k) ]
17-is-polynomial k = 17 , 1 , γ₂
 where
  γ₁ : (n : ℕ) → 1 ≤ (succ n) ^ k
  γ₁ n = (exponential-positive-if-base-positive (succ n) k ⋆)

  γ₂ : (n : ℕ) → 1 ≤ n → 17 ≤ (17 * n ^ k)
  γ₂ zero ()
  γ₂ (succ n) ⋆ = multiplication-preserves-order-left 17 1 (succ n ^ k) (γ₁ n)

\end{code}

We prove that a function that always returns 17 is O(k ^ n) for any natural
number k ≥ 1.

We choose C ＝ 17 and N₀ ＝ 0.

Let k = k' + 1.

The left hand side is 17 ＝ 17 * 1, and the right hand side is
17 * (k' + 1) ^ n.

Using `multiplication-preserves-order-left`, we reduce this to 1 ≤ (k' + 1) ^ n.

And we prove this using `exponential-positive-if-base-positive`.

\begin{code}

17-is-exponential : (k : ℕ) → 1 ≤ k → (λ _ → 17) ∈O[ (λ n → k ^ n) ]
17-is-exponential zero ()
17-is-exponential (succ k) 1≤k = 17 , 0 , γ₂
 where
  γ₁ : (n : ℕ) → 1 ≤ (succ k) ^ n
  γ₁ n = (exponential-positive-if-base-positive (succ k) n ⋆)

  γ₂ : (n : ℕ) → 0 ≤ n → 17 ≤ (17 * (succ k) ^ n)
  γ₂ n ⋆ = multiplication-preserves-order-left 17 1 (succ k ^ n) (γ₁ n)

\end{code}

We now generalise by showing that if a function f is in O(1), it is also in
O(n ^ k) for any k.

First, we write a helpful lemma `max-n-1-not-le-0` to show that for any natural
number n, we never have that max n 1 ≤ 0.

We use `bigger-or-equal-not-less` to show that if we have max n 1 ≤ 0, we cannot
have 0 < max n 1, which is that same as 1 ≤ max n 1.

However, using `max-≤-upper-bound'`, we do have 1 ≤ max n 1.

Contradiction. So we cannot have max n 1 ≤ 0.

\begin{code}

max-n-1-not-le-0 : (n : ℕ) → ¬ (max n 1 ≤ 0)
max-n-1-not-le-0 n le = γ₁ γ₂
 where
  γ₁ : ¬ (1 ≤ max n 1)
  γ₁ = bigger-or-equal-not-less (max n 1) 0 le

  γ₂ : 1 ≤ max n 1
  γ₂ = max-≤-upper-bound' 1 n

\end{code}

For some function on natural numbers f, if f is in O(1), we show that for any
natural number k we have that f is in O(n ^ k).

We call the constants for O(1) C and N₀, and the constants for O(n ^ k) C' and
N₀'.

Set C' ＝ C and N₀' ＝ max N₀ 1. We let g be the function that just returns 1 for
any input n > N₀.

If n ＝ 0, we have max N₀ 1 ≤ n ＝ 0. But by max-n-1-not-le-0 we cannot have
this. So this case is impossible.

If n ≥ 1, we let n ＝ n' + 1.

Since we have N₀ ≤ max N₀ 1 using `max-upper-bound`, and max N₀ 1 ≤ n' + 1
since N₀' ＝ max N₀ 1, we have N₀ ≤ n' + 1 by transitivity.

We can therefore use g to show that f (n' + 1) ≤ C.

We have that C ＝ C * 1 ≤ C * (n' + 1) ^ k by
`multiplication-preserves-order-left`, as 1 ≤ (n' + 1) ^ k by
`exponential-positive-if-base-positive`.

Since we have f (n' + 1) ≤ C, and C ≤ C * (n' + 1) ^ k,
we have f (n' + 1) ≤ C * (n' + 1) ^ k.

\begin{code}

constant-implies-polynomial : (f : ℕ → ℕ)
                            → f ∈O[ (λ _ → 1) ]
                            → (k : ℕ)
                            → f ∈O[ (λ n → n ^ k) ]
constant-implies-polynomial f (C , N₀ , g) k = C , max N₀ 1 , γ
 where
  γ : (n : ℕ) → max N₀ 1 ≤ n → f n ≤ C * n ^ k
  γ zero le = 𝟘-elim (max-n-1-not-le-0 N₀ le)
  γ (succ n) le = ≤-trans (f (succ n)) C (C * succ n ^ k) γ₂ γ₄
   where
    γ₁ : N₀ ≤ succ n
    γ₁ = ≤-trans N₀ (max N₀ 1) (succ n) (max-≤-upper-bound N₀ 1) le

    γ₂ : f (succ n) ≤ C
    γ₂ = g (succ n) γ₁

    γ₃ : 1 ≤ succ n ^ k
    γ₃ = exponential-positive-if-base-positive (succ n) k ⋆

    γ₄ : C ≤ (C * succ n ^ k)
    γ₄ = multiplication-preserves-order-left C 1 (succ n ^ k) γ₃

\end{code}

In fact, if a function f is in O(n ^ k), it is also in O(n ^ l) for any k ≤ l.

We call the constants for O(n ^ k) C and N₀, and the constants for O(n ^ l)
C' and N₀'.

Set C' ＝ C and N₀' ＝ max N₀ 1. We let g be the function that returns n ^ k for
any input n > N₀.

If n ＝ 0, we have max N₀ 1 ≤ n ＝ 0. But by max-n-1-not-le-0 we cannot have
this. So this case is impossible.

If n ≥ 1, we let n ＝ n' + 1.

Since we have N₀ ≤ max N₀ 1 using `max-upper-bound`, and max N₀ 1 ≤ n' + 1
since N₀' ＝ max N₀ 1, we have N₀ ≤ n' + 1 by transitivity.

We can therefore use g to show that f (n' + 1) ≤ C * (n' + 1) ^ k.

Using `exponentiation-preserves-order-left`, we show that (n' + 1) ^ k ≤
(n' + 1) ^ l, since we have that k ≤ l, and by `positive-not-zero` we know
that (n' + 1) ≠ 0.

We therefore have that C * (n' + 1) ^ k ≤ C * (n' + 1) ^ l using
`multiplication-preserves-order-left`.

Since we have f (n' + 1) ≤ C * (n' + 1) ^ k, and
C * (n' + 1) ^ k ≤ C * (n' + 1) ^ l, we therefore have
f (n' + 1) ≤ C * (n' + 1) ^ l by transitivity.

\begin{code}

polynomial-implies-ge-polynomial : (f : ℕ → ℕ)
                                 → (k : ℕ)
                                 → f ∈O[ (λ n → n ^ k) ]
                                 → (l : ℕ)
                                 → k ≤ l
                                 → f ∈O[ (λ n → n ^ l) ]
polynomial-implies-ge-polynomial f k (C , (N₀ , g)) l k≤l = C , max N₀ 1 , γ
 where
  γ : (n : ℕ) → max N₀ 1 ≤ n → f n ≤ C * n ^ l
  γ zero le = 𝟘-elim (max-n-1-not-le-0 N₀ le)
  γ (succ n) le = ≤-trans (f (succ n)) (C * succ n ^ k) (C * succ n ^ l) γ₂ γ₅
   where
    γ₁ : N₀ ≤ succ n
    γ₁ = ≤-trans N₀ (max N₀ 1) (succ n) (max-≤-upper-bound N₀ 1) le

    γ₂ : f (succ n) ≤ C * (succ n) ^ k
    γ₂ = g (succ n) γ₁

    γ₃ : succ n ≠ 0
    γ₃ = positive-not-zero n

    γ₄ : succ n ^ k ≤ succ n ^ l
    γ₄ = exponentiation-preserves-order-left (succ n) k l (inl γ₃) k≤l

    γ₅ : C * succ n ^ k ≤ C * succ n ^ l
    γ₅ = multiplication-preserves-order-left C (succ n ^ k) (succ n ^ l) γ₄

\end{code}

We can therefore write an alternative proof `constant-implies-polynomial'` that
simply uses `polynomial-implies-ge-polynomial`.

\begin{code}

constant-implies-polynomial' : (f : ℕ → ℕ)
                            → f ∈O[ (λ _ → 1) ]
                            → (k : ℕ)
                            → f ∈O[ (λ n → n ^ k) ]
constant-implies-polynomial' f bigO k
 = polynomial-implies-ge-polynomial f 0 bigO k ⋆

\end{code}

We show that if a function is not in O(n ^ k) for some k, then it is not in
O(n ^ l) for some l ≤ k.

We prove this by contradiction. Suppose that our function f is not in O(n ^ k),
but for some l ≤ k it is in O(n ^ l).

Then we could use `polynomial-implies-ge-polynomial` to show that it is in
O(n ^ k), creating a contradiction.

\begin{code}

not-polynomial-implies-not-le-polynomial : (f : ℕ → ℕ)
                                         → (k : ℕ)
                                         → ¬ (f ∈O[ (λ n → n ^ k) ])
                                         → (l : ℕ)
                                         → (l ≤ k)
                                         → ¬ (f ∈O[ (λ n → n ^ l) ])
not-polynomial-implies-not-le-polynomial f k not-big-o₁ l l≤k big-o₂
 = not-big-o₁ (polynomial-implies-ge-polynomial f l big-o₂ k l≤k)

\end{code}

An example of a linear function.

For some given n, we return 23 + 9 * n.

\begin{code}

linear-example : ℕ → ℕ
linear-example n = 23 + 9 * n

\end{code}

Proof that `linear-example` is not in O(1).

We prove by contradiction. Suppose that `linear-example` is O(1).
For some C and N₀, we have that 23 + 9 * n ≤ C * 1 ＝ C for all n ≥ N₀.

Let m = max C N₀.

Therefore, we have 23 + 9 * m ≤ C, as m is ≥ N₀ by `max-≤-upper-bound'`.

We also have that C ＝ C * 1 ≤ m * 9 by `≤-multiplying`, as C ≤ m by
`max-≤-upper-bound` and since 1 ≤ 9.

We therefore have that C ≤ 9 * m by `mult-commutativity`.

Since we have 23 + 9 * m ≤ C, and C ≤ 9 * m, we therefore have
23 + 9 * m ≤ 9 * m by transitivity.

By `bigger-or-equal-not-less`, we therefore cannot have that
9 * m < 23 + 9 * m.

But by `<-n-monotone-left` and `addition-commutativity`, we have that
9 * m < 9 * m + 23 ＝ 23 + 9 * m, which is a contradiction.

So `linear-example` cannot be in O(1).

\begin{code}

linear-example-is-not-constant : ¬ (linear-example ∈O[ (λ _ → 1) ])
linear-example-is-not-constant (C , N₀ , f)
 =  γ₅ γ₈
 where
  m : ℕ
  m = max C N₀

  γ₁ : 23 + 9 * m ≤ C
  γ₁ = f m (max-≤-upper-bound' N₀ C)

  γ₂ : C ≤ m * 9
  γ₂ = ≤-multiplying C m 1 9 (max-≤-upper-bound C N₀) ⋆

  γ₃ : C ≤ 9 * m
  γ₃ = transport (C ≤_) (mult-commutativity m 9) γ₂

  γ₄ : 23 + (9 * m) ≤ (9 * m)
  γ₄ = ≤-trans (23 + 9 * m) C (9 * m) γ₁ γ₃

  γ₅ : ¬ ((9 * m) < 23 + (9 * m))
  γ₅ = bigger-or-equal-not-less (23 + (9 * m)) (9 * m) γ₄

  γ₆ : (9 * m) + 23 ＝ 23 + (9 * m)
  γ₆ = addition-commutativity (9 * m) 23

  γ₇ : (9 * m) < (9 * m) + 23
  γ₇ = <-n-monotone-left 0 23 (9 * m) ⋆

  γ₈ : (9 * m) < 23 + (9 * m)
  γ₈ = transport ((9 * m) <_) γ₆ γ₇ 

\end{code}

We show that linear-example is in O(n).

We choose C ＝ 32 and N₀ ＝ 1. If n ＝ 0, we would have 23
on the left hand side and 0 on the right, and 23 > 0.

Let n = n' + 1. The left hand side is 23 + 9 * (n' + 1),
and the right hand side is 32 * (n' + 1).

We use positive-not-zero to get n' + 1 ≠ 0, meaning that we
can use absorb constant to get 23 + 9 * (n' + 1) ≤ 32 * (n' + 1).

\begin{code}

linear-example-is-linear : linear-example ∈O[ (λ n → n) ]
linear-example-is-linear = 32 , 1 , γ
 where
  γ : (n : ℕ) → 1 ≤ n → 23 + 9 * n ≤ 32 * n
  γ zero ()
  γ (succ n) ⋆ = absorb-constant 9 23 (succ n) (positive-not-zero n)

\end{code}

We can use `polynomial-implies-ge-polynomial` to show that
`linear-example` is in O(n ^ k) for k ≥ 1.

\begin{code}

linear-example-is-polynomial : (k : ℕ)
                             → (1 ≤ k)
                             → linear-example ∈O[ (λ n → n ^ k) ]
linear-example-is-polynomial
 = polynomial-implies-ge-polynomial linear-example 1 linear-example-is-linear

\end{code}

An example of a polynomial function.

For some given n, we return 12 + 3 * n + 7 * n ^ 3.

\begin{code}

cubic-example : ℕ → ℕ
cubic-example n = 12 + 3 * n + 7 * n ^ 3

\end{code}

Proof that `cubic-example` is not in O(n ^ 2).

We prove by contradiction. Suppose that `cubic-example` is O(n ^ 2).
For some C and N₀, we have that 12 + 3 * n + 7 * n ^ 3 ≤ C * n ^ 2
for all n ≥ N₀.

Let m = max C N₀.

Therefore, we have 12 + 3 * m + 7 * m ^ 3 ≤ C * m ^ 2, as m is ≥ N₀ by
`max-≤-upper-bound'`.

We also have that C * m ^ 2 ≤ m * m ^ 2 ＝ m ^ 3, by
`multiplication-preserves-order`, as C ≤ m by `max-≤-upper-bound`.

By `multiplication-preserves-order`, we have m ^ 3 ＝ 1 * m ^ 3 ≤ 7 * m ^ 3.

By transitivity, we therefore have C * m ^ 2 ≤ 7 * m ^ 3.

Since we have that 12 + 3 * m + 7 * m ^ 3 ≤ C * m ^ 2, we also have by
transitivity that 12 + 3 * m + 7 * m ^ 3 ≤ 7 * m ^ 3.

By `bigger-or-equal-not-less`, we know that we can't have
7 * m ^ 3 < 12 + 3 * m + 7 * m ^ 3.

But by `<-n-monotone-left`, we have
7 * m ^ 3 < 7 * m ^ 3 + (12 + 3 * m) ＝ 12 + 3 * m + 7 * m ^ 3,
as 0 < 12 + 3 * m by <-+.

So `cubic-example` cannot be in O(n ^ 2).

\begin{code}

cubic-example-is-not-quadratic : ¬ (cubic-example ∈O[ (λ n → n ^ 2) ])
cubic-example-is-not-quadratic (C , N₀ , f) = γ₇ γ₁₁
 where
  m : ℕ
  m = max C N₀

  γ₁ : 12 + 3 * m + 7 * m ^ 3 ≤ C * m ^ 2
  γ₁ = f m (max-≤-upper-bound' N₀ C)

  γ₂ : C * m ^ 2 ≤ m ^ 3
  γ₂ = multiplication-preserves-order C m (m ^ 2) (max-≤-upper-bound C N₀)

  γ₃ : 1 * m ^ 3 ≤ 7 * m ^ 3
  γ₃ = multiplication-preserves-order 1 7 (m ^ 3) ⋆

  γ₄ : m ^ 3 ≤ 7 * m ^ 3
  γ₄ = transport (_≤ 7 * m ^ 3) (mult-commutativity 1 ( m ^ 3)) γ₃

  γ₅ : C * m ^ 2 ≤ 7 * m ^ 3
  γ₅ = ≤-trans (C * m ^ 2) (m ^ 3) (7 * m ^ 3) γ₂ γ₄

  γ₆ : 12 + 3 * m + 7 * m ^ 3 ≤ 7 * m ^ 3
  γ₆ = ≤-trans (12 + 3 * m + 7 * m ^ 3) (C * m ^ 2) (7 * m ^ 3) γ₁ γ₅

  γ₇ : ¬ (7 * m ^ 3 < 12 + 3 * m + 7 * m ^ 3)
  γ₇ = bigger-or-equal-not-less (12 + 3 * m + 7 * m ^ 3) (7 * m ^ 3) γ₆

  γ₈ : 7 * m ^ 3 + (12 + 3 * m) ＝ 12 + 3 * m + 7 * m ^ 3
  γ₈ = addition-commutativity (7 * m ^ 3) (12 + 3 * m)

  γ₉ : 0 < 12 + 3 * m
  γ₉ = <-+ 0 12 (3 * m) ⋆

  γ₁₀ : 7 * m ^ 3 < 7 * m ^ 3 + (12 + 3 * m)
  γ₁₀ = <-n-monotone-left 0 (12 + 3 * m) (7 * m ^ 3) γ₉

  γ₁₁ : 7 * m ^ 3 < 12 + 3 * m + 7 * m ^ 3
  γ₁₁ = transport (7 * m ^ 3 <_) γ₈ γ₁₀

\end{code}

We show that `cubic-example` is therefore not in O(1) or O(n) using
`not-polynomial-implies-not-le-polynomial`.

\begin{code}

cubic-example-not-linear : ¬ (cubic-example ∈O[ (λ n → n ^ 1) ])
cubic-example-not-linear
 = not-polynomial-implies-not-le-polynomial
    cubic-example
     2
      cubic-example-is-not-quadratic
       1
        ⋆

cubic-example-not-constant : ¬ (cubic-example ∈O[ (λ _ → 1) ])
cubic-example-not-constant
 = not-polynomial-implies-not-le-polynomial
    cubic-example
     2
      cubic-example-is-not-quadratic
       0
        ⋆

\end{code}

We show that `cubic-example` is in O(n ^ 3)

We choose C ＝ 22 and N₀ ＝ 1.

If n is zero, this is invalid as 0 ≤ N₀ ＝ 1.

For n ≥ 0, we have n ≠ 0 through `positive-not-zero`.

We therefore can use `absorb-constant` to get 12 + 3 * n ≤ 15 * n, and
`≤-n-monotone-right` to get 12 + 3 * n + 7 * n ^ 3 ≤ 15 * n + 7 * n ^ 3.

We can also use `exponent-addition` to get 15 * n + 7 * n ^ 3 ≤ 22 * n ^ 3.

By transitivity, we therefore have 12 + 3 * n + 7 * n ^ 3 ≤ 22 * n ^ 3.

\begin{code}

cubic-example-is-cubic : cubic-example ∈O[ (λ n → n ^ 3) ]
cubic-example-is-cubic = 22 , 1 , γ
 where
  γ : (n : ℕ) → (1 ≤ n) → cubic-example n ≤ 22 * n ^ 3
  γ zero ()
  γ n@(succ _) le =
   ≤-trans (12 + 3 * n + 7 * n ^ 3) (15 * n + 7 * n ^ 3) (22 * n ^ 3) γ₃ γ₄
    where
     γ₁ : n ≠ 0
     γ₁ = positive-not-zero _

     γ₂ : 12 + 3 * n ≤ 15 * n
     γ₂ = absorb-constant 3 12 n γ₁

     γ₃ : 12 + 3 * n + 7 * n ^ 3 ≤ 15 * n + 7 * n ^ 3
     γ₃ = ≤-n-monotone-right (12 + 3 * n) (15 * n) (7 * n ^ 3) γ₂

     γ₄ : 15 * n + 7 * n ^ 3 ≤ 22 * n ^ 3
     γ₄ = exponent-addition 15 7 1 3 n (inl γ₁) ⋆

\end{code}

We show that `cubic-example` is therefore in O(n ^ k) for all 3 ≤ k using
`polynomial-implies-ge-polynomial`.

\begin{code}

cubic-example-is-polynomial : (k : ℕ)
                            → 3 ≤ k
                            → cubic-example ∈O[ (λ n → n ^ k) ]
cubic-example-is-polynomial
 = polynomial-implies-ge-polynomial cubic-example 3 cubic-example-is-cubic

\end{code}