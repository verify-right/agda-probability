{-# OPTIONS --safe --without-K #-}
-- Closed-form upper bounds for the weighted geometric sums
--   Σ_{i<N} (2i+1)^e x^(2i+1),   e = 0, 1, 2,
-- in cleared integer form.  Write x = a/b, s = b² − a² and r = b² = a² + s.
-- Multiplying the e-th sum by b^(2N−1) gives the integer
--   T e N = Σ_{i<N} (2i+1)^e a^(2i+1) r^(N−1−i),   T e (N+1) = r·T e N + (2N+1)^e a^(2N+1).
-- With  π = (a²)^N,  ρ = r^N,  d = 2N+1  the exact identities are
--   s·T 0 N + a π                                    = a ρ
--   s²·T 1 N + a π (d s + 2a²)                       = a (r + a²) ρ
--   s³·T 2 N + a π (d² s² + 4 d a² s + 4 a² (r+a²)) = a (r² + 6 a² r + a⁴) ρ.
-- They are the finite versions of Σ x^(2i+1) = x/(1−x²), Σ (2i+1) x^(2i+1) =
-- x(1+x²)/(1−x²)², Σ (2i+1)² x^(2i+1) = x(1+6x²+x⁴)/(1−x²)³ (Lemma 13 of the
-- fermionic state count); the remainder is the tail of the series, which is
-- nonnegative.  The bounds follow by dropping it.
module Arithmetic.GeometricSizing where

open import Data.Nat.Base using (ℕ; zero; suc; z≤n)
open import Data.Integer.Base using (ℤ; 0ℤ; _+_; _*_; _≤_; +_; +≤+; nonNegative)
import Data.Integer.Properties as ℤ
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)

pw : ℤ → ℕ → ℤ
pw x zero    = + 1
pw x (suc n) = x * pw x n

-- d = 2N+1 as an integer.
dd : ℕ → ℤ
dd zero    = + 1
dd (suc N) = dd N + + 2

0≤+ : ∀ {x y} → 0ℤ ≤ x → 0ℤ ≤ y → 0ℤ ≤ x + y
0≤+ px py = ℤ.≤-trans (+≤+ z≤n) (ℤ.+-mono-≤ px py)

0≤* : ∀ {x y} → 0ℤ ≤ x → 0ℤ ≤ y → 0ℤ ≤ x * y
0≤* {x} {y} px py = ℤ.≤-trans (+≤+ z≤n) (ℤ.*-monoʳ-≤-nonNeg y {{nonNegative py}} px)

0≤pw : ∀ {x} → 0ℤ ≤ x → ∀ n → 0ℤ ≤ pw x n
0≤pw px zero    = +≤+ z≤n
0≤pw px (suc n) = 0≤* px (0≤pw px n)

-- x + y ≡ z with y ≥ 0 gives x ≤ z.
drop-rem : ∀ {x y z} → x + y ≡ z → 0ℤ ≤ y → x ≤ z
drop-rem {x} {y} {z} eq py =
  ℤ.≤-trans (ℤ.≤-reflexive (sym (ℤ.+-identityʳ x))) (ℤ.≤-trans (ℤ.+-monoʳ-≤ x py) (ℤ.≤-reflexive eq))

swap : ∀ r c ρ → r * (c * ρ) ≡ c * (r * ρ)
swap = solve-∀

-- A sizing: weight wt, power S of s, remainder R(d, π) and bound C, with the
-- two polynomial identities that make the invariant inductive.
record Sizing : Set where
  field
    wt   : ℤ → ℤ
    S    : ℤ → ℤ                 -- s^(e+1)
    R    : ℤ → ℤ → ℤ → ℤ → ℤ    -- a s d π
    C    : ℤ → ℤ → ℤ            -- a s
    R-nonneg : ∀ {a s d π} → 0ℤ ≤ a → 0ℤ ≤ s → 0ℤ ≤ d → 0ℤ ≤ π → 0ℤ ≤ R a s d π
    base : ∀ a s → R a s (+ 1) (+ 1) ≡ C a s
    step : ∀ a s d π t →
      S s * ((a * a + s) * t + wt d * (a * π)) + R a s (d + + 2) (a * a * π)
      ≡ (a * a + s) * (S s * t + R a s d π)

module _ (Σ : Sizing) where
  open Sizing Σ

  T : ℤ → ℤ → ℕ → ℤ
  T a s zero    = 0ℤ
  T a s (suc N) = (a * a + s) * T a s N + wt (dd N) * (a * pw (a * a) N)

  invariant : ∀ a s N → S s * T a s N + R a s (dd N) (pw (a * a) N) ≡ C a s * pw (a * a + s) N
  invariant a s zero    =
    trans (cong (_+ R a s (+ 1) (+ 1)) (ℤ.*-zeroʳ (S s)))
      (trans (ℤ.+-identityˡ _) (trans (base a s) (sym (ℤ.*-identityʳ _))))
  invariant a s (suc N) =
    trans (step a s (dd N) (pw (a * a) N) (T a s N))
      (trans (cong ((a * a + s) *_) (invariant a s N)) (swap (a * a + s) (C a s) (pw (a * a + s) N)))

  -- s^(e+1) · T ≤ C · r^N, for a, s ≥ 0.
  sizing : ∀ {a s} → 0ℤ ≤ a → 0ℤ ≤ s → ∀ N → S s * T a s N ≤ C a s * pw (a * a + s) N
  sizing {a} {s} pa ps N =
    drop-rem (invariant a s N)
      (R-nonneg pa ps (dd≥0 N) (0≤pw (0≤* pa pa) N))
    where
    dd≥0 : ∀ N → 0ℤ ≤ dd N
    dd≥0 zero    = +≤+ z≤n
    dd≥0 (suc N) = 0≤+ (dd≥0 N) (+≤+ z≤n)

n2 : 0ℤ ≤ + 2
n2 = +≤+ z≤n
n4 : 0ℤ ≤ + 4
n4 = +≤+ z≤n

-- The three instances.
sizing₀ sizing₁ sizing₂ : Sizing
sizing₀ = record
  { wt = λ d → + 1 ; S = λ s → s
  ; R = λ a s d π → a * π
  ; C = λ a s → a
  ; R-nonneg = λ pa ps pd pπ → 0≤* pa pπ
  ; base = λ a s → ℤ.*-identityʳ a
  ; step = λ a s d π t → stp a s d π t }
  where
  stp : ∀ a s d π t → s * ((a * a + s) * t + + 1 * (a * π)) + a * (a * a * π) ≡ (a * a + s) * (s * t + a * π)
  stp = solve-∀
sizing₁ = record
  { wt = λ d → d ; S = λ s → s * s
  ; R = λ a s d π → a * π * (d * s + + 2 * (a * a))
  ; C = λ a s → a * ((a * a + s) + a * a)
  ; R-nonneg = λ pa ps pd pπ → 0≤* (0≤* pa pπ) (0≤+ (0≤* pd ps) (0≤* n2 (0≤* pa pa)))
  ; base = λ a s → b1 a s
  ; step = λ a s d π t → stp a s d π t }
  where
  b1 : ∀ a s → a * + 1 * (+ 1 * s + + 2 * (a * a)) ≡ a * ((a * a + s) + a * a)
  b1 = solve-∀
  stp : ∀ a s d π t → s * s * ((a * a + s) * t + d * (a * π)) + a * (a * a * π) * ((d + + 2) * s + + 2 * (a * a))
        ≡ (a * a + s) * (s * s * t + a * π * (d * s + + 2 * (a * a)))
  stp = solve-∀
sizing₂ = record
  { wt = λ d → d * d ; S = λ s → s * s * s
  ; R = λ a s d π → a * π * (d * d * (s * s) + + 4 * d * (a * a) * s + + 4 * (a * a) * ((a * a + s) + a * a))
  ; C = λ a s → a * ((a * a + s) * (a * a + s) + + 6 * (a * a) * (a * a + s) + a * a * (a * a))
  ; R-nonneg = λ pa ps pd pπ → 0≤* (0≤* pa pπ) (nn pa ps pd)
  ; base = λ a s → b2 a s
  ; step = λ a s d π t → stp a s d π t }
  where
  nn : ∀ {a s d} → 0ℤ ≤ a → 0ℤ ≤ s → 0ℤ ≤ d →
       0ℤ ≤ d * d * (s * s) + + 4 * d * (a * a) * s + + 4 * (a * a) * ((a * a + s) + a * a)
  nn pa ps pd =
    0≤+ (0≤+ (0≤* (0≤* pd pd) (0≤* ps ps)) (0≤* (0≤* (0≤* n4 pd) (0≤* pa pa)) ps))
        (0≤* (0≤* n4 (0≤* pa pa)) (0≤+ (0≤+ (0≤* pa pa) ps) (0≤* pa pa)))
  b2 : ∀ a s → a * + 1 * (+ 1 * + 1 * (s * s) + + 4 * + 1 * (a * a) * s + + 4 * (a * a) * ((a * a + s) + a * a))
        ≡ a * ((a * a + s) * (a * a + s) + + 6 * (a * a) * (a * a + s) + a * a * (a * a))
  b2 = solve-∀
  stp : ∀ a s d π t → s * s * s * ((a * a + s) * t + d * d * (a * π))
        + a * (a * a * π) * ((d + + 2) * (d + + 2) * (s * s) + + 4 * (d + + 2) * (a * a) * s + + 4 * (a * a) * ((a * a + s) + a * a))
        ≡ (a * a + s) * (s * s * s * t + a * π * (d * d * (s * s) + + 4 * d * (a * a) * s + + 4 * (a * a) * ((a * a + s) + a * a)))
  stp = solve-∀

-- Cleared Lemma 13: with x = a/b, a² + s = b², and the integer sums T e N above,
--   s·T₀ ≤ a·b^(2N),  s²·T₁ ≤ a(b²+a²)·b^(2N),  s³·T₂ ≤ a(b⁴+6a²b²+a⁴)·b^(2N).
T₀ T₁ T₂ : ℤ → ℤ → ℕ → ℤ
T₀ = T sizing₀
T₁ = T sizing₁
T₂ = T sizing₂

bound₀ : ∀ {a s} → 0ℤ ≤ a → 0ℤ ≤ s → ∀ N → s * T₀ a s N ≤ a * pw (a * a + s) N
bound₀ = sizing sizing₀

bound₁ : ∀ {a s} → 0ℤ ≤ a → 0ℤ ≤ s → ∀ N →
  s * s * T₁ a s N ≤ a * ((a * a + s) + a * a) * pw (a * a + s) N
bound₁ = sizing sizing₁

bound₂ : ∀ {a s} → 0ℤ ≤ a → 0ℤ ≤ s → ∀ N →
  s * s * s * T₂ a s N
  ≤ a * ((a * a + s) * (a * a + s) + + 6 * (a * a) * (a * a + s) + a * a * (a * a)) * pw (a * a + s) N
bound₂ = sizing sizing₂
