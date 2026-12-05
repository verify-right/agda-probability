{-# OPTIONS --safe --without-K #-}
-- Finite Cauchy–Schwarz over ℕ: (Σᵢ xᵢ)² ≤ k·Σᵢ xᵢ² for k terms (`cauchy-schwarz`).
--
-- Applied to representation counts r(s) = #{(a, b) ∈ A² : a + b = s} over the
-- sumset A + A (k = |A + A| terms, Σ r = |A|², Σ r² = E(A)) it gives
--   |A|⁴ ≤ E(A)·|A + A|.
-- The inequality goes one way only: high energy does not imply that the
-- whole of A has small doubling (that needs Balog–Szemerédi–Gowers).
-- Proof: 2ab ≤ a² + b² (`am-gm`) summed against the tail, then induction.
module Probability.CauchySchwarz where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≤_; z≤n)
import Data.Nat.Properties as N
open import Data.List.Base using (List; []; _∷_; length; map; sum)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (inj₁; inj₂)

am-gm : ∀ a b → 2 * (a * b) ≤ a * a + b * b
am-gm a b with N.≤-total a b
... | inj₁ a≤b = subst (λ c → 2 * (a * c) ≤ a * a + c * c) (N.m+[n∸m]≡n a≤b) (N.≤-trans (N.m≤m+n _ _) (N.≤-reflexive (expand a (b Data.Nat.Base.∸ a))))
  where
  import Data.Nat.Base
  expand : ∀ a d → 2 * (a * (a + d)) + d * d ≡ a * a + (a + d) * (a + d)
  expand = solve-∀
... | inj₂ b≤a = subst (λ c → 2 * (c * b) ≤ c * c + b * b) (N.m+[n∸m]≡n b≤a) (N.≤-trans (N.m≤m+n _ _) (N.≤-reflexive (expand b (a Data.Nat.Base.∸ b))))
  where
  import Data.Nat.Base
  expand : ∀ b d → 2 * ((b + d) * b) + d * d ≡ (b + d) * (b + d) + b * b
  expand = solve-∀

squares : List ℕ → ℕ
squares xs = sum (map (λ x → x * x) xs)

private
  -- 2a·Σx ≤ k·a² + Σx².
  cross : ∀ a xs → 2 * (a * sum xs) ≤ length xs * (a * a) + squares xs
  cross a [] = N.≤-reflexive (cong (2 *_) (N.*-zeroʳ a))
  cross a (x ∷ xs) = N.≤-trans (N.≤-reflexive (split a x (sum xs)))
    (N.≤-trans (N.+-mono-≤ (am-gm a x) (cross a xs)) (N.≤-reflexive (regroup (a * a) (x * x) (length xs * (a * a)) (squares xs))))
    where
    split : ∀ a x s → 2 * (a * (x + s)) ≡ 2 * (a * x) + 2 * (a * s)
    split = solve-∀
    regroup : ∀ p q r t → (p + q) + (r + t) ≡ (p + r) + (q + t)
    regroup = solve-∀

cauchy-schwarz : ∀ xs → sum xs * sum xs ≤ length xs * squares xs
cauchy-schwarz [] = z≤n
cauchy-schwarz (a ∷ xs) = begin
  (a + S) * (a + S)                                    ≡⟨ expand a S ⟩
  a * a + 2 * (a * S) + S * S                          ≤⟨ N.+-mono-≤ (N.+-monoʳ-≤ (a * a) (cross a xs)) (cauchy-schwarz xs) ⟩
  a * a + (k * (a * a) + Q) + k * Q                    ≡⟨ collect (a * a) k Q ⟩
  suc k * (a * a + Q) ∎
  where
  open N.≤-Reasoning
  S = sum xs
  k = length xs
  Q = squares xs
  expand : ∀ a s → (a + s) * (a + s) ≡ a * a + 2 * (a * s) + s * s
  expand = solve-∀
  collect : ∀ p k q → p + (k * p + q) + k * q ≡ suc k * (p + q)
  collect = solve-∀

------------------------------------------------------------------------
-- Weighted form and the second-moment method.
--
-- `weighted`: (Σ μᵢxᵢ)² ≤ (Σ μᵢ)(Σ μᵢxᵢ²).
-- `second-moment`: for X ≥ 0 under a finite law μ,
--   (E X)² ≤ Pr[X > 0]·E[X²]   (unnormalized: (Σμ X)² ≤ μ(X > 0)·Σμ X²),
-- hence Pr[X = 0] ≤ Var X / E[X²]. This is the subtraction-free finite
-- form of the second-moment method (Alon–Spencer, The Probabilistic
-- Method, §4.1; ProbMethodCombinatorics `prob_eq_zero_le_variance_div_sq`
-- is the measure-theoretic Chebyshev form). It needs no independence and
-- applies on fixed-weight slices.

open import Probability.FixedWeight using (total)
open import Data.Bool.Base using (Bool; true; false)

private
  -- 2·μν·ab ≤ μν(a² + b²).
  am-gm-weighted : ∀ m v a b → 2 * (m * a * (v * b)) ≤ m * v * (a * a) + v * m * (b * b)
  am-gm-weighted m v a b = N.≤-trans (N.≤-reflexive (lhs m v a b)) (N.≤-trans (N.*-monoʳ-≤ (m * v) (am-gm a b)) (N.≤-reflexive (rhs m v a b)))
    where
    lhs : ∀ m v a b → 2 * (m * a * (v * b)) ≡ m * v * (2 * (a * b))
    lhs = solve-∀
    rhs : ∀ m v a b → m * v * (a * a + b * b) ≡ m * v * (a * a) + v * m * (b * b)
    rhs = solve-∀

module _ {A : Set} (μ x : A → ℕ) where
  Σμ Σμx Σμxx : List A → ℕ
  Σμ = total μ
  Σμx = total (λ i → μ i * x i)
  Σμxx = total (λ i → μ i * (x i * x i))

  private
    cross-w : ∀ a xs → 2 * (μ a * x a * Σμx xs) ≤ μ a * (x a * x a) * Σμ xs + μ a * Σμxx xs
    cross-w a [] = N.≤-trans (N.≤-reflexive (cong (2 *_) (N.*-zeroʳ (μ a * x a)))) z≤n
    cross-w a (b ∷ xs) = N.≤-trans (N.≤-reflexive (split (μ a * x a) (μ b * x b) (Σμx xs)))
      (N.≤-trans (N.+-mono-≤ (am-gm-weighted (μ a) (μ b) (x a) (x b)) (cross-w a xs))
        (N.≤-reflexive (regroup (μ a) (μ b) (x a * x a) (x b * x b) (Σμ xs) (Σμxx xs))))
      where
      split : ∀ p q s → 2 * (p * (q + s)) ≡ 2 * (p * q) + 2 * (p * s)
      split = solve-∀
      regroup : ∀ m v a2 b2 S Q → (m * v * a2 + v * m * b2) + (m * a2 * S + m * Q) ≡ m * a2 * (v + S) + m * (v * b2 + Q)
      regroup = solve-∀

  weighted : ∀ xs → Σμx xs * Σμx xs ≤ Σμ xs * Σμxx xs
  weighted [] = z≤n
  weighted (a ∷ xs) = begin
    (p + S) * (p + S)                                   ≡⟨ expand p S ⟩
    p * p + 2 * (p * S) + S * S                         ≤⟨ N.+-mono-≤ (N.≤-trans (N.+-monoʳ-≤ (p * p) (cross-w a xs)) N.≤-refl) (weighted xs) ⟩
    p * p + (μ a * (x a * x a) * Σμ xs + μ a * Σμxx xs) + Σμ xs * Σμxx xs
                                                        ≡⟨ collect (μ a) (x a) (Σμ xs) (Σμxx xs) ⟩
    (μ a + Σμ xs) * (μ a * (x a * x a) + Σμxx xs) ∎
    where
    open N.≤-Reasoning
    p = μ a * x a
    S = Σμx xs
    expand : ∀ a s → (a + s) * (a + s) ≡ a * a + 2 * (a * s) + s * s
    expand = solve-∀
    collect : ∀ m y M Q → m * y * (m * y) + (m * (y * y) * M + m * Q) + M * Q ≡ (m + M) * (m * (y * y) + Q)
    collect = solve-∀

positive : ℕ → ℕ
positive zero = 0
positive (suc _) = 1

-- (Σ μ X)² ≤ μ(X > 0)·Σ μ X².
second-moment : ∀ {A : Set} (μ X : A → ℕ) xs →
  total (λ i → μ i * X i) xs * total (λ i → μ i * X i) xs ≤ total (λ i → μ i * positive (X i)) xs * total (λ i → μ i * (X i * X i)) xs
second-moment μ X xs = subst₃ (weighted (λ i → μ i * positive (X i)) X xs)
  where
  open import Relation.Binary.PropositionalEquality using (cong₂)
  pos-x : ∀ m x → m * positive x * x ≡ m * x
  pos-x m zero = trans (N.*-zeroʳ (m * 0)) (sym (N.*-zeroʳ m))
  pos-x m (suc x) = cong (_* suc x) (N.*-identityʳ m)
  pos-xx : ∀ m x → m * positive x * (x * x) ≡ m * (x * x)
  pos-xx m zero = trans (N.*-zeroʳ (m * 0)) (sym (N.*-zeroʳ m))
  pos-xx m (suc x) = cong (_* (suc x * suc x)) (N.*-identityʳ m)
  subst₃ : _ → _
  subst₃ h = subst₂′ h
    where
    tc = Probability.FixedWeight.total-cong
    subst₂′ : total (λ i → μ i * positive (X i) * X i) xs * total (λ i → μ i * positive (X i) * X i) xs
              ≤ total (λ i → μ i * positive (X i)) xs * total (λ i → μ i * positive (X i) * (X i * X i)) xs →
              total (λ i → μ i * X i) xs * total (λ i → μ i * X i) xs
              ≤ total (λ i → μ i * positive (X i)) xs * total (λ i → μ i * (X i * X i)) xs
    subst₂′ h rewrite tc (λ i → pos-x (μ i) (X i)) xs | tc (λ i → pos-xx (μ i) (X i)) xs = h
    import Probability.FixedWeight
