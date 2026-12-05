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
