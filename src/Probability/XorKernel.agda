{-# OPTIONS --safe --without-K #-}
-- Adding independent uniform fixed-weight noise: the exact weight kernel.
--
-- For every fixed word A of length n and every b, z,
--   #{v : |v| = b, |A ⊕ v| = z}
--     = Σ_{j ≤ b, |A| + b = z + 2j} C(|A|, j)·C(n − |A|, b − j)   (`xor-kernel`),
-- because |A ⊕ v| = |A| + |v| − 2|A ∧ v| (`WordMoments.xor-weight`) and the
-- overlap |A ∧ v| of a uniform weight-b word is hypergeometric
-- (`FixedWeight.overlap-law`). The right side depends on A only through
-- |A|. Hence, for X with any law and Y uniform of weight b independent of
-- X, Pr[|X ⊕ Y| = z | |X| = a] is the hypergeometric transition
-- C(a, j)C(n − a, b − j)/C(n, b) with j = (a + b − z)/2: one operand
-- uniform given its weight suffices. This is the corrected form of
-- ePrint 2026/795 Proposition 5, which applies it to two cyclic products,
-- neither uniform given its weight (`HQC.Eprint795Counterexamples`).
module Probability.XorKernel where

open import Data.Bool.Base using (Bool; true; false; _∧_; _xor_; if_then_else_)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≡ᵇ_; _∸_; _<ᵇ_)
open import Data.Fin.Base using (toℕ)
import Data.Nat.Properties as NP
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Probability.FixedWeight using (Vector; vectors; weight; zeros; common; count; count-cong; choose; upto; overlap-law)
open import Probability.WordMoments using (xor-weight)

private
  true-eq : ∀ a b → (a ≡ᵇ b) ≡ true → a ≡ b
  true-eq zero zero _ = refl
  true-eq (suc a) (suc b) e = cong suc (true-eq a b e)

  cancel : ∀ k x z → (k + x ≡ᵇ k + z) ≡ (x ≡ᵇ z)
  cancel zero x z = refl
  cancel (suc k) x z = cancel k x z

  -- If x + 2c = s then [x = z] = [s = z + 2c].
  shift-test : ∀ x c s z → x + 2 * c ≡ s → (x ≡ᵇ z) ≡ (s ≡ᵇ z + 2 * c)
  shift-test x c s z e = trans (sym (cancel (2 * c) x z))
    (cong₂ _≡ᵇ_ (trans (NP.+-comm (2 * c) x) e) (NP.+-comm (2 * c) z))

  pointwise : ∀ {n} (A : Vector n) b z (v : Vector n) →
    ((weight v ≡ᵇ b) ∧ (weight (λ i → A i xor v i) ≡ᵇ z)) ≡ ((weight v ≡ᵇ b) ∧ (weight A + b ≡ᵇ z + 2 * common A v))
  pointwise A b z v with weight v ≡ᵇ b in e
  ... | false = refl
  ... | true = shift-test (weight (λ i → A i xor v i)) (common A v) (weight A + b) z
                 (trans (xor-weight A v) (cong (weight A +_) (true-eq (weight v) b e)))

xor-kernel : ∀ {n} (A : Vector n) b z →
  count (λ v → (weight v ≡ᵇ b) ∧ (weight (λ i → A i xor v i) ≡ᵇ z)) (vectors n)
    ≡ upto (λ j → if weight A + b ≡ᵇ z + 2 * j then choose (weight A) j * choose (zeros A) (b ∸ j) else 0) b
xor-kernel {n} A b z = trans (count-cong (pointwise A b z) (vectors n)) (overlap-law A b (λ j → weight A + b ≡ᵇ z + 2 * j))

-- n = 5, A = 11000, b = 2: |A ⊕ v| = 0, 2, 4 for 1, 6, 3 of the 10 words.
private
  A : Vector 5
  A i = toℕ i <ᵇ 2

  example : (count (λ v → (weight v ≡ᵇ 2) ∧ (weight (λ i → A i xor v i) ≡ᵇ 2)) (vectors 5)) ≡ 6
  example = refl
