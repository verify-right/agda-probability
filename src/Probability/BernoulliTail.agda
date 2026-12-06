{-# OPTIONS --safe --without-K #-}
open import Data.Nat.Base using (ℕ)
-- Monotonicity of the tail of a sum of independent Bernoulli trials in
-- their success probabilities. Trial i succeeds with probability a_i / D
-- (0 ≤ a_i ≤ D). With masses scaled by D^ℓ,
--   tail as k = D^ℓ · Pr[at least k successes]
-- (`tail`). If a_i ≤ b_i for every i then tail as k ≤ tail bs k
-- (`tail-mono`). Conditioning on the block weights t₁, …, t_{n₁}, the
-- failure chain of ePrint 2026/795 (Proposition 6, Theorem 2) is such a
-- sum with a_i = p_{t_i}; averaging over the weights preserves the
-- inequality. So replacing each p_t by an upper bound gives an upper bound
-- on Pr[F_{n₁} ≥ k] within that model.
module Probability.BernoulliTail (D : ℕ) where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _∸_; _≤_; z≤n)
import Data.Nat.Properties as NP
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Binary.Pointwise using (Pointwise; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)

tail : List ℕ → ℕ → ℕ
tail [] zero = 1
tail [] (suc k) = 0
tail (a ∷ as) zero = D * tail as zero
tail (a ∷ as) (suc k) = a * tail as k + (D ∸ a) * tail as (suc k)

-- At least k + 1 successes is rarer than at least k.
tail-anti : ∀ as → All (_≤ D) as → ∀ k → tail as (suc k) ≤ tail as k
tail-anti [] _ k = z≤n
tail-anti (a ∷ as) (a≤D ∷ ok) zero =
  NP.≤-trans (NP.+-monoʳ-≤ (a * tail as zero) (NP.*-monoʳ-≤ (D ∸ a) (tail-anti as ok zero)))
    (NP.≤-reflexive (trans (sym (NP.*-distribʳ-+ (tail as zero) a (D ∸ a))) (cong (_* tail as zero) (NP.m+[n∸m]≡n a≤D))))
tail-anti (a ∷ as) (a≤D ∷ ok) (suc k) =
  NP.+-mono-≤ (NP.*-monoʳ-≤ a (tail-anti as ok k)) (NP.*-monoʳ-≤ (D ∸ a) (tail-anti as ok (suc k)))

private
  split : ∀ {a b} → a ≤ b → b ≤ D → D ∸ a ≡ (D ∸ b) + (b ∸ a)
  split {a} {b} a≤b b≤D = NP.+-cancelʳ-≡ a (D ∸ a) ((D ∸ b) + (b ∸ a))
    (trans (NP.m∸n+n≡m (NP.≤-trans a≤b b≤D))
      (sym (trans (NP.+-assoc (D ∸ b) (b ∸ a) a) (trans (cong ((D ∸ b) +_) (NP.m∸n+n≡m a≤b)) (NP.m∸n+n≡m b≤D)))))

  -- a·X + (D − a)·Y ≤ b·X + (D − b)·Y when Y ≤ X and a ≤ b ≤ D.
  shift : ∀ {a b X Y} → a ≤ b → b ≤ D → Y ≤ X → a * X + (D ∸ a) * Y ≤ b * X + (D ∸ b) * Y
  shift {a} {b} {X} {Y} a≤b b≤D Y≤X =
    NP.≤-trans (NP.≤-reflexive (trans (cong (λ e → a * X + e * Y) (split a≤b b≤D)) (left a (D ∸ b) (b ∸ a) X Y)))
      (NP.≤-trans (NP.+-monoʳ-≤ (a * X + (D ∸ b) * Y) (NP.*-monoʳ-≤ (b ∸ a) Y≤X))
        (NP.≤-reflexive (trans (right a (D ∸ b) (b ∸ a) X Y) (cong (λ e → e * X + (D ∸ b) * Y) (NP.m+[n∸m]≡n a≤b)))))
    where
    open import Data.Nat.Tactic.RingSolver using (solve-∀)
    left : ∀ a u c X Y → a * X + (u + c) * Y ≡ (a * X + u * Y) + c * Y
    left = solve-∀
    right : ∀ a u c X Y → (a * X + u * Y) + c * X ≡ (a + c) * X + u * Y
    right = solve-∀

tail-mono : ∀ {as bs} → Pointwise _≤_ as bs → All (_≤ D) as → All (_≤ D) bs → ∀ k → tail as k ≤ tail bs k
tail-mono [] _ _ zero = NP.≤-refl
tail-mono [] _ _ (suc k) = z≤n
tail-mono (_ ∷ ps) (_ ∷ oa) (_ ∷ ob) zero = NP.*-monoʳ-≤ D (tail-mono ps oa ob zero)
tail-mono {a ∷ as} {b ∷ bs} (a≤b ∷ ps) (_ ∷ oa) (b≤D ∷ ob) (suc k) =
  NP.≤-trans (shift a≤b b≤D (tail-anti as oa k))
    (NP.+-mono-≤ (NP.*-monoʳ-≤ b (tail-mono ps oa ob k)) (NP.*-monoʳ-≤ (D ∸ b) (tail-mono ps oa ob (suc k))))
