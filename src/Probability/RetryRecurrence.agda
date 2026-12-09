{-# OPTIONS --safe --without-K #-}
-- The recurrence behind a geometric simulation-retry bound.
--
-- Let d_N be the distance between real and simulated runs with at most
-- N attempts. If d_0 ≤ 1 and d_{n+1} ≤ ε + r·d_n with r ≥ 0, then
--   d_N ≤ r^N + ε·(1 + r + … + r^(N−1))       (`retry-bound`).
-- With r = 1 − p (p the success probability of one attempt) this is the
-- bound (1−p)^N + ε·Σ_{i<N}(1−p)^i proposed for MiTH-style signing
-- (Feneuil, Joux, Rivain, ePrint 2021/1149, §4.4, `zk`), replacing the
-- published (1−p)^N + 2N·ε. Only the arithmetic step is checked here; the
-- one-attempt bound d_{n+1} ≤ ε + r·d_n is an assumption.
module Probability.RetryRecurrence where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _+_; _*_; _≤_; NonNegative)
import Data.Rational.Properties as QP
open import Relation.Binary.PropositionalEquality as P using (_≡_)

-- r^n and 1 + r + … + r^(n−1).
power : ℚ → ℕ → ℚ
power r zero = 1ℚ
power r (suc n) = r * power r n

geometric : ℚ → ℕ → ℚ
geometric r zero = 0ℚ
geometric r (suc n) = 1ℚ + r * geometric r n

retry-bound : ∀ (r ε : ℚ) {{_ : NonNegative r}} (d : ℕ → ℚ) →
  d 0 ≤ 1ℚ → (∀ n → d (suc n) ≤ ε + r * d n) → ∀ N → d N ≤ power r N + ε * geometric r N
retry-bound r ε d initial step zero = P.subst (d 0 ≤_) (P.sym (P.trans (P.cong (1ℚ +_) (QP.*-zeroʳ ε)) (QP.+-identityʳ 1ℚ))) initial
retry-bound r ε d initial step (suc n) = begin
  d (suc n)                                    ≤⟨ step n ⟩
  ε + r * d n                                  ≤⟨ QP.+-monoʳ-≤ ε (QP.*-monoˡ-≤-nonNeg r (retry-bound r ε d initial step n)) ⟩
  ε + r * (power r n + ε * geometric r n)      ≡⟨ rearrange ⟩
  r * power r n + ε * (1ℚ + r * geometric r n) ∎
  where
  open QP.≤-Reasoning
  g = geometric r n
  rearrange : ε + r * (power r n + ε * g) ≡ r * power r n + ε * (1ℚ + r * g)
  rearrange = P.trans (P.cong (ε +_) (QP.*-distribˡ-+ r (power r n) (ε * g)))
    (P.trans (P.sym (QP.+-assoc ε (r * power r n) (r * (ε * g))))
    (P.trans (P.cong (_+ r * (ε * g)) (QP.+-comm ε (r * power r n)))
    (P.trans (QP.+-assoc (r * power r n) ε (r * (ε * g)))
    (P.cong (r * power r n +_) (P.sym (P.trans (QP.*-distribˡ-+ ε 1ℚ (r * g))
      (P.cong₂ _+_ (QP.*-identityʳ ε) (P.trans (P.sym (QP.*-assoc ε r g)) (P.trans (P.cong (_* g) (QP.*-comm ε r)) (QP.*-assoc r ε g))))))))))
