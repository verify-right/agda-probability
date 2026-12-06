{-# OPTIONS --safe --without-K #-}
-- Expected work of repeated independent trials, without series.
--
-- A trial succeeds in s of N equally likely cases and fails in f = N − s.
-- Up to n trials are run, stopping at the first success; each run trial
-- costs c. Over the N^n equally likely outcome sequences, trial t + 1 is
-- run in f^t·N^(n−1−t) of them, so the total cost is c·geo(n) with
--   geo(n) = Σ_{t < n} f^t N^(n−1−t)   (`geo`).
-- Truncated geometric identity (`geometric`):
--   s·geo(n) + f^n = N^n,
-- i.e. θ·Σ_{t<n}(1 − θ)^t = 1 − (1 − θ)^n with θ = s/N. Hence
-- (`work-bound`) s·c·geo(n) ≤ c·N^n: the expected cost of at most n
-- trials is at most c/θ, and all n trials fail in f^n of N^n cases
-- (exhaustion probability (1 − θ)^n). This replaces the infinite sum
-- `expectedWork A S = ∑' t, (1 − S)^t·A` of PQSB `Work.expectedWork_eq`
-- (pqsb-lean/PQSB/Work.lean) by its finite truncations, which are all
-- that a terminating algorithm needs.
module Probability.Work where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _^_; _≤_)
import Data.Nat.Properties as NP
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)

-- Σ_{t < n} f^t N^(n−1−t).
geo : ℕ → ℕ → ℕ → ℕ
geo f N zero = 0
geo f N (suc n) = N ^ n + f * geo f N n

geometric : ∀ s f n → s * geo f (s + f) n + f ^ n ≡ (s + f) ^ n
geometric s f zero = cong (_+ 1) (NP.*-zeroʳ s)
geometric s f (suc n) = trans (re s f (geo f (s + f) n) ((s + f) ^ n) (f ^ n))
  (cong (λ u → s * (s + f) ^ n + f * u) (geometric s f n) |> λ e → trans e (re₂ s f ((s + f) ^ n)))
  where
  _|>_ : ∀ {A B : Set} → A → (A → B) → B
  a |> h = h a
  re : ∀ s f g P F → s * (P + f * g) + f * F ≡ s * P + f * (s * g + F)
  re = solve-∀
  re₂ : ∀ s f P → s * P + f * P ≡ (s + f) * P
  re₂ = solve-∀

work-bound : ∀ s f c n → s * (c * geo f (s + f) n) ≤ c * (s + f) ^ n
work-bound s f c n = NP.≤-trans (NP.≤-reflexive (re s c (geo f (s + f) n)))
  (NP.*-monoʳ-≤ c (NP.≤-trans (NP.m≤m+n (s * geo f (s + f) n) (f ^ n)) (NP.≤-reflexive (geometric s f n))))
  where
  re : ∀ s c g → s * (c * g) ≡ c * (s * g)
  re = solve-∀

-- Two independent stages run in sequence (each up to nᵢ trials, success
-- sᵢ of Nᵢ = sᵢ + fᵢ, cost cᵢ). Over the N₁^n₁·N₂^n₂ joint outcomes the
-- total cost is c₁·geo₁·N₂^n₂ + c₂·geo₂·N₁^n₁, and
--   s₁s₂·total ≤ (s₂c₁ + s₁c₂)·N₁^n₁·N₂^n₂     (`stages`),
-- i.e. expected work ≤ c₁/θ₁ + c₂/θ₂: stage costs add.
stages : ∀ s₁ f₁ c₁ n₁ s₂ f₂ c₂ n₂ →
  s₁ * s₂ * (c₁ * geo f₁ (s₁ + f₁) n₁ * (s₂ + f₂) ^ n₂ + c₂ * geo f₂ (s₂ + f₂) n₂ * (s₁ + f₁) ^ n₁)
    ≤ (s₂ * c₁ + s₁ * c₂) * ((s₁ + f₁) ^ n₁ * (s₂ + f₂) ^ n₂)
stages s₁ f₁ c₁ n₁ s₂ f₂ c₂ n₂ =
  NP.≤-trans (NP.≤-reflexive (re₁ s₁ s₂ c₁ c₂ g₁ g₂ P₁ P₂))
  (NP.≤-trans (NP.+-mono-≤ (NP.*-monoˡ-≤ (s₂ * P₂) (work-bound s₁ f₁ c₁ n₁)) (NP.*-monoˡ-≤ (s₁ * P₁) (work-bound s₂ f₂ c₂ n₂)))
  (NP.≤-reflexive (re₂ s₁ s₂ c₁ c₂ P₁ P₂)))
  where
  g₁ = geo f₁ (s₁ + f₁) n₁
  g₂ = geo f₂ (s₂ + f₂) n₂
  P₁ = (s₁ + f₁) ^ n₁
  P₂ = (s₂ + f₂) ^ n₂
  re₁ : ∀ s₁ s₂ c₁ c₂ g₁ g₂ P₁ P₂ → s₁ * s₂ * (c₁ * g₁ * P₂ + c₂ * g₂ * P₁) ≡ s₁ * (c₁ * g₁) * (s₂ * P₂) + s₂ * (c₂ * g₂) * (s₁ * P₁)
  re₁ = solve-∀
  re₂ : ∀ s₁ s₂ c₁ c₂ P₁ P₂ → c₁ * P₁ * (s₂ * P₂) + c₂ * P₂ * (s₁ * P₁) ≡ (s₂ * c₁ + s₁ * c₂) * (P₁ * P₂)
  re₂ = solve-∀

-- Slot-search loss Γ. A challenge space of size M holds N = k + 1
-- disjoint targets of s challenges each, r = M − N·s challenges miss all,
-- and a = r + k·s miss a fixed target. Over m independent attempts,
--   P_any = 1 − (r/M)^m,  P_one = 1 − (a/M)^m,  Γ = N·P_one / P_any.
-- By `geometric`, M^m − a^m = s·geo a and M^m − r^m = N s·geo r, so
-- 1 ≤ Γ ≤ N reads (`gamma-lower`, `gamma-upper`):
--   N s·geo r ≤ N·(s·geo a)      (union bound: P_any ≤ N·P_one),
--   s·geo a ≤ N s·geo r          (P_one ≤ P_any).
-- PQSB `SimSubset.one_le_gammaLoss`, `gammaLoss_le` state these over ℝ.
geo-mono : ∀ {f f′} N m → f ≤ f′ → geo f N m ≤ geo f′ N m
geo-mono N zero le = NP.≤-refl
geo-mono {f} {f′} N (suc m) le = NP.+-monoʳ-≤ (N ^ m) (NP.*-mono-≤ le (geo-mono N m le))

module _ (s k r m : ℕ) where
  private
    a = r + k * s
    M = s + a
    re : (suc k * s) + r ≡ M
    re = solve-∀′ s k r
      where
      solve-∀′ : ∀ s k r → suc k * s + r ≡ s + (r + k * s)
      solve-∀′ = solve-∀

  gamma-lower : suc k * s * geo r M m ≤ suc k * (s * geo a M m)
  gamma-lower = NP.≤-trans (NP.≤-reflexive (assoc (suc k) s (geo r M m)))
    (NP.*-monoʳ-≤ (suc k) (NP.*-monoʳ-≤ s (geo-mono M m (NP.m≤m+n r (k * s)))))
    where
    assoc : ∀ n s g → n * s * g ≡ n * (s * g)
    assoc = solve-∀

  gamma-upper : s * geo a M m ≤ suc k * s * geo r M m
  gamma-upper = NP.+-cancelʳ-≤ (r ^ m) _ _ (NP.≤-trans (NP.+-monoʳ-≤ (s * geo a M m) (NP.^-monoˡ-≤ m (NP.m≤m+n r (k * s))))
    (NP.≤-trans (NP.≤-reflexive (geometric s a m))
      (NP.≤-reflexive (sym (Relation.Binary.PropositionalEquality.subst
         (λ T → suc k * s * geo r T m + r ^ m ≡ T ^ m) re (geometric (suc k * s) r m))))))
    where import Relation.Binary.PropositionalEquality

-- θ = 1/4 (s = 1, f = 3), n = 3: geo = 16 + 12 + 9 = 37, and
-- 1·37 + 27 = 64 = 4³; the expected number of trials is 37/16 ≤ 4.
private
  example : geo 3 4 3 ≡ 37
  example = refl
