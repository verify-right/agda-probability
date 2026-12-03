{-# OPTIONS --safe --without-K #-}
-- Floyd's algorithm with choices from Lemire's reduction of N-valued
-- random words, the sampler of HQC's SampleFixedWeightVect (N = 2³²).
--
-- `lemire N M c` is the number of words r < N with ⌊r·M/N⌋ = c. For a
-- subset S of weight k among k + r positions, the number of word sequences
-- producing S, `Σ⟨ lemire N ⟩ k r [floyd = S]`, satisfies
--
--   Π_M ⌊N/M⌋ · k!  ≤  #{words ↦ S}  ≤  Π_M (⌊N/M⌋ + 1) · k!
--
-- over M = k + r, …, r + 1 (`count-lower`, `count-upper`). Uniform choices
-- give exactly k! (`floyd-count`). Dividing by N^k and k!/Π M, the
-- probability of S is within the factors Π (⌊N/M⌋+1)·M/N and Π ⌊N/M⌋·M/N
-- of the uniform probability 1/C(k + r, k); these are τ_max and τ_min of
-- the HQC v5.1 specification, Proposition 6.2.1.
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _/_; _≤_; _≡ᵇ_; _!; NonZero)
module Probability.FloydLemire (N : ℕ) .{{_ : NonZero N}} where

import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin; toℕ)
import Data.Fin.Properties as FP
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Probability.FixedWeight using (Vector; weight)
open import Probability.Counting using (indicator)
open import Probability.Floyd
import Probability.Lemire as Lemire

lemire : Family
lemire zero ()
lemire (suc m) c = Lemire.preimages N (suc m) (toℕ c)

-- Per-step factors ⌊N/M⌋ + 1 and ⌊N/M⌋.
τ σ : ℕ → ℕ
τ zero = 0
τ (suc m) = suc (N / suc m)
σ zero = 0
σ (suc m) = N / suc m

private
  step-upper : ∀ M (c : Fin M) → lemire M c ≤ τ M * uniform M c
  step-upper (suc m) c = subst (lemire (suc m) c ≤_) (sym (NP.*-identityʳ (τ (suc m))))
    (Lemire.upper N (suc m) (toℕ c) (FP.toℕ<n c))

  step-lower : ∀ M (c : Fin M) → σ M * uniform M c ≤ lemire M c
  step-lower (suc m) c = subst (_≤ lemire (suc m) c) (sym (NP.*-identityʳ (σ (suc m))))
    (Lemire.lower N (suc m) (toℕ c) (FP.toℕ<n c))

count-upper : ∀ k r (S : Vector (k + r)) →
  Σ⟨ lemire ⟩ k r (λ cs → indicator (agree (floyd k r cs) S)) ≤ product τ k r * (indicator (weight S ≡ᵇ k) * k !)
count-upper k r S = subst (Σ⟨ lemire ⟩ k r (λ cs → indicator (agree (floyd k r cs) S)) ≤_)
  (cong (product τ k r *_) (floyd-count k r S))
  (Σ-dominated lemire uniform τ step-upper k r _)

count-lower : ∀ k r (S : Vector (k + r)) →
  product σ k r * (indicator (weight S ≡ᵇ k) * k !) ≤ Σ⟨ lemire ⟩ k r (λ cs → indicator (agree (floyd k r cs) S))
count-lower k r S = subst (_≤ Σ⟨ lemire ⟩ k r (λ cs → indicator (agree (floyd k r cs) S)))
  (cong (product σ k r *_) (floyd-count k r S))
  (Σ-dominating lemire uniform σ step-lower k r _)

------------------------------------------------------------------------
-- The sampler on random words.

open import Data.Fin.Base using (fromℕ<)
open import Data.Nat.Base using (_^_; _<_)
open import Data.Nat.DivMod using (m<n*o⇒m/o<n)
open import Data.Unit.Base using (⊤; tt)
open import Data.Product.Base using (_×_; _,_)
open import Probability.Counting using (sum; E; I; delta-left; ∑-comm; *-distribʳ-sum; sum-cong-≋)

-- ⌊r·(m+1)/N⌋ as an element of Fin (m + 1).
reduce : ∀ m → Fin N → Fin (suc m)
reduce m r = fromℕ< (m<n*o⇒m/o<n {n = suc m} {o = N}
  (subst (toℕ r * suc m <_) (NP.*-comm N (suc m)) (NP.*-monoˡ-< (suc m) (FP.toℕ<n r))))

Words : ℕ → Set
Words zero = ⊤
Words (suc k) = Fin N × Words k

-- Choices from words, in the order HQC reads them.
choices : ∀ k r → Words k → Choices k r
choices zero r _ = tt
choices (suc k) r (w , ws) = reduce (k + r) w , choices k r ws

sample : ∀ k r → Words k → Vector (k + r)
sample k r ws = floyd k r (choices k r ws)

ΣW : ∀ k → (Words k → ℕ) → ℕ
ΣW zero g = g tt
ΣW (suc k) g = sum {N} (λ w → ΣW k (λ ws → g (w , ws)))

private
  I-toℕ : ∀ {M} (x c : Fin M) → I x c ≡ indicator (toℕ x ≡ᵇ toℕ c)
  I-toℕ Fin.zero Fin.zero = refl
  I-toℕ Fin.zero (Fin.suc c) = refl
  I-toℕ (Fin.suc x) Fin.zero = refl
  I-toℕ (Fin.suc x) (Fin.suc c) = I-toℕ x c
  import Data.Fin.Base as Fin

  sum-cong : ∀ {n} {f g : Fin n → ℕ} → (∀ i → f i ≡ g i) → sum f ≡ sum g
  sum-cong {n} = sum-cong-≋ {n}

  -- One layer: Σ_{r<N} h(⌊r(m+1)/N⌋) = Σ_c lemire (m+1) c · h c.
  layer : ∀ m (h : Fin (suc m) → ℕ) → sum {N} (λ w → h (reduce m w)) ≡ E (lemire (suc m)) h
  layer m h =
    trans (sum-cong {N} (λ w → sym (delta-left (reduce m w) h)))
      (trans (∑-comm {N} {suc m} (λ w c → I (reduce m w) c * h c))
        (sum-cong {suc m} (λ c → trans (sym (*-distribʳ-sum {N} (h c) (λ w → I (reduce m w) c)))
          (cong (_* h c) (sum-cong {N} (λ w → trans (I-toℕ (reduce m w) c)
            (cong (λ x → indicator (x ≡ᵇ toℕ c)) (FP.toℕ-fromℕ< {m = (toℕ w * suc m) / N} _))))))))

-- Summing over random words is summing over choices weighted by `lemire`.
words-choices : ∀ k r (g : Choices k r → ℕ) → ΣW k (λ ws → g (choices k r ws)) ≡ Σ⟨ lemire ⟩ k r g
words-choices zero r g = refl
words-choices (suc k) r g =
  trans (sum-cong {N} (λ w → words-choices k r (λ cs → g (reduce (k + r) w , cs))))
    (layer (k + r) (λ c → Σ⟨ lemire ⟩ k r (λ cs → g (c , cs))))

words-total : ∀ k → ΣW k (λ _ → 1) ≡ N ^ k
words-total zero = refl
words-total (suc k) = trans (sum-cong {N} (λ _ → words-total k)) (constant N (N ^ k))
  where
  constant : ∀ n a → sum {n} (λ _ → a) ≡ n * a
  constant zero a = refl
  constant (suc n) a = cong (a +_) (constant n a)

-- The certified bounds for the sampler on N-valued random words: the
-- number of word sequences producing S, out of N^k.
sample-upper : ∀ k r (S : Vector (k + r)) →
  ΣW k (λ ws → indicator (agree (sample k r ws) S)) ≤ product τ k r * (indicator (weight S ≡ᵇ k) * k !)
sample-upper k r S = subst (_≤ product τ k r * (indicator (weight S ≡ᵇ k) * k !)) (sym (words-choices k r (λ cs → indicator (agree (floyd k r cs) S)))) (count-upper k r S)

sample-lower : ∀ k r (S : Vector (k + r)) →
  product σ k r * (indicator (weight S ≡ᵇ k) * k !) ≤ ΣW k (λ ws → indicator (agree (sample k r ws) S))
sample-lower k r S = subst (product σ k r * (indicator (weight S ≡ᵇ k) * k !) ≤_) (sym (words-choices k r (λ cs → indicator (agree (floyd k r cs) S)))) (count-lower k r S)
