{-# OPTIONS --safe --without-K #-}
-- Parity of a fixed-weight sample conditioned on a selected coordinate.
-- Related: Appendix A.1 of https://eprint.iacr.org/2025/648.
module Probability.ConditionalParity where

open import Data.Nat.Base using (ℕ; suc; _+_; _*_; _∸_; _≡ᵇ_)
import Data.Nat.Properties as N
open import Data.Bool.Base using (true; false; not; _∧_; if_then_else_)
import Data.Bool.Properties as B
open import Data.Fin.Base as F using (zero)
open import Data.List.Base using (map; _++_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Probability.FixedWeight using (Vector; cons; weight; common; odd; vectors; count; count-++; count-map; count-cong; count-none; count-split; fixed-weight-count; choose; zeros; upto; odd-overlap)

-- If the selected position belongs to the mask and is forced present,
-- it flips the parity of the overlap on the remaining coordinates.
forced-present-odd : ∀ {n} (A : Vector n) r →
  count (λ v → (weight v ≡ᵇ suc r) ∧ (v zero ∧ odd (common (cons true A) v))) (vectors (suc n)) ≡
  count (λ v → (weight v ≡ᵇ r) ∧ not (odd (common A v))) (vectors n)
forced-present-odd {n} A r = trans (count-++ p (map (cons false) vs) (map (cons true) vs))
  (trans (cong₂ _+_ (count-map p (cons false) vs) (count-map p (cons true) vs))
    (trans (cong₂ _+_ false-term true-term) refl))
  where
  vs = vectors n
  p = λ v → (weight v ≡ᵇ suc r) ∧ (v zero ∧ odd (common (cons true A) v))
  false-term : count (λ v → p (cons false v)) vs ≡ 0
  false-term = trans (count-cong (λ v → B.∧-zeroʳ (weight v ≡ᵇ suc r)) vs) (count-none (λ _ → false) (λ _ → refl) vs)
  true-term : count (λ v → p (cons true v)) vs ≡ count (λ v → (weight v ≡ᵇ r) ∧ not (odd (common A v))) vs
  true-term = refl

-- The conditioning event has exactly C(n,r) outcomes.
forced-present-total : ∀ n r →
  count (λ v → (weight v ≡ᵇ suc r) ∧ v zero) (vectors (suc n)) ≡ choose n r
forced-present-total n r = trans (count-++ p (map (cons false) vs) (map (cons true) vs))
  (trans (cong₂ _+_ (count-map p (cons false) vs) (count-map p (cons true) vs))
    (trans (cong₂ _+_ false-term true-term) (fixed-weight-count n r)))
  where
  vs = vectors n
  p = λ v → (weight v ≡ᵇ suc r) ∧ v zero
  false-term : count (λ v → p (cons false v)) vs ≡ 0
  false-term = trans (count-cong (λ v → B.∧-zeroʳ (weight v ≡ᵇ suc r)) vs) (count-none (λ _ → false) (λ _ → refl) vs)
  true-term : count (λ v → p (cons true v)) vs ≡ count (λ v → weight v ≡ᵇ r) vs
  true-term = count-cong (λ v → B.∧-identityʳ (weight v ≡ᵇ r)) vs

-- The two parity classes on the remaining weight-r shell add to its size.
forced-plus-unforced : ∀ {n} (A : Vector n) r →
  count (λ v → (weight v ≡ᵇ suc r) ∧ (v zero ∧ odd (common (cons true A) v))) (vectors (suc n)) +
  count (λ v → (weight v ≡ᵇ r) ∧ odd (common A v)) (vectors n) ≡ choose n r
forced-plus-unforced {n} A r = trans (cong (λ z → z + oddN) (forced-present-odd A r))
  (trans (cong₂ _+_ (sym even-comm) (sym odd-comm))
    (trans (N.+-comm evenR oddR) (trans (sym (count-split (λ v → odd (common A v)) (λ v → weight v ≡ᵇ r) (vectors n))) (fixed-weight-count n r))))
  where
  vs = vectors n
  oddN = count (λ v → (weight v ≡ᵇ r) ∧ odd (common A v)) vs
  evenR = count (λ v → not (odd (common A v)) ∧ (weight v ≡ᵇ r)) vs
  oddR = count (λ v → odd (common A v) ∧ (weight v ≡ᵇ r)) vs
  odd-comm : oddR ≡ oddN
  odd-comm = count-cong (λ v → B.∧-comm (odd (common A v)) (weight v ≡ᵇ r)) vs
  even-comm : evenR ≡ count (λ v → (weight v ≡ᵇ r) ∧ not (odd (common A v))) vs
  even-comm = count-cong (λ v → B.∧-comm (not (odd (common A v))) (weight v ≡ᵇ r)) vs

-- The conditional numerator is the shell size minus its odd-overlap count.
forced-histogram : ∀ {n} (A : Vector n) r →
  count (λ v → (weight v ≡ᵇ suc r) ∧ (v zero ∧ odd (common (cons true A) v))) (vectors (suc n)) ≡
  choose n r ∸ upto (λ j → if odd j then choose (weight A) j * choose (zeros A) (r ∸ j) else 0) r
forced-histogram {n} A r = trans (sym (N.m+n∸n≡m forced odd-count))
  (trans (cong (_∸ odd-count) (forced-plus-unforced A r)) (cong (choose n r ∸_) (odd-overlap A r)))
  where
  forced = count (λ v → (weight v ≡ᵇ suc r) ∧ (v zero ∧ odd (common (cons true A) v))) (vectors (suc n))
  odd-count = count (λ v → (weight v ≡ᵇ r) ∧ odd (common A v)) (vectors n)

module Example where
  A : Vector 3
  A = cons true (cons true (cons false (λ ())))

  -- Conditioned on the first position being selected, the remaining
  -- weight-one word has odd tail overlap in two cases and even in one.
  forced-odd-count : count (λ v → (weight v ≡ᵇ 2) ∧ (v zero ∧ odd (common (cons true A) v))) (vectors 4) ≡ 1
  forced-odd-count = refl
  tail-odd-count : count (λ v → (weight v ≡ᵇ 1) ∧ odd (common A v)) (vectors 3) ≡ 2
  tail-odd-count = refl
  checked-sum : count (λ v → (weight v ≡ᵇ 2) ∧ (v zero ∧ odd (common (cons true A) v))) (vectors 4) +
    count (λ v → (weight v ≡ᵇ 1) ∧ odd (common A v)) (vectors 3) ≡ choose 3 1
  checked-sum = forced-plus-unforced A 1
