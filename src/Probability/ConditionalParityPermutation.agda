{-# OPTIONS --safe --without-K #-}
-- Move the forced-coordinate parity count to any selected position.
module Probability.ConditionalParityPermutation where

open import Data.Nat.Base using (ℕ; suc; _≡ᵇ_)
open import Data.Bool.Base using (true; false; not; _∧_)
open import Data.Fin.Base as F using (Fin; zero; suc)
open import Data.Fin.Permutation using (transpose; _⟨$⟩ʳ_; _⟨$⟩ˡ_)
import Data.Fin.Permutation.Components as PC
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Probability.FixedWeight using (Vector; cons; tail; weight; weight-cong; weight-permute; common; common-permute; odd; vectors; count; count-cong)
open import Probability.WordSums using (count-permute)
open import Probability.ConditionalParity using (forced-present-odd; forced-present-outside; forced-absent-odd; forced-present-total; forced-absent-total; forced-plus-unforced)

swap-mask : ∀ {n} → Vector (suc n) → Fin (suc n) → Vector (suc n)
swap-mask A i j = A ((transpose zero i) ⟨$⟩ˡ j)

-- Relabel the selected coordinate to zero, retaining the mask's value.
forced-any-relabel : ∀ {n} (A : Vector (suc n)) (i : Fin (suc n)) r →
  count (λ v → (weight v ≡ᵇ suc r) ∧ (v i ∧ odd (common A v))) (vectors (suc n)) ≡
  count (λ v → (weight v ≡ᵇ suc r) ∧ (v zero ∧ odd (common (cons (A i) (tail (swap-mask A i))) v))) (vectors (suc n))
forced-any-relabel {n} A i r = trans (sym (count-permute π p ext)) (count-cong point (vectors (suc n)))
  where
  π = transpose zero i
  A′ = swap-mask A i
  p = λ v → (weight v ≡ᵇ suc r) ∧ (v i ∧ odd (common A v))
  ext : ∀ {u v} → (∀ j → u j ≡ v j) → p u ≡ p v
  ext eq = cong₂ _∧_ (cong (_≡ᵇ suc r) (weight-cong eq))
    (cong₂ _∧_ (eq i) (cong odd (weight-cong (λ j → cong (A j ∧_) (eq j)))))
  mask-eq : ∀ j → A′ j ≡ cons (A i) (tail A′) j
  mask-eq zero = cong A (PC.transpose[i,j,j]≡i i zero)
  mask-eq (suc j) = refl
  point : ∀ v → p (λ j → v (π ⟨$⟩ʳ j)) ≡
    ((weight v ≡ᵇ suc r) ∧ (v zero ∧ odd (common (cons (A i) (tail A′)) v)))
  point v = cong₂ _∧_ (cong (_≡ᵇ suc r) (weight-permute π v))
    (cong₂ _∧_ (cong v (PC.transpose[i,j,j]≡i zero i))
      (cong odd (trans (common-permute π A v) (weight-cong (λ j → cong (_∧ v j) (mask-eq j))))))

forced-any : ∀ {n} (A : Vector (suc n)) (i : Fin (suc n)) r → A i ≡ true →
  count (λ v → (weight v ≡ᵇ suc r) ∧ (v i ∧ odd (common A v))) (vectors (suc n)) ≡
  count (λ v → (weight v ≡ᵇ r) ∧ not (odd (common (tail (swap-mask A i)) v))) (vectors n)
forced-any {n} A i r selected = trans (forced-any-relabel A i r)
  (trans (cong (λ b → count (λ v → (weight v ≡ᵇ suc r) ∧ (v zero ∧ odd (common (cons b (tail (swap-mask A i))) v))) (vectors (suc n))) selected)
    (forced-present-odd (tail (swap-mask A i)) r))

-- If the selected position is outside the mask, the tail parity is unchanged.
forced-any-outside : ∀ {n} (A : Vector (suc n)) (i : Fin (suc n)) r → A i ≡ false →
  count (λ v → (weight v ≡ᵇ suc r) ∧ (v i ∧ odd (common A v))) (vectors (suc n)) ≡
  count (λ v → (weight v ≡ᵇ r) ∧ odd (common (tail (swap-mask A i)) v)) (vectors n)
forced-any-outside {n} A i r selected = trans (forced-any-relabel A i r)
  (trans (cong (λ b → count (λ v → (weight v ≡ᵇ suc r) ∧ (v zero ∧ odd (common (cons b (tail (swap-mask A i))) v))) (vectors (suc n))) selected)
    (forced-present-outside (tail (swap-mask A i)) r))

-- When the selected position is absent, any mask reduces to its tail.
absent-any : ∀ {n} (A : Vector (suc n)) (i : Fin (suc n)) r →
  count (λ v → (weight v ≡ᵇ r) ∧ (not (v i) ∧ odd (common A v))) (vectors (suc n)) ≡
  count (λ v → (weight v ≡ᵇ r) ∧ odd (common (tail (swap-mask A i)) v)) (vectors n)
absent-any {n} A i r = trans (sym (count-permute π p ext))
  (trans (count-cong point (vectors (suc n))) (forced-absent-odd (swap-mask A i) r))
  where
  π = transpose zero i
  p = λ v → (weight v ≡ᵇ r) ∧ (not (v i) ∧ odd (common A v))
  ext : ∀ {u v} → (∀ j → u j ≡ v j) → p u ≡ p v
  ext eq = cong₂ _∧_ (cong (_≡ᵇ r) (weight-cong eq))
    (cong₂ _∧_ (cong not (eq i)) (cong odd (weight-cong (λ j → cong (A j ∧_) (eq j)))))
  point : ∀ v → p (λ j → v (π ⟨$⟩ʳ j)) ≡
    ((weight v ≡ᵇ r) ∧ (not (v zero) ∧ odd (common (swap-mask A i) v)))
  point v = cong₂ _∧_ (cong (_≡ᵇ r) (weight-permute π v))
    (cong₂ _∧_ (cong (λ z → not (v z)) (PC.transpose[i,j,j]≡i zero i)) (cong odd (common-permute π A v)))

-- The conditioning event has the same size at every coordinate.
forced-any-total : ∀ {n} (i : Fin (suc n)) r →
  count (λ v → (weight v ≡ᵇ suc r) ∧ v i) (vectors (suc n)) ≡ Probability.FixedWeight.choose n r
forced-any-total {n} i r = trans (sym (count-permute π p ext))
  (trans (count-cong point (vectors (suc n))) (forced-present-total n r))
  where
  π = transpose zero i
  p = λ v → (weight v ≡ᵇ suc r) ∧ v i
  ext : ∀ {u v} → (∀ j → u j ≡ v j) → p u ≡ p v
  ext eq = cong₂ _∧_ (cong (_≡ᵇ suc r) (weight-cong eq)) (eq i)
  point : ∀ v → p (λ j → v (π ⟨$⟩ʳ j)) ≡ ((weight v ≡ᵇ suc r) ∧ v zero)
  point v = cong₂ _∧_ (cong (_≡ᵇ suc r) (weight-permute π v)) (cong v (PC.transpose[i,j,j]≡i zero i))

-- The absent-coordinate conditioning count is invariant under relabelling.
absent-any-total : ∀ {n} (i : Fin (suc n)) r →
  count (λ v → (weight v ≡ᵇ r) ∧ not (v i)) (vectors (suc n)) ≡ Probability.FixedWeight.choose n r
absent-any-total {n} i r = trans (sym (count-permute π p ext))
  (trans (count-cong point (vectors (suc n))) (forced-absent-total n r))
  where
  π = transpose zero i
  p = λ v → (weight v ≡ᵇ r) ∧ not (v i)
  ext : ∀ {u v} → (∀ j → u j ≡ v j) → p u ≡ p v
  ext eq = cong₂ _∧_ (cong (_≡ᵇ r) (weight-cong eq)) (cong not (eq i))
  point : ∀ v → p (λ j → v (π ⟨$⟩ʳ j)) ≡ ((weight v ≡ᵇ r) ∧ not (v zero))
  point v = cong₂ _∧_ (cong (_≡ᵇ r) (weight-permute π v)) (cong (λ z → not (v z)) (PC.transpose[i,j,j]≡i zero i))

open import Data.Nat.Base using (_*_; _∸_)
open import Data.Bool.Base using (if_then_else_)
open import Probability.FixedWeight using (choose; zeros; upto)
open import Probability.ConditionalParity using (tail-even-histogram)

-- The arbitrary-coordinate numerator is an explicit odd-overlap histogram.
forced-any-histogram : ∀ {n} (A : Vector (suc n)) (i : Fin (suc n)) r → A i ≡ true →
  count (λ v → (weight v ≡ᵇ suc r) ∧ (v i ∧ odd (common A v))) (vectors (suc n)) ≡
  choose n r ∸ upto (λ j → if odd j then choose (weight (tail (swap-mask A i))) j *
    choose (zeros (tail (swap-mask A i))) (r ∸ j) else 0) r
forced-any-histogram A i r selected = trans (forced-any A i r selected) (tail-even-histogram (tail (swap-mask A i)) r)

-- The numerator and complementary odd-tail count partition the
-- conditioning event, without division or positivity assumptions.
forced-any-partition : ∀ {n} (A : Vector (suc n)) (i : Fin (suc n)) r → A i ≡ true →
  count (λ v → (weight v ≡ᵇ suc r) ∧ (v i ∧ odd (common A v))) (vectors (suc n)) Data.Nat.Base.+
  count (λ v → (weight v ≡ᵇ r) ∧ odd (common (tail (swap-mask A i)) v)) (vectors n) ≡ choose n r
forced-any-partition {n} A i r selected =
  trans (cong (Data.Nat.Base._+ odd-count)
    (trans (forced-any A i r selected) (sym (forced-present-odd A′ r))))
    (forced-plus-unforced A′ r)
  where
  A′ = tail (swap-mask A i)
  odd-count = count (λ v → (weight v ≡ᵇ r) ∧ odd (common A′ v)) (vectors n)

module Example where
  open import Data.Bool.Base using (false)
  A : Vector 4
  A = cons true (cons true (cons false (cons false (λ ()))))
  second-coordinate : count (λ v → (weight v ≡ᵇ 2) ∧ (v (suc zero) ∧ odd (common A v))) (vectors 4) ≡ 2
  second-coordinate = trans (forced-any A (suc zero) 1 refl) refl
  conditioning-count : count (λ v → (weight v ≡ᵇ 2) ∧ v (suc zero)) (vectors 4) ≡ 3
  conditioning-count = forced-any-total {n = 3} (suc zero) 1
  outside-coordinate : count (λ v → (weight v ≡ᵇ 2) ∧ (v (suc (suc zero)) ∧ odd (common A v))) (vectors 4) ≡ 2
  outside-coordinate = trans (forced-any-outside A (suc (suc zero)) 1 refl) refl
  absent-coordinate : count (λ v → (weight v ≡ᵇ 1) ∧ (not (v (suc zero)) ∧ odd (common A v))) (vectors 4) ≡ 1
  absent-coordinate = trans (absent-any A (suc zero) 1) refl
  absent-conditioning-count : count (λ v → (weight v ≡ᵇ 1) ∧ not (v (suc zero))) (vectors 4) ≡ 3
  absent-conditioning-count = absent-any-total {n = 3} (suc zero) 1
