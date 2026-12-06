{-# OPTIONS --safe --without-K #-}
-- Ordered pairs of weight-w binary words with prescribed difference u.
-- The first word a determines the second uniquely as u xor a.
-- Specialization of the fixed-weight XOR kernel to equal input weights.
-- Related to Lemma 3 of https://eprint.iacr.org/2025/648.
module Probability.DifferenceShell where

open import Data.Bool.Base using (_xor_; _∧_; if_then_else_)
open import Data.Nat.Base using (ℕ; _+_; _*_; _∸_; _≡ᵇ_)
open import Data.Fin.Base using (toℕ)
open import Data.Nat.Base using (_<ᵇ_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Probability.FixedWeight using (Vector; weight; zeros; vectors; count; choose; upto)
open import Probability.XorKernel using (xor-kernel)

pairs : ∀ {n} → Vector n → ℕ → ℕ
pairs u w = count (λ a → (weight a ≡ᵇ w) ∧ (weight (λ i → u i xor a i) ≡ᵇ w)) (vectors _)

exact-count : ∀ {n} (u : Vector n) w → pairs u w ≡
  upto (λ j → if weight u + w ≡ᵇ w + 2 * j then choose (weight u) j * choose (zeros u) (w ∸ j) else 0) w
exact-count u w = xor-kernel u w w

module Example where
  two : Vector 5
  two i = toℕ i <ᵇ 2

  six-pairs : pairs two 2 ≡ 6
  six-pairs = refl

-- A positive count carries a computable witness. This theorem uses the
-- finite-count elimination already used by the finite-set interface.
open import Probability.Finite using (count-present)
open import Data.Bool.Base using (T; true; false)
open import Relation.Nullary.Decidable using (yes; no; does)
open import Relation.Binary.PropositionalEquality using (trans; sym)
open import Data.List.Relation.Unary.Any using (Any)
open import Data.Nat.Base using (suc)

private
  predicate : ∀ {n} → Vector n → ℕ → Vector n → _
  predicate u w a = (weight a ≡ᵇ w) ∧ (weight (λ i → u i xor a i) ≡ᵇ w)

  decide : ∀ b → Relation.Nullary.Decidable.Dec (T b)
  decide true = yes _
  decide false = no (λ ())

  decided : ∀ b → does (decide b) ≡ b
  decided true = refl
  decided false = refl

open import Probability.FixedWeight using (count-cong)

witness : ∀ {n} (u : Vector n) w k → pairs u w ≡ suc k →
  Any (λ a → T (predicate u w a)) (vectors n)
witness u w k positive = count-present (λ a → decide (predicate u w a)) (vectors _)
  (trans (count-cong (λ a → decided (predicate u w a)) (vectors _)) positive)

open import Probability.FixedWeight using (common)
open import Probability.WordMoments using (xor-weight)
import Data.Nat.Properties as N
open import Relation.Binary.PropositionalEquality using (cong; cong₂)

-- Equal weights split the difference support evenly between the words.
balanced : ∀ {n} (u a : Vector n) w → weight a ≡ w →
  weight (λ i → u i xor a i) ≡ w → weight u ≡ 2 * common u a
balanced u a w aw bw = N.+-cancelʳ-≡ w (weight u) (2 * common u a)
  (trans (sym (trans (xor-weight u a) (cong (weight u +_) aw)))
    (trans (cong (_+ 2 * common u a) bw) (N.+-comm w (2 * common u a))))

open import Probability.OverlapWitness using (select)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Nat.Base using (_≤_)
open import Relation.Binary.PropositionalEquality using (subst)

-- A difference of weight 2j is attainable by two weight-(j+k) words
-- precisely when k common positions fit outside the difference support.
realize : ∀ {n} (u : Vector n) j k → weight u ≡ 2 * j → k ≤ zeros u →
  Σ (Vector n) (λ a → weight a ≡ j + k × weight (λ i → u i xor a i) ≡ j + k)
realize u j k even room with select u j k inside room
  where
  twice : ∀ j → 2 * j ≡ j + j
  twice j = cong (j +_) (N.*-identityˡ j)
  inside : j ≤ weight u
  inside = subst (j ≤_) (sym even) (subst (j ≤_) (sym (twice j)) (N.m≤m+n j j))
... | a , aw , ac = a , aw , N.+-cancelʳ-≡ (2 * j) _ _ result
  where
  result : weight (λ i → u i xor a i) + 2 * j ≡ (j + k) + 2 * j
  result = trans (cong (weight (λ i → u i xor a i) +_) (sym (cong (2 *_) ac)))
    (trans (xor-weight u a) (trans (cong₂ _+_ even aw) (N.+-comm (2 * j) (j + k))))

open import Probability.FixedWeight using (tail)
open import Data.Bool.Base using (not)
import Data.Fin.Base as F
open import Data.Nat.Base using (zero; z≤n; s≤s)

private
  split-weight : ∀ {n} (u a : Vector n) → common u a + common (λ i → not (u i)) a ≡ weight a
  split-weight {zero} u a = refl
  split-weight {suc n} u a with u F.zero | a F.zero
  ... | true | true = cong suc (split-weight (tail u) (tail a))
  ... | true | false = split-weight (tail u) (tail a)
  ... | false | true = trans (N.+-suc _ _) (cong suc (split-weight (tail u) (tail a)))
  ... | false | false = split-weight (tail u) (tail a)

  outside-bound : ∀ {n} (u a : Vector n) → common (λ i → not (u i)) a ≤ zeros u
  outside-bound {zero} u a = z≤n
  outside-bound {suc n} u a with u F.zero | a F.zero
  ... | true | true = outside-bound (tail u) (tail a)
  ... | true | false = outside-bound (tail u) (tail a)
  ... | false | true = s≤s (outside-bound (tail u) (tail a))
  ... | false | false = N.m≤n⇒m≤1+n (outside-bound (tail u) (tail a))

Realizable : ∀ {n} → Vector n → ℕ → Set
Realizable {n} u w = Σ (Vector n) (λ a → weight a ≡ w × weight (λ i → u i xor a i) ≡ w)

Admissible : ∀ {n} → Vector n → ℕ → Set
Admissible u w = Σ ℕ (λ j → Σ ℕ (λ k → weight u ≡ 2 * j × w ≡ j + k × k ≤ zeros u))

necessary : ∀ {n} (u : Vector n) w → Realizable u w → Admissible u w
necessary u w (a , aw , bw) = common u a , common (λ i → not (u i)) a ,
  balanced u a w aw bw , trans (sym aw) (sym (split-weight u a)) , outside-bound u a

sufficient : ∀ {n} (u : Vector n) w → Admissible u w → Realizable u w
sufficient u w (j , k , even , total , room) with realize u j k even room
... | a , aw , bw = a , trans aw (sym total) , trans bw (sym total)
