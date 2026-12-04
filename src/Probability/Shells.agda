{-# OPTIONS --safe --without-K #-}
-- Counting identities for sums and truncations of fixed-weight vectors.
--
-- `weight-xor`: |u + v| + 2|u ∧ v| = |u| + |v| over F₂.
--
-- `sum-law` (radial convolution): for fixed u with |u| = s, the number of v
-- with |v| = b and |u + v| = w is
--   Σ_{j ≤ b, s + b = w + 2j} C(s, j)·C(n − s, b − j).
-- It depends on u only through s. So if u is radial (uniform given its
-- weight) and v is uniform of weight b and independent, u + v is radial,
-- and Pr[|u + v| = w] = Σ_s Pr[|u| = s]·sum-law/C(n, b).
--
-- `truncation-law`: for vectors of length c + m, the number of e with
-- |e| = j + k whose first c coordinates have weight j is C(c, j)·C(m, k).
-- So truncating a radial vector to its first c coordinates gives a radial
-- vector with Pr[|e′| = j] = Σ_ℓ C(c, j)·C(m, ℓ − j)/C(c + m, ℓ)·Pr[|e| = ℓ].
--
-- Both are instances of the hypergeometric count (`FixedWeight.overlap-law`,
-- `FixedWeight.hypergeometric`). They are the weight identities of
-- Proposition 1 and Lemma 3 of Bitzer et al., ePrint 2025/2259,
-- https://eprint.iacr.org/2025/2259, stated without any noise model.
module Probability.Shells where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _∸_; _≡ᵇ_)
import Data.Nat.Properties as NP
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Fin.Base using (Fin; zero; suc; _↑ˡ_)
open import Data.Bool.Base using (Bool; true; false; _∧_; _xor_; if_then_else_; T)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Probability.FixedWeight

-- Coordinatewise sum over F₂.
_⊕_ : ∀ {n} → Vector n → Vector n → Vector n
(u ⊕ v) i = u i xor v i

-- |u + v| + 2|u ∧ v| = |u| + |v|.
weight-xor : ∀ {n} (u v : Vector n) → weight (u ⊕ v) + 2 * common u v ≡ weight u + weight v
weight-xor {zero} u v = refl
weight-xor {suc n} u v with u zero | v zero | weight-xor (tail u) (tail v)
... | false | false | ih = ih
... | true | false | ih = cong suc ih
... | false | true | ih = trans (cong suc ih) (sym (NP.+-suc _ _))
... | true | true | ih = trans (step _ _) (trans (cong (λ x → suc (suc x)) ih) (sym (NP.+-suc (suc _) _)))
  where
  step : ∀ a c → a + 2 * suc c ≡ suc (suc (a + 2 * c))
  step = solve-∀

private
  ≡ᵇ-cancel : ∀ k a b → (k + a ≡ᵇ k + b) ≡ (a ≡ᵇ b)
  ≡ᵇ-cancel zero a b = refl
  ≡ᵇ-cancel (suc k) a b = ≡ᵇ-cancel k a b

  true⇒T : ∀ {x} → x ≡ true → T x
  true⇒T refl = _

  -- For |v| = b: |u + v| = w ⇔ |u| + b = w + 2|u ∧ v|.
  condition : ∀ {n} (u v : Vector n) b w →
    ((weight v ≡ᵇ b) ∧ (weight (u ⊕ v) ≡ᵇ w)) ≡ ((weight v ≡ᵇ b) ∧ (weight u + b ≡ᵇ w + 2 * common u v))
  condition u v b w with weight v ≡ᵇ b in e
  ... | false = refl
  ... | true = trans (sym (trans (cong (_≡ᵇ (w + 2 * common u v)) (trans (cong (weight u +_) (sym |v|≡b)) (sym (weight-xor u v))))
                                 (trans (cong (λ x → x ≡ᵇ (w + 2 * common u v)) (NP.+-comm _ (2 * common u v)))
                                 (trans (cong ((2 * common u v + weight (u ⊕ v)) ≡ᵇ_) (NP.+-comm w _))
                                        (≡ᵇ-cancel (2 * common u v) (weight (u ⊕ v)) w)))))
                     refl
    where
    |v|≡b = NP.≡ᵇ⇒≡ (weight v) b (true⇒T e)

-- Radial convolution: |{v : |v| = b, |u + v| = w}| = Σ_{j ≤ b} [|u| + b = w + 2j]·C(|u|, j)·C(zeros u, b − j).
sum-law : ∀ {n} (u : Vector n) b w →
  count (λ v → (weight v ≡ᵇ b) ∧ (weight (u ⊕ v) ≡ᵇ w)) (vectors n)
    ≡ upto (λ j → if weight u + b ≡ᵇ w + 2 * j then choose (weight u) j * choose (zeros u) (b ∸ j) else 0) b
sum-law {n} u b w = trans (count-cong (λ v → condition u v b w) (vectors n))
  (overlap-law u b (λ j → weight u + b ≡ᵇ w + 2 * j))

-- The first c of c + m coordinates.
prefix : ∀ c m → Vector (c + m)
prefix zero m _ = false
prefix (suc c) m = cons true (prefix c m)

-- Truncation to the first c coordinates.
truncate : ∀ {c m} → Vector (c + m) → Vector c
truncate {c} {m} e i = e (i ↑ˡ m)

private
  prefix-weight : ∀ c m → weight (prefix c m) ≡ c
  prefix-weight zero m = zero-weight m
    where
    zero-weight : ∀ m → weight {m} (λ _ → false) ≡ 0
    zero-weight zero = refl
    zero-weight (suc m) = zero-weight m
  prefix-weight (suc c) m = cong suc (prefix-weight c m)

  prefix-zeros : ∀ c m → zeros (prefix c m) ≡ m
  prefix-zeros zero m = all-zeros m
    where
    all-zeros : ∀ m → zeros {m} (λ _ → false) ≡ m
    all-zeros zero = refl
    all-zeros (suc m) = cong suc (all-zeros m)
  prefix-zeros (suc c) m = prefix-zeros c m

-- |prefix ∧ e| is the weight of the truncation.
prefix-common : ∀ c m (e : Vector (c + m)) → common (prefix c m) e ≡ weight (truncate {c} {m} e)
prefix-common zero m e = none m e
  where
  none : ∀ m (e : Vector m) → weight {m} (λ i → false ∧ e i) ≡ 0
  none zero e = refl
  none (suc m) e = none m (tail e)
prefix-common (suc c) m e with e zero
... | false = prefix-common c m (tail e)
... | true = cong suc (prefix-common c m (tail e))

-- |{e : |e| = j + k, |truncate e| = j}| = C(c, j)·C(m, k).
truncation-law : ∀ c m j k →
  count (λ e → (weight e ≡ᵇ j + k) ∧ (weight (truncate {c} {m} e) ≡ᵇ j)) (vectors (c + m)) ≡ choose c j * choose m k
truncation-law c m j k = trans (count-cong (λ e → cong (λ x → (weight e ≡ᵇ j + k) ∧ (x ≡ᵇ j)) (sym (prefix-common c m e))) (vectors (c + m)))
  (trans (hypergeometric (prefix c m) j k) (cong₂ (λ a z → choose a j * choose z k) (prefix-weight c m) (prefix-zeros c m)))
