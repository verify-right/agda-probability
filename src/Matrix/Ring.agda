{-# OPTIONS --safe --without-K #-}
-- Sums over a ring commute with negation.
open import Algebra.Bundles using (Ring)
module Matrix.Ring {r ℓ} (R : Ring r ℓ) where

open Ring R
open import Data.Fin.Base using (Fin)
open import Algebra.Properties.Semiring.Sum semiring using (sum; sum-cong-≋; *-distribˡ-sum)
import Algebra.Properties.Ring R as RP

sum-neg : ∀ {m} (f : Fin m → Carrier) → sum (λ i → - f i) ≈ - sum f
sum-neg {m} f = trans (sum-cong-≋ {m} (λ i → sym (RP.-1*x≈-x (f i))))
  (trans (sym (*-distribˡ-sum {m} (- 1#) f)) (RP.-1*x≈-x (sum f)))
