{-# OPTIONS --safe --without-K #-}
-- Parities of independent bits (the piling-up lemma). With the sign
-- character s(b) = (−1)^b, s(a ⊕ b) = s(a)·s(b), so under a product of
-- weights the bias of an XOR is the product of the biases:
--
--   E_{w⊗v}[s(X(i) ⊕ Y(j))] = E_w[s ∘ X]·E_v[s ∘ Y].
--
-- For a distribution, E[s ∘ X] = 1 − 2·Pr[X] (`bias`).
open import Algebra.Bundles using (CommutativeRing)
module Probability.Parity {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Fin.Base using (Fin)
open import Data.Bool.Base using (Bool; true; false; _xor_)
open import Probability.Weights commutativeSemiring
open import Probability.Joint commutativeSemiring using (E₂-⊗-product)
import Algebra.Properties.Ring ring as RP
import Algebra.Properties.AbelianGroup +-abelianGroup as AG

-- The sign character (−1)^b.
sign : Bool → Carrier
sign false = 1#
sign true = - 1#

sign-xor : ∀ a b → sign (a xor b) ≈ sign a * sign b
sign-xor false b = sym (*-identityˡ _)
sign-xor true false = sym (*-identityʳ _)
sign-xor true true = sym (trans (sym (RP.-‿distribˡ-* 1# (- 1#))) (trans (-‿cong (*-identityˡ (- 1#))) (RP.-‿involutive 1#)))

-- Piling-up: under a product, the bias of X ⊕ Y is the product of biases.
piling-up : ∀ {n m} (w : Weights n) (v : Weights m) (X : Fin n → Bool) (Y : Fin m → Bool) →
  E₂ (w ⊗ v) (λ i j → sign (X i xor Y j)) ≈ E w (λ i → sign (X i)) * E v (λ j → sign (Y j))
piling-up {n} {m} w v X Y = trans (sum-cong-≋ {n} (λ i → sum-cong-≋ {m} (λ j → *-cong refl (sign-xor (X i) (Y j)))))
  (E₂-⊗-product w v (λ i → sign (X i)) (λ j → sign (Y j)))

-- sign b = 1 − 2·[b], so E[s ∘ X] = total − 2·Pr[X].
sign-indicator : ∀ b → sign b ≈ 1# - (indicator b + indicator b)
sign-indicator false = sym (trans (+-congˡ (-‿cong (+-identityʳ 0#))) (trans (+-congˡ RP.-0#≈0#) (+-identityʳ 1#)))
sign-indicator true = sym (trans (+-congˡ (sym (AG.⁻¹-∙-comm 1# 1#))) (trans (sym (+-assoc _ _ _)) (trans (+-congʳ (-‿inverseʳ 1#)) (+-identityˡ _))))

-- The bias and twice the event mass partition the total weight.
-- For total weight one this is the usual bias = 1 - 2 Pr[X] identity.
bias : ∀ {n} (w : Weights n) (X : Fin n → Bool) →
  E w (λ i → sign (X i)) + (Pr w X + Pr w X) ≈ total w
bias {n} w X = trans
  (+-cong refl (sym (E-+ w (λ i → indicator (X i)) (λ i → indicator (X i)))))
  (trans (sym (E-+ w (λ i → sign (X i)) (λ i → indicator (X i) + indicator (X i)) ))
    (E-cong {n} (λ i → refl) (λ i → local (X i))))
  where
  local : ∀ b → sign b + (indicator b + indicator b) ≈ 1#
  local false = trans (+-cong refl (+-identityˡ 0#)) (+-identityʳ 1#)
  local true = trans (sym (+-assoc (- 1#) 1# 1#))
    (trans (+-cong (-‿inverseˡ 1#) refl) (+-identityˡ 1#))
