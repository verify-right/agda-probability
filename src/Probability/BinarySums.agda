{-# OPTIONS --safe --without-K #-}
-- Sums over all 2^J masks s : Fin J → Bool, in a commutative semiring.
--
-- `masks` splits on the first coordinate. It respects equality and is
-- linear. `WordSums.sum` is the sum over ℕ.
open import Algebra.Bundles using (CommutativeSemiring)
module Probability.BinarySums {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero)
open import Algebra.Properties.CommutativeSemigroup +-commutativeSemigroup using (interchange)
open import Data.Nat.Base using (zero; suc)
open import Data.Fin.Base using (Fin)
open import Data.Bool.Base using (Bool; true; false)
open import Probability.FixedWeight using (cons)

masks : ∀ {J} → ((Fin J → Bool) → Carrier) → Carrier
masks {zero} f = f (λ ())
masks {suc J} f = masks (λ s → f (cons false s)) + masks (λ s → f (cons true s))

masks-cong : ∀ {J} {f g : (Fin J → Bool) → Carrier} → (∀ s → f s ≈ g s) → masks f ≈ masks g
masks-cong {zero} h = h _
masks-cong {suc J} h = +-cong (masks-cong {J} (λ s → h (cons false s))) (masks-cong {J} (λ s → h (cons true s)))

masks-+ : ∀ {J} (f g : (Fin J → Bool) → Carrier) → masks (λ s → f s + g s) ≈ masks f + masks g
masks-+ {zero} f g = refl
masks-+ {suc J} f g = trans (+-cong (masks-+ (λ s → f (cons false s)) (λ s → g (cons false s))) (masks-+ (λ s → f (cons true s)) (λ s → g (cons true s)))) (interchange _ _ _ _)

masks-scale : ∀ {J} a (f : (Fin J → Bool) → Carrier) → masks (λ s → a * f s) ≈ a * masks f
masks-scale {zero} a f = refl
masks-scale {suc J} a f = trans (+-cong (masks-scale a (λ s → f (cons false s))) (masks-scale a (λ s → f (cons true s)))) (sym (distribˡ a _ _))

masks-zero : ∀ {J} → masks {J} (λ _ → 0#) ≈ 0#
masks-zero {zero} = refl
masks-zero {suc J} = trans (+-cong (masks-zero {J}) (masks-zero {J})) (+-identityˡ 0#)
