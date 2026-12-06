{-# OPTIONS --safe --without-K #-}
-- Count incidences between consecutive binary Hamming shells. Each word
-- with z+1 zeros has z+1 upward edges, and each word in the next shell
-- has o+1 downward edges. Counting the first bit separately avoids
-- dividing by a shell size.
module Probability.AdjacentShells where

open import Data.Bool.Base using (Bool; false; true)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≤_; z≤n)
import Data.Nat.Properties as N
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Relation.Binary.PropositionalEquality using (_≡_; subst; subst₂; sym)

Obs = List Bool → ℕ
shell : ℕ → ℕ → Obs → ℕ
shell zero zero f = f []
shell (suc z) zero f = shell z zero (λ xs → f (false ∷ xs))
shell zero (suc o) f = shell zero o (λ xs → f (true ∷ xs))
shell (suc z) (suc o) f = shell z (suc o) (λ xs → f (false ∷ xs)) + shell (suc z) o (λ xs → f (true ∷ xs))

mono : ∀ z o {f g} → (∀ xs → f xs ≤ g xs) → shell z o f ≤ shell z o g
mono zero zero p = p []
mono (suc z) zero p = mono z zero (λ xs → p (false ∷ xs))
mono zero (suc o) p = mono zero o (λ xs → p (true ∷ xs))
mono (suc z) (suc o) p = N.+-mono-≤ (mono z (suc o) (λ xs → p (false ∷ xs))) (mono (suc z) o (λ xs → p (true ∷ xs)))

Increasing : Obs → Set
Increasing f = ∀ pre post → f (pre ++ false ∷ post) ≤ f (pre ++ true ∷ post)

private
  combine : ∀ z o x y u v → z * x ≤ suc o * u → suc z * y ≤ o * v → x ≤ v →
    suc z * (x + y) ≤ suc o * (u + v)
  combine z o x y u v a b c = subst₂ _≤_ (l z x y) (r o u v) (N.+-mono-≤ (N.+-mono-≤ a b) c)
    where
    l : ∀ z x y → z * x + suc z * y + x ≡ suc z * (x + y)
    l = solve-∀
    r : ∀ o u v → suc o * u + o * v + v ≡ suc o * (u + v)
    r = solve-∀

adjacent : ∀ z o f → Increasing f → suc z * shell (suc z) o f ≤ suc o * shell z (suc o) f
adjacent zero zero f up = N.*-monoʳ-≤ 1 (up [] [])
adjacent (suc z) zero f up = subst (λ q → suc (suc z) * q ≤ 1 * shell (suc z) 1 f) (N.+-identityʳ x)
  (combine (suc z) 0 x 0 _ _ (adjacent z 0 (λ xs → f (false ∷ xs)) (λ pre → up (false ∷ pre)))
    (N.≤-reflexive (N.*-zeroʳ (suc (suc z)))) (mono (suc z) 0 (up [])))
  where x = shell (suc z) 0 (λ xs → f (false ∷ xs))
adjacent zero (suc o) f up = combine 0 (suc o) _ _ 0 _ z≤n
  (adjacent 0 o (λ xs → f (true ∷ xs)) (λ pre → up (true ∷ pre))) (mono 0 (suc o) (up []))
adjacent (suc z) (suc o) f up = combine (suc z) (suc o) _ _ (shell z (suc (suc o)) (λ xs → f (false ∷ xs))) _
  (adjacent z (suc o) (λ xs → f (false ∷ xs)) (λ pre → up (false ∷ pre)))
  (adjacent (suc z) o (λ xs → f (true ∷ xs)) (λ pre → up (true ∷ pre)))
  (mono (suc z) (suc o) (up []))
