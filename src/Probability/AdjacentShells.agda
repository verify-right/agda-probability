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

-- The common edge count converts the incidence inequality to a comparison
-- of shell averages without division.
size : ℕ → ℕ → ℕ
size z o = shell z o (λ _ → 1)

private
  open import Relation.Binary.PropositionalEquality using (refl; cong; cong₂; trans)

  complement : ∀ z o → size z o ≡ size o z
  complement zero zero = refl
  complement (suc z) zero = complement z zero
  complement zero (suc o) = complement zero o
  complement (suc z) (suc o) = trans (cong₂ _+_ (complement z (suc o)) (complement (suc z) o)) (N.+-comm (size (suc o) z) (size o (suc z)))

edges : ∀ z o → suc z * size (suc z) o ≡ suc o * size z (suc o)
edges z o = N.≤-antisym (adjacent z o (λ _ → 1) (λ _ _ → N.≤-refl))
  (subst₂ _≤_ (cong (suc o *_) (complement (suc o) z)) (cong (suc z *_) (complement o (suc z)))
    (adjacent o z (λ _ → 1) (λ _ _ → N.≤-refl)))

average-monotone : ∀ z o f → Increasing f →
  shell (suc z) o f * size z (suc o) ≤ shell z (suc o) f * size (suc z) o
average-monotone z o f up = N.*-cancelʳ-≤ _ _ q
  (subst₂ _≤_ left (move q b u) (N.*-monoˡ-≤ u (adjacent z o f up)))
  where
  p = suc z
  q = suc o
  a = shell (suc z) o f
  b = shell z (suc o) f
  u = size (suc z) o
  v = size z (suc o)
  move : ∀ p a u → p * a * u ≡ a * u * p
  move = solve-∀
  swap : ∀ p a u → p * a * u ≡ a * (p * u)
  swap = solve-∀
  left = trans (swap p a u) (trans (cong (a *_) (edges z o)) (trans (sym (swap q a v)) (move q a v)))
