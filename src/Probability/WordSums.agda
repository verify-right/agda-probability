{-# OPTIONS --safe --without-K #-}
-- Sums over all 2ⁿ binary words of length n.
--
-- `sum f` adds f over the 2ⁿ words. A function on words is `Extensional`
-- when it gives equal values on pointwise equal words. For such f:
--   * `sum-at`: the sum can be split on any coordinate j, not only the
--     first one;
--   * `sum-permute`: the sum is invariant under a permutation π of the
--     coordinates, Σ_v f(v ∘ π) = Σ_v f(v);
--   * `count-permute`: the same for the number of words in an event.
-- The proof of `sum-permute` writes π as "send 0 to π(0), then permute the
-- remaining coordinates" (stdlib `insert-remove`) and splits the sum at
-- π(0).
module Probability.WordSums where

open import Data.Nat.Base using (ℕ; zero; suc; _+_)
import Data.Nat.Properties as NP
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Fin.Base using (Fin; zero; suc; punchIn)
open import Data.Fin.Permutation using (Permutation; _⟨$⟩ʳ_; insert; remove; insert-punchIn; insert-remove)
open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Probability.FixedWeight using (Vector; cons; tail; vectors; count; total; count-total)

private
  variable n : ℕ

  swap : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
  swap a b c d = trans (NP.+-assoc a b (c + d)) (trans (cong (a +_) (trans (sym (NP.+-assoc b c d))
                   (trans (cong (_+ d) (NP.+-comm b c)) (NP.+-assoc c b d)))) (sym (NP.+-assoc a c (b + d))))

-- f gives equal values on pointwise equal words.
Extensional : (Vector n → ℕ) → Set
Extensional {n} f = ∀ {u v : Vector n} → (∀ i → u i ≡ v i) → f u ≡ f v

-- Σ_v f(v), splitting on the first coordinate.
sum : (Vector n → ℕ) → ℕ
sum {zero} f = f (λ ())
sum {suc n} f = sum (λ v → f (cons false v)) + sum (λ v → f (cons true v))

sum-cong : {f g : Vector n → ℕ} → (∀ v → f v ≡ g v) → sum f ≡ sum g
sum-cong {zero} e = e _
sum-cong {suc n} e = cong₂ _+_ (sum-cong (λ v → e (cons false v))) (sum-cong (λ v → e (cons true v)))

sum-+ : (f g : Vector n → ℕ) → sum (λ v → f v + g v) ≡ sum f + sum g
sum-+ {zero} f g = refl
sum-+ {suc n} f g = trans (cong₂ _+_ (sum-+ (λ v → f (cons false v)) (λ v → g (cons false v)))
                                     (sum-+ (λ v → f (cons true v)) (λ v → g (cons true v))))
                          (swap (sum (λ v → f (cons false v))) (sum (λ v → g (cons false v)))
                                (sum (λ v → f (cons true v))) (sum (λ v → g (cons true v))))

-- The word that is b at j and u elsewhere.
insertAt : Fin (suc n) → Bool → Vector n → Vector (suc n)
insertAt zero b u = cons b u
insertAt {suc n} (suc j) b u = cons (u zero) (insertAt j b (tail u))

insertAt-at : ∀ (j : Fin (suc n)) b u → insertAt j b u j ≡ b
insertAt-at zero b u = refl
insertAt-at {suc n} (suc j) b u = insertAt-at j b (tail u)

insertAt-punchIn : ∀ (j : Fin (suc n)) b u k → insertAt j b u (punchIn j k) ≡ u k
insertAt-punchIn zero b u k = refl
insertAt-punchIn {suc n} (suc j) b u zero = refl
insertAt-punchIn {suc n} (suc j) b u (suc k) = insertAt-punchIn j b (tail u) k

-- Fixing the first coordinate keeps a function extensional.
ext-cons : {f : Vector (suc n) → ℕ} → Extensional f → ∀ c → Extensional (λ v → f (cons c v))
ext-cons ext c p = ext λ { zero → refl ; (suc i) → p i }

-- The sum splits on coordinate j.
sum-at : ∀ (j : Fin (suc n)) (f : Vector (suc n) → ℕ) → Extensional f →
  sum f ≡ sum (λ u → f (insertAt j false u)) + sum (λ u → f (insertAt j true u))
sum-at zero f ext = refl
sum-at {suc n} (suc j) f ext =
  trans (cong₂ _+_ (sum-at j (λ w → f (cons false w)) (ext-cons ext false))
                   (sum-at j (λ w → f (cons true w)) (ext-cons ext true)))
        (swap (sum (λ u → f (cons false (insertAt j false u)))) (sum (λ u → f (cons false (insertAt j true u))))
              (sum (λ u → f (cons true (insertAt j false u)))) (sum (λ u → f (cons true (insertAt j true u)))))

-- Σ_v f(v ∘ π) = Σ_v f(v).
sum-permute : ∀ (π : Permutation n n) (f : Vector n → ℕ) → Extensional f →
  sum (λ v → f (λ i → v (π ⟨$⟩ʳ i))) ≡ sum f
sum-permute {zero} π f ext = ext (λ ())
sum-permute {suc n} π f ext =
  trans (sum-at j (λ v → f (λ i → v (π ⟨$⟩ʳ i))) (λ p → ext (λ i → p (π ⟨$⟩ʳ i))))
        (cong₂ _+_ (part false) (part true))
  where
  j = π ⟨$⟩ʳ zero
  σ = remove zero π
  -- π sends suc k to punchIn j (σ k).
  rest : ∀ k → π ⟨$⟩ʳ suc k ≡ punchIn j (σ ⟨$⟩ʳ k)
  rest k = trans (sym (insert-remove zero π (suc k))) (insert-punchIn zero j σ k)
  part : ∀ b → sum (λ u → f (λ i → insertAt j b u (π ⟨$⟩ʳ i))) ≡ sum (λ u → f (cons b u))
  part b = trans (sum-cong (λ u → ext λ { zero → insertAt-at j b u
                                        ; (suc k) → trans (cong (insertAt j b u) (rest k)) (insertAt-punchIn j b u (σ ⟨$⟩ʳ k)) }))
                 (sum-permute σ (λ u → f (cons b u)) (ext-cons ext b))

------------------------------------------------------------------------
-- Counting over the list of all words.

private
  total-++ : ∀ {A : Set} (g : A → ℕ) xs ys → total g (xs ++ ys) ≡ total g xs + total g ys
  total-++ g [] ys = refl
  total-++ g (x ∷ xs) ys = trans (cong (g x +_) (total-++ g xs ys)) (sym (NP.+-assoc (g x) _ _))

  total-map : ∀ {A B : Set} (g : B → ℕ) (f : A → B) xs → total g (map f xs) ≡ total (λ x → g (f x)) xs
  total-map g f [] = refl
  total-map g f (x ∷ xs) = cong (g (f x) +_) (total-map g f xs)

total-vectors : ∀ (g : Vector n → ℕ) → total g (vectors n) ≡ sum g
total-vectors {zero} g = NP.+-identityʳ _
total-vectors {suc n} g =
  trans (total-++ g (map (cons false) (vectors n)) (map (cons true) (vectors n)))
        (cong₂ _+_ (trans (total-map g (cons false) (vectors n)) (total-vectors (λ v → g (cons false v))))
                   (trans (total-map g (cons true) (vectors n)) (total-vectors (λ v → g (cons true v)))))

-- The number of words in an event is invariant under permutations of the
-- coordinates.
count-permute : ∀ (π : Permutation n n) (p : Vector n → Bool) →
  (∀ {u v : Vector n} → (∀ i → u i ≡ v i) → p u ≡ p v) →
  count (λ v → p (λ i → v (π ⟨$⟩ʳ i))) (vectors n) ≡ count p (vectors n)
count-permute {n} π p ext =
  trans (count-total _ (vectors n)) (trans (total-vectors {n} (λ v → if p (λ i → v (π ⟨$⟩ʳ i)) then 1 else 0))
  (trans (sum-permute π (λ v → if p v then 1 else 0) (λ e → cong (λ b → if b then 1 else 0) (ext e)))
         (sym (trans (count-total p (vectors n)) (total-vectors {n} (λ v → if p v then 1 else 0))))))
