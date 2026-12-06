{-# OPTIONS --safe --without-K #-}
-- Upper bound for a finite set covered by even-weight shells.
module Probability.EvenShells where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≤_; _≡ᵇ_; z≤n; s≤s)
import Data.Nat.Properties as N
open import Data.Bool.Base using (Bool; true; false; T; _∨_; if_then_else_)
open import Data.List.Base using (List; [])
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Probability.FixedWeight using (Vector; weight; vectors; count; count-total; fixed-weight-count; choose; upto; total; total-+)
open import Probability.Finite using (total-mono)

shell : ∀ {n} → ℕ → Vector n → Bool
shell j x = weight x ≡ᵇ (2 * j)

union : ∀ {n} → ℕ → Vector n → Bool
union zero x = shell zero x
union (suc r) x = union r x ∨ shell (suc r) x

private
  bit : Bool → ℕ
  bit b = if b then 1 else 0

  bit-or : ∀ a b → bit (a ∨ b) ≤ bit a + bit b
  bit-or false false = z≤n
  bit-or false true = N.≤-refl
  bit-or true false = N.≤-refl
  bit-or true true = s≤s z≤n

  count-or : ∀ {A : Set} (p q : A → Bool) xs →
    count (λ x → p x ∨ q x) xs ≤ count p xs + count q xs
  count-or p q xs = subst (_≤ count p xs + count q xs) (sym (count-total _ xs))
    (N.≤-trans (total-mono (λ x → bit-or (p x) (q x)) xs)
      (N.≤-reflexive (trans (total-+ (λ x → bit (p x)) (λ x → bit (q x)) xs)
        (cong₂ _+_ (sym (count-total p xs)) (sym (count-total q xs))))))
    where open import Relation.Binary.PropositionalEquality using (cong₂)

  or-right : ∀ b → b ∨ true ≡ true
  or-right false = refl
  or-right true = refl

  true-of-T : ∀ {b} → T b → b ≡ true
  true-of-T {true} _ = refl
  true-of-T {false} ()

-- If the weight is 2j for j ≤ r, the word belongs to the union.
member : ∀ {n} (x : Vector n) j r → j ≤ r → weight x ≡ 2 * j → union r x ≡ true
member x zero zero le eq = true-of-T (N.≡⇒≡ᵇ _ _ eq)
member x j (suc r) le eq with N.m≤n⇒m<n∨m≡n le
... | inj₁ lt rewrite member x j r (N.≤-pred lt) eq = refl
... | inj₂ refl rewrite true-of-T (N.≡⇒≡ᵇ _ _ eq) = or-right (union r x)

-- A union bound followed by the exact size of each weight shell.
union-count : ∀ n r → count (union {n} r) (vectors n) ≤ upto (λ j → choose n (2 * j)) r
union-count n zero = N.≤-reflexive (fixed-weight-count n 0)
union-count n (suc r) = N.≤-trans (count-or (union r) (shell (suc r)) (vectors n))
  (N.+-mono-≤ (union-count n r) (N.≤-reflexive (fixed-weight-count n (2 * suc r))))

-- Any predicate covered by those shells obeys the same bound.
bound : ∀ {n} (p : Vector n → Bool) r →
  (∀ x → p x ≡ true → Σ ℕ (λ j → j ≤ r × weight x ≡ 2 * j)) →
  count p (vectors n) ≤ upto (λ j → choose n (2 * j)) r
bound {n} p r covered = N.≤-trans
  (subst (_≤ count (union r) (vectors n)) (sym (count-total p (vectors n)))
    (N.≤-trans (total-mono point (vectors n)) (N.≤-reflexive (sym (count-total (union r) (vectors n))))))
  (union-count n r)
  where
  point : ∀ x → (if p x then 1 else 0) ≤ (if union r x then 1 else 0)
  point x with p x in eq
  ... | false = z≤n
  ... | true with covered x eq
  ...   | j , le , wt rewrite member x j r le wt = N.≤-refl

open import Probability.DifferenceShell using (Realizable; necessary)

-- Differences of two weight-r words have weight 2j for some j ≤ r.
difference-bound : ∀ {n} (p : Vector n → Bool) r →
  (∀ x → p x ≡ true → Realizable x r) →
  count p (vectors n) ≤ upto (λ j → choose n (2 * j)) r
difference-bound p r sound = bound p r (λ x yes → extract {x = x} (necessary x r (sound x yes)))
  where
  extract : ∀ {n} {x : Vector n} → Probability.DifferenceShell.Admissible x r →
    Σ ℕ (λ j → j ≤ r × weight x ≡ 2 * j)
  extract (j , k , wt , eq , room) = j , subst (j ≤_) (sym eq) (N.m≤m+n j k) , wt
  import Probability.DifferenceShell

-- Every realizable equal-weight difference lies in the even-shell union.
realizable-member : ∀ {n} (x : Vector n) r → Realizable x r → union r x ≡ true
realizable-member x r witness with necessary x r witness
... | j , k , wt , eq , room = member x j r (subst (j ≤_) (sym eq) (N.m≤m+n j k)) wt

-- Every XOR of two equal-weight words lies in the even-shell union.
pair-member : ∀ {n} (a b : Vector n) r → weight a ≡ r → weight b ≡ r →
  union r (λ i → a i Data.Bool.Base.xor b i) ≡ true
pair-member a b r aw bw = realizable-member (λ i → a i Data.Bool.Base.xor b i) r (a , aw , second)
  where
  import Data.Bool.Base
  import Data.Bool.Properties as B
  second : weight (λ i → (a i Data.Bool.Base.xor b i) Data.Bool.Base.xor a i) ≡ r
  second = trans (Probability.FixedWeight.weight-cong (λ i → trans (B.xor-comm (a i Data.Bool.Base.xor b i) (a i))
    (trans (sym (B.xor-assoc (a i) (a i) (b i))) (cong (Data.Bool.Base._xor b i) (B.xor-same (a i)))))) bw

module Example where
  seven : count (union {4} 1) (vectors 4) ≡ 7
  seven = refl
  seven-bound : count (union {4} 1) (vectors 4) ≤ upto (λ j → choose 4 (2 * j)) 1
  seven-bound = union-count 4 1

-- The shell predicate depends only on the pointwise word.
union-cong : ∀ {n} {x y : Vector n} → (∀ i → x i ≡ y i) → ∀ r → union r x ≡ union r y
union-cong {x = x} {y} eq zero = cong (_≡ᵇ 0) (Probability.FixedWeight.weight-cong eq)
union-cong {x = x} {y} eq (suc r) =
  Relation.Binary.PropositionalEquality.cong₂ _∨_ (union-cong eq r)
    (cong (λ z → z ≡ᵇ 2 * suc r) (Probability.FixedWeight.weight-cong eq))

-- The same bound for the finite vector enumeration used by tuple images.
open import Data.Vec.Base using (lookup)
open import Probability.Finite using (Finite; vectors≡; bool)
open import Probability.WordEnumeration using (sum-words)

vector-union-count : ∀ n r → count (λ v → union r (lookup v)) (Finite.elements (vectors≡ bool n)) ≤
  upto (λ j → choose n (2 * j)) r
vector-union-count n r = N.≤-trans (N.≤-reflexive equal) (union-count n r)
  where
  equal : count (λ v → union r (lookup v)) (Finite.elements (vectors≡ bool n)) ≡ count (union r) (vectors n)
  equal = trans (count-total _ (Finite.elements (vectors≡ bool n)))
    (trans (sum-words n (λ x → if union r x then 1 else 0)
      (λ eq → cong (λ z → if z then 1 else 0) (union-cong eq r)))
      (sym (count-total (union r) (vectors n))))
