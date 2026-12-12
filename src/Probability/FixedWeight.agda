{-# OPTIONS --safe --without-K #-}
-- Fixed-weight binary vectors and the hypergeometric distribution.
--
-- For a binary vector A of length n with a ones and m zeros, the number of
-- vectors v with |v| = j + k and |A ∧ v| = j is C(a, j)·C(m, k)
-- (`hypergeometric`). Taking A = 0 gives C(n, b) vectors of weight b
-- (`fixed-weight-count`). So for v uniform among the vectors of weight
-- b = j + k,
--
--   Pr[|A ∧ v| = j] = C(a, j)·C(n − a, b − j) / C(n, b).
--
-- The vectors are enumerated by `vectors n`, a list of all 2ⁿ vectors; it
-- defines the sample space in proofs and small tests, while the counts
-- themselves are binomial coefficients.
module Probability.FixedWeight where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _≡ᵇ_)
import Data.Nat.Properties as NP
open import Data.Nat.Combinatorics using (_C_; nCk+nC[k+1]≡[n+1]C[k+1])
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Bool.Base using (Bool; true; false; _∧_; if_then_else_; T)
open import Data.Empty using (⊥-elim)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Nullary.Decidable using (yes; no)
open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Relation.Binary.PropositionalEquality as E using (_≡_; _≢_; refl; sym; trans; cong; cong₂)
open import Data.Nat.Tactic.RingSolver using (solve-∀)

Vector : ℕ → Set
Vector n = Fin n → Bool

cons : ∀ {n} → Bool → Vector n → Vector (suc n)
cons b v zero = b
cons b v (suc i) = v i

tail : ∀ {n} → Vector (suc n) → Vector n
tail v i = v (suc i)

-- Number of ones.
weight : ∀ {n} → Vector n → ℕ
weight {zero} v = 0
weight {suc n} v = (if v zero then 1 else 0) + weight (tail v)

-- Number of zeros.
zeros : ∀ {n} → Vector n → ℕ
zeros {zero} v = 0
zeros {suc n} v = (if v zero then 0 else 1) + zeros (tail v)

-- |A ∧ v|.
common : ∀ {n} → Vector n → Vector n → ℕ
common A v = weight (λ i → A i ∧ v i)

-- All 2ⁿ vectors.
vectors : ∀ n → List (Vector n)
vectors zero = (λ ()) ∷ []
vectors (suc n) = map (cons false) (vectors n) ++ map (cons true) (vectors n)

------------------------------------------------------------------------
-- Counting over lists.

count : ∀ {A : Set} → (A → Bool) → List A → ℕ
count p [] = 0
count p (x ∷ xs) = (if p x then 1 else 0) + count p xs

count-++ : ∀ {A : Set} (p : A → Bool) xs ys → count p (xs ++ ys) ≡ count p xs + count p ys
count-++ p [] ys = refl
count-++ p (x ∷ xs) ys = trans (cong ((if p x then 1 else 0) +_) (count-++ p xs ys)) (sym (NP.+-assoc (if p x then 1 else 0) _ _))

count-map : ∀ {A B : Set} (p : B → Bool) (f : A → B) xs → count p (map f xs) ≡ count (λ x → p (f x)) xs
count-map p f [] = refl
count-map p f (x ∷ xs) = cong ((if p (f x) then 1 else 0) +_) (count-map p f xs)

count-cong : ∀ {A : Set} {p q : A → Bool} → (∀ x → p x ≡ q x) → ∀ xs → count p xs ≡ count q xs
count-cong h [] = refl
count-cong {p = p} {q} h (x ∷ xs) = cong₂ _+_ (cong (λ b → if b then 1 else 0) (h x)) (count-cong h xs)

-- An event that never holds has count 0.
count-none : ∀ {A : Set} (p : A → Bool) → (∀ x → p x ≡ false) → ∀ xs → count p xs ≡ 0
count-none p h [] = refl
count-none p h (x ∷ xs) = trans (cong (λ b → (if b then 1 else 0) + count p xs) (h x)) (count-none p h xs)

------------------------------------------------------------------------
-- The hypergeometric count.

-- The event |v| = b and |A ∧ v| = j.
Event : ∀ {n} → Vector n → ℕ → ℕ → Vector n → Bool
Event A b j v = (weight v ≡ᵇ b) ∧ (common A v ≡ᵇ j)

private
  true⇒T : ∀ {b} → b ≡ true → T b
  true⇒T refl = _

  ≡ᵇ-refl : ∀ n → (n ≡ᵇ n) ≡ true
  ≡ᵇ-refl zero = refl
  ≡ᵇ-refl (suc n) = ≡ᵇ-refl n

  -- |A ∧ v| ≤ |v|.
  common≤weight : ∀ {n} (A v : Vector n) → common A v ℕ.≤ weight v
  common≤weight {zero} A v = ℕ.z≤n
  common≤weight {suc n} A v with A zero | v zero
  ... | true | true = ℕ.s≤s (common≤weight (tail A) (tail v))
  ... | false | true = NP.m≤n⇒m≤1+n (common≤weight (tail A) (tail v))
  ... | true | false = common≤weight (tail A) (tail v)
  ... | false | false = common≤weight (tail A) (tail v)

-- A count of vectors whose common would exceed their weight is zero.
impossible : ∀ {n} (A : Vector n) b j → b ℕ.< j → ∀ xs → count (Event A b j) xs ≡ 0
impossible A b j b<j = count-none (Event A b j) never
  where
  never : ∀ v → Event A b j v ≡ false
  never v with weight v ≡ᵇ b in wb | common A v ≡ᵇ j in oj
  ... | false | _ = refl
  ... | true | false = refl
  ... | true | true = ⊥-elim (NP.<-irrefl refl (NP.≤-trans b<j (NP.≤-trans j≤w (NP.≤-reflexive w≡b))))
    where
    w≡b = NP.≡ᵇ⇒≡ (weight v) b (true⇒T wb)
    j≤w = NP.≤-trans (NP.≤-reflexive (sym (NP.≡ᵇ⇒≡ (common A v) j (true⇒T oj)))) (common≤weight A v)

private
  -- Splitting on the first coordinate of v.
  split : ∀ {n} (A : Vector (suc n)) b j →
    count (Event A b j) (vectors (suc n))
      ≡ count (λ v → Event A b j (cons false v)) (vectors n) + count (λ v → Event A b j (cons true v)) (vectors n)
  split {n} A b j = trans (count-++ (Event A b j) (map (cons false) (vectors n)) (map (cons true) (vectors n)))
    (cong₂ _+_ (count-map (Event A b j) (cons false) (vectors n)) (count-map (Event A b j) (cons true) (vectors n)))

------------------------------------------------------------------------
-- Binomial coefficients by Pascal's rule, and agreement with stdlib's _C_.

choose : ℕ → ℕ → ℕ
choose n zero = 1
choose zero (suc k) = 0
choose (suc n) (suc k) = choose n k + choose n (suc k)

-- C(n, 1) = n.
choose-1 : ∀ n → choose n 1 ≡ n
choose-1 zero = refl
choose-1 (suc n) = cong suc (choose-1 n)

-- (k + 1)·C(m + 1, k + 1) = (m + 1)·C(m, k).
absorption : ∀ m k → suc k * choose (suc m) (suc k) ≡ suc m * choose m k
absorption zero zero = refl
absorption zero (suc k) = NP.*-zeroʳ (suc (suc k))
absorption (suc m) zero = trans (NP.+-identityʳ _) (trans (choose-1 (suc (suc m))) (sym (NP.*-identityʳ (suc (suc m)))))
absorption (suc m) (suc k) =
  trans (step₁ k (choose (suc m) (suc k)) (choose (suc m) (suc (suc k))))
    (trans (cong₂ (λ p q → p + choose (suc m) (suc k) + q) (absorption m k) (absorption m (suc k)))
      (step₂ m (choose m k) (choose m (suc k))))
  where
  step₁ : ∀ k x y → suc (suc k) * (x + y) ≡ suc k * x + x + suc (suc k) * y
  step₁ = solve-∀
  step₂ : ∀ m u v → suc m * u + (u + v) + suc m * v ≡ suc (suc m) * (u + v)
  step₂ = solve-∀

-- C(n, k) = 0 for k > n.
choose-above : ∀ n k → n ℕ.< k → choose n k ≡ 0
choose-above zero (suc k) _ = refl
choose-above (suc n) (suc k) (ℕ.s≤s n<k) = cong₂ _+_ (choose-above n k n<k) (choose-above n (suc k) (NP.m<n⇒m<1+n n<k))

-- Adjacent ratio: (k + 1)·C(n, k + 1) = (n − k)·C(n, k). With k ≤ n this is
-- absorption minus (k + 1)·C(n, k) (Pascal's rule); otherwise both sides are 0.
adjacent : ∀ n k → suc k * choose n (suc k) ≡ (n ℕ.∸ k) * choose n k
adjacent n k with NP.≤-total k n
... | inj₂ n≤k = trans (trans (cong (suc k *_) (choose-above n (suc k) (ℕ.s≤s n≤k))) (NP.*-zeroʳ (suc k)))
                       (cong (_* choose n k) (sym (NP.m≤n⇒m∸n≡0 n≤k)))
... | inj₁ k≤n = NP.+-cancelʳ-≡ (suc k * choose n k) _ _ (begin
  suc k * choose n (suc k) + suc k * choose n k  ≡⟨ reorder (suc k) (choose n (suc k)) (choose n k) ⟩
  suc k * choose (suc n) (suc k)                  ≡⟨ absorption n k ⟩
  suc n * choose n k                              ≡⟨ cong (_* choose n k) split-n ⟩
  ((n ℕ.∸ k) + suc k) * choose n k                ≡⟨ NP.*-distribʳ-+ (choose n k) (n ℕ.∸ k) (suc k) ⟩
  (n ℕ.∸ k) * choose n k + suc k * choose n k     ∎)
  where
  open E.≡-Reasoning
  reorder : ∀ a x y → a * x + a * y ≡ a * (y + x)
  reorder = solve-∀
  split-n : suc n ≡ (n ℕ.∸ k) + suc k
  split-n = sym (trans (NP.+-suc (n ℕ.∸ k) k) (cong suc (NP.m∸n+n≡m k≤n)))

choose≡C : ∀ n k → choose n k ≡ n C k
choose≡C n zero = sym (C0 n)
  where
  C0 : ∀ n → n C 0 ≡ 1
  C0 zero = refl
  C0 (suc n) = refl
choose≡C zero (suc k) = refl
choose≡C (suc n) (suc k) = trans (cong₂ _+_ (choose≡C n k) (choose≡C n (suc k))) (nCk+nC[k+1]≡[n+1]C[k+1] n k)

private
  ∧-false : ∀ b → (b ∧ false) ≡ false
  ∧-false true = refl
  ∧-false false = refl

  -- With a fixed first coordinate a of A.
  hypergeometric-cons : ∀ {n} a (A : Vector n) j k →
    (∀ j k → count (Event A (j + k) j) (vectors n) ≡ choose (weight A) j * choose (zeros A) k) →
    count (Event (cons a A) (j + k) j) (vectors (suc n)) ≡ choose (weight (cons a A)) j * choose (zeros (cons a A)) k
  hypergeometric-cons {n} true A zero k ih = trans (split (cons true A) k zero)
    (trans (cong₂ _+_ (ih zero k) (count-none _ (λ v → ∧-false _) (vectors n))) (NP.+-identityʳ _))
  hypergeometric-cons {n} true A (suc j) k ih = trans (split (cons true A) (suc j + k) (suc j))
    (trans (cong₂ _+_ (ih (suc j) k) (ih j k))
      (trans (NP.+-comm (choose (weight A) (suc j) * choose (zeros A) k) _)
        (sym (NP.*-distribʳ-+ (choose (zeros A) k) (choose (weight A) j) (choose (weight A) (suc j))))))
  hypergeometric-cons {n} false A j zero ih = trans (split (cons false A) (j + 0) j)
    (trans (cong₂ _+_ (ih j zero) (impossible′ j)) (NP.+-identityʳ _))
    where
    impossible′ : ∀ j → count (λ v → Event (cons false A) (j + 0) j (cons true v)) (vectors n) ≡ 0
    impossible′ zero = count-none _ (λ v → refl) (vectors n)
    impossible′ (suc j) = trans (count-cong (λ v → cong (λ b → (weight v ≡ᵇ b) ∧ (common A v ≡ᵇ suc j)) (NP.+-identityʳ j)) (vectors n))
      (impossible A j (suc j) (NP.n<1+n j) (vectors n))
  hypergeometric-cons {n} false A j (suc k) ih = trans (split (cons false A) (j + suc k) j)
    (trans (cong₂ _+_ (ih j (suc k)) (trans (count-cong (λ v → cong (λ b → (suc (weight v) ≡ᵇ b) ∧ (common A v ≡ᵇ j)) (NP.+-suc j k)) (vectors n)) (ih j k)))
      (trans (NP.+-comm (choose (weight A) j * choose (zeros A) (suc k)) _)
        (sym (NP.*-distribˡ-+ (choose (weight A) j) (choose (zeros A) k) (choose (zeros A) (suc k))))))

-- The hypergeometric count: |{v : |v| = j + k, |A ∧ v| = j}| = C(|A|, j)·C(zeros A, k).
hypergeometric : ∀ {n} (A : Vector n) j k →
  count (Event A (j + k) j) (vectors n) ≡ choose (weight A) j * choose (zeros A) k
hypergeometric {zero} A zero zero = refl
hypergeometric {zero} A zero (suc k) = refl
hypergeometric {zero} A (suc j) k = refl
hypergeometric {suc n} A j k = hypergeometric-cons (A zero) (tail A) j k (hypergeometric (tail A))

-- Exact overlap histogram entry at any j no larger than the sample weight.
overlap-count : ∀ {n} (A : Vector n) r j → j ℕ.≤ r →
  count (Event A r j) (vectors n) ≡ choose (weight A) j * choose (zeros A) (r ℕ.∸ j)
overlap-count {n} A r j j≤r =
  trans (count-cong (λ v → cong (λ z → Event A z j v) (sym (NP.m+[n∸m]≡n j≤r))) (vectors n))
    (hypergeometric A j (r ℕ.∸ j))

-- There are C(n, b) vectors of weight b.
fixed-weight-count : ∀ n b → count (λ v → weight v ≡ᵇ b) (vectors n) ≡ choose n b
fixed-weight-count n b = trans (count-cong (λ v → sym (trans (cong ((weight v ≡ᵇ b) ∧_) (none v)) (∧-true _))) (vectors n))
  (trans (hypergeometric zero-vector 0 b) (trans (NP.+-identityʳ _) (cong (λ m → choose m b) (zeros-zero n))))
  where
  zero-vector : Vector n
  zero-vector _ = false
  none : ∀ (v : Vector n) → (common zero-vector v ≡ᵇ 0) ≡ true
  none v = cong (_≡ᵇ 0) (no-common n v) 
    where
    no-common : ∀ n (v : Vector n) → weight {n} (λ i → false ∧ v i) ≡ 0
    no-common zero v = refl
    no-common (suc n) v = no-common n (tail v)
  ∧-true : ∀ b → (b ∧ true) ≡ b
  ∧-true true = refl
  ∧-true false = refl
  zeros-zero : ∀ n → zeros {n} (λ _ → false) ≡ n
  zeros-zero zero = refl
  zeros-zero (suc n) = cong suc (zeros-zero n)

------------------------------------------------------------------------
-- Partitioning by the overlap.

-- Σ_{x ∈ xs} g(x).
total : ∀ {A : Set} → (A → ℕ) → List A → ℕ
total g [] = 0
total g (x ∷ xs) = g x + total g xs

-- Σ_{j=0}^{b} g(j).
upto : (ℕ → ℕ) → ℕ → ℕ
upto g zero = g 0
upto g (suc b) = upto g b + g (suc b)

-- Shift an inclusive sum past an initial block of zero terms.
upto-suc-shift : ∀ (f : ℕ → ℕ) n → upto f (suc n) ≡ f 0 + upto (λ j → f (suc j)) n
upto-suc-shift f zero = refl
upto-suc-shift f (suc n) = trans (cong (_+ f (suc (suc n))) (upto-suc-shift f n))
  (NP.+-assoc (f 0) (upto (λ j → f (suc j)) n) (f (suc (suc n))))

upto-shift-zero : ∀ (f : ℕ → ℕ) k r → (∀ j → j ℕ.< k → f j ≡ 0) →
  upto f (k + r) ≡ upto (λ j → f (k + j)) r
upto-shift-zero f zero r zeroes = refl
upto-shift-zero f (suc k) r zeroes = trans (upto-suc-shift f (k + r))
  (trans (cong (λ z → z + upto (λ j → f (suc j)) (k + r)) (zeroes 0 (ℕ.s≤s ℕ.z≤n)))
    (upto-shift-zero (λ j → f (suc j)) k r (λ j lt → zeroes (suc j) (ℕ.s≤s lt))))

total-+ : ∀ {A : Set} (g h : A → ℕ) xs → total (λ x → g x + h x) xs ≡ total g xs + total h xs
total-+ g h [] = refl
total-+ g h (x ∷ xs) = trans (cong ((g x + h x) +_) (total-+ g h xs)) (swap (g x) (h x) (total g xs) (total h xs))
  where
  swap : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
  swap = solve-∀

total-cong : ∀ {A : Set} {g h : A → ℕ} → (∀ x → g x ≡ h x) → ∀ xs → total g xs ≡ total h xs
total-cong e [] = refl
total-cong e (x ∷ xs) = cong₂ _+_ (e x) (total-cong e xs)

-- Sums over j commute with sums over outcomes.
total-upto : ∀ {A : Set} (g : ℕ → A → ℕ) b xs → total (λ x → upto (λ j → g j x) b) xs ≡ upto (λ j → total (g j) xs) b
total-upto g zero xs = refl
total-upto g (suc b) xs = trans (total-+ (λ x → upto (λ j → g j x) b) (g (suc b)) xs) (cong (_+ total (g (suc b)) xs) (total-upto g b xs))

count-total : ∀ {A : Set} (p : A → Bool) xs → count p xs ≡ total (λ x → if p x then 1 else 0) xs
count-total p [] = refl
count-total p (x ∷ xs) = cong ((if p x then 1 else 0) +_) (count-total p xs)

private
  indicator : Bool → ℕ
  indicator b = if b then 1 else 0

  ∧-true : ∀ b → (b ∧ true) ≡ b
  ∧-true true = refl
  ∧-true false = refl

  ≡ᵇ-false : ∀ {c j} → j ≢ c → (c ≡ᵇ j) ≡ false
  ≡ᵇ-false {c} {j} ne with c ≡ᵇ j in e
  ... | false = refl
  ... | true = ⊥-elim (ne (sym (NP.≡ᵇ⇒≡ c j (true⇒T e))))

  -- Terms with j < c vanish.
  below : ∀ (f : ℕ → Bool) c b → b ℕ.< c → upto (λ j → indicator (f j ∧ (c ≡ᵇ j))) b ≡ 0
  below f c zero 0<c = cong indicator (trans (cong (f 0 ∧_) (≡ᵇ-false {c} {0} (λ e → NP.<-irrefl e 0<c))) (∧-false (f 0)))
  below f c (suc b) b<c = trans (cong₂ _+_ (below f c b (NP.<-trans (NP.n<1+n b) b<c))
    (cong indicator (trans (cong (f (suc b) ∧_) (≡ᵇ-false {c} {suc b} (λ e → NP.<-irrefl e b<c))) (∧-false (f (suc b)))))) refl

  -- For c ≤ b: Σ_{j ≤ b} [f j]·[c = j] = [f c].
  select : ∀ (f : ℕ → Bool) c b → c ℕ.≤ b → upto (λ j → indicator (f j ∧ (c ≡ᵇ j))) b ≡ indicator (f c)
  select f zero zero _ = cong indicator (∧-true (f 0))
  select f c (suc b) c≤sb with c NP.≤? b
  ... | yes c≤b = trans (cong₂ _+_ (select f c b c≤b)
          (cong indicator (trans (cong (f (suc b) ∧_) (≡ᵇ-false {c} {suc b} (λ e → NP.<-irrefl (sym e) (ℕ.s≤s c≤b)))) (∧-false (f (suc b))))))
          (NP.+-identityʳ _)
  ... | no c≰b with NP.≤-antisym c≤sb (NP.≰⇒> c≰b)
  ...   | refl = trans (cong₂ _+_ (below f (suc b) b (NP.n<1+n b)) (cong indicator (trans (cong (f (suc b) ∧_) (≡ᵇ-refl b)) (∧-true _)))) refl

-- Counting by the value of the overlap: for any property f of the overlap,
--   |{v : |v| = b, f(|A ∧ v|)}| = Σ_{j ≤ b} [f j]·|{v : |v| = b, |A ∧ v| = j}|.
by-common : ∀ {n} (A : Vector n) b (f : ℕ → Bool) xs →
  count (λ v → (weight v ≡ᵇ b) ∧ f (common A v)) xs ≡ upto (λ j → if f j then count (Event A b j) xs else 0) b
by-common A b f xs = trans (count-total _ xs) (trans (total-cong point xs)
  (trans (total-upto (λ j v → indicator (f j ∧ Event A b j v)) b xs)
    (upto-cong (λ j → trans (sym (count-total (λ v → f j ∧ Event A b j v) xs)) (pull j (f j))) {b})))
  where
  upto-cong : ∀ {g h : ℕ → ℕ} → (∀ j → g j ≡ h j) → ∀ {b} → upto g b ≡ upto h b
  upto-cong e {zero} = e 0
  upto-cong e {suc b} = cong₂ _+_ (upto-cong e {b}) (e (suc b))
  pull : ∀ j a → count (λ v → a ∧ Event A b j v) xs ≡ (if a then count (Event A b j) xs else 0)
  pull j true = refl
  pull j false = count-none _ (λ v → refl) xs
  point : ∀ v → indicator ((weight v ≡ᵇ b) ∧ f (common A v)) ≡ upto (λ j → indicator (f j ∧ Event A b j v)) b
  point v with weight v ≡ᵇ b in wb
  ... | false = sym (zero-terms b)
    where
    zero-terms : ∀ b′ → upto (λ j → indicator (f j ∧ false)) b′ ≡ 0
    zero-terms zero = cong indicator (∧-false (f 0))
    zero-terms (suc b′) = cong₂ _+_ (zero-terms b′) (cong indicator (∧-false (f (suc b′))))
  ... | true = sym (select f (common A v) b (NP.≤-trans (common≤weight A v) (NP.≤-reflexive (NP.≡ᵇ⇒≡ _ _ (true⇒T wb)))))

odd : ℕ → Bool
odd zero = false
odd (suc n) = Data.Bool.Base.not (odd n)
  where import Data.Bool.Base

-- The law of the overlap: for any property f of |A ∧ v|,
--   |{v : |v| = b, f(|A ∧ v|)}| = Σ_{j ≤ b} [f j]·C(|A|, j)·C(zeros A, b − j).
overlap-law : ∀ {n} (A : Vector n) b (f : ℕ → Bool) →
  count (λ v → (weight v ≡ᵇ b) ∧ f (common A v)) (vectors n)
    ≡ upto (λ j → if f j then choose (weight A) j * choose (zeros A) (b ℕ.∸ j) else 0) b
overlap-law {n} A b f = trans (by-common A b f (vectors n)) (upto-cong′ b (λ j j≤b → term j j≤b))
  where
  upto-cong′ : ∀ b {g h : ℕ → ℕ} → (∀ j → j ℕ.≤ b → g j ≡ h j) → upto g b ≡ upto h b
  upto-cong′ zero e = e 0 ℕ.z≤n
  upto-cong′ (suc b) e = cong₂ _+_ (upto-cong′ b (λ j j≤b → e j (NP.m≤n⇒m≤1+n j≤b))) (e (suc b) NP.≤-refl)
  term : ∀ j → j ℕ.≤ b → (if f j then count (Event A b j) (vectors n) else 0)
                        ≡ (if f j then choose (weight A) j * choose (zeros A) (b ℕ.∸ j) else 0)
  term j j≤b with f j
  ... | false = refl
  ... | true = overlap-count A b j j≤b

-- Vandermonde's convolution, indexed by the two parts of a fixed vector.
-- It follows by partitioning all weight-b words by their overlap with A.
overlap-vandermonde : ∀ {n} (A : Vector n) b →
  upto (λ j → choose (weight A) j * choose (zeros A) (b ℕ.∸ j)) b ≡ choose n b
overlap-vandermonde {n} A b = trans (sym (overlap-law A b (λ _ → true)))
  (trans (count-cong (λ v → ∧-true (weight v ≡ᵇ b)) (vectors n)) (fixed-weight-count n b))

-- Every natural-valued function of the overlap can be summed against the
-- exact hypergeometric histogram. Weights can encode factorial moments.
weighted-overlap : ∀ {n} (A : Vector n) b (f : ℕ → ℕ) →
  total (λ v → if weight v ≡ᵇ b then f (common A v) else 0) (vectors n) ≡
  upto (λ j → f j * (choose (weight A) j * choose (zeros A) (b ℕ.∸ j))) b
weighted-overlap {n} A b f = trans (total-cong point (vectors n))
  (trans (total-upto (λ j v → if Event A b j v then f j else 0) b (vectors n))
    (upto-cong-b b (λ j j≤b → trans (count-scale (Event A b j) (f j) (vectors n))
      (cong (f j *_) (overlap-count A b j j≤b)))))
  where
  upto-cong-b : ∀ k {g h : ℕ → ℕ} → (∀ j → j ℕ.≤ k → g j ≡ h j) → upto g k ≡ upto h k
  upto-cong-b zero eq = eq 0 ℕ.z≤n
  upto-cong-b (suc k) eq = cong₂ _+_ (upto-cong-b k (λ j le → eq j (NP.m≤n⇒m≤1+n le))) (eq (suc k) NP.≤-refl)

  count-scale : ∀ {B : Set} (p : B → Bool) c xs →
    total (λ x → if p x then c else 0) xs ≡ c * count p xs
  count-scale p c [] = sym (NP.*-zeroʳ c)
  count-scale p c (x ∷ xs) with p x
  ... | false = count-scale p c xs
  ... | true = trans (cong (c +_) (count-scale p c xs)) (sym (NP.*-suc c (count p xs)))

  scale-upto : ∀ c k (g : ℕ → ℕ) → upto (λ j → c * g j) k ≡ c * upto g k
  scale-upto c zero g = refl
  scale-upto c (suc k) g = trans (cong (_+ c * g (suc k)) (scale-upto c k g)) (sym (NP.*-distribˡ-+ c (upto g k) (g (suc k))))

  point : ∀ v → (if weight v ≡ᵇ b then f (common A v) else 0) ≡
    upto (λ j → if Event A b j v then f j else 0) b
  point v with weight v ≡ᵇ b in wb
  ... | false = sym (zero-terms b)
    where
    zero-terms : ∀ k → upto (λ j → if false then f j else 0) k ≡ 0
    zero-terms zero = refl
    zero-terms (suc k) = trans (NP.+-identityʳ _) (zero-terms k)
  ... | true = sym (trans (upto-cong-b b (λ j _ → convert j))
      (trans (scale-upto (f (common A v)) b (λ j → indicator (true ∧ (common A v ≡ᵇ j))))
        (trans (cong (f (common A v) *_) (select (λ _ → true) (common A v) b
          (NP.≤-trans (common≤weight A v) (NP.≤-reflexive (NP.≡ᵇ⇒≡ _ _ (true⇒T wb))))))
          (NP.*-identityʳ (f (common A v))))))
    where
    convert : ∀ j → (if common A v ≡ᵇ j then f j else 0) ≡ f (common A v) * indicator (true ∧ (common A v ≡ᵇ j))
    convert j with common A v ≡ᵇ j in eq
    ... | false = sym (NP.*-zeroʳ (f (common A v)))
    ... | true = trans (cong f (sym (NP.≡ᵇ⇒≡ _ _ (true⇒T eq)))) (sym (NP.*-identityʳ (f (common A v))))

-- Intersection parity: the number of v with |v| = b and |A ∧ v| odd is
-- Σ_{j ≤ b, j odd} C(|A|, j)·C(zeros A, b − j).
odd-overlap : ∀ {n} (A : Vector n) b →
  count (λ v → (weight v ≡ᵇ b) ∧ odd (common A v)) (vectors n)
    ≡ upto (λ j → if odd j then choose (weight A) j * choose (zeros A) (b ℕ.∸ j) else 0) b
odd-overlap A b = overlap-law A b odd

------------------------------------------------------------------------
-- Weights are invariant under permutations of coordinates.

open import Data.Fin.Permutation using (Permutation; _⟨$⟩ʳ_; _⟨$⟩ˡ_; inverseʳ; inverseˡ)
import Probability.Counting as Count

-- |v| is the counting-measure weight of v.
weight-Pr : ∀ {n} (v : Vector n) → weight v ≡ Count.Pr (λ _ → 1) v
weight-Pr {zero} v = refl
weight-Pr {suc n} v with v zero
... | true = cong suc (weight-Pr (tail v))
... | false = weight-Pr (tail v)

weight-cong : ∀ {n} {u v : Vector n} → (∀ i → u i ≡ v i) → weight u ≡ weight v
weight-cong {zero} e = refl
weight-cong {suc n} e = cong₂ _+_ (cong (λ b → if b then 1 else 0) (e zero)) (weight-cong (λ i → e (suc i)))

weight-permute : ∀ {n} (π : Permutation n n) (v : Vector n) → weight (λ i → v (π ⟨$⟩ʳ i)) ≡ weight v
weight-permute {n} π v = trans (weight-Pr {n} (λ i → v (π ⟨$⟩ʳ i))) (trans (sym (Count.E-permute π (λ _ → 1) (λ i → Count.indicator (v i)))) (sym (weight-Pr v)))

-- |A ∧ (v ∘ π)| = |(A ∘ π⁻¹) ∧ v|.
common-permute : ∀ {n} (π : Permutation n n) (A v : Vector n) →
  common A (λ i → v (π ⟨$⟩ʳ i)) ≡ common (λ i → A (π ⟨$⟩ˡ i)) v
common-permute {n} π A v = trans (weight-cong {n} (λ j → cong (λ k → A k ∧ v (π ⟨$⟩ʳ j)) (sym (inverseˡ π))))
  (weight-permute π (λ k → A (π ⟨$⟩ˡ k) ∧ v k))

zeros-permute : ∀ {n} (π : Permutation n n) (v : Vector n) → zeros (λ i → v (π ⟨$⟩ʳ i)) ≡ zeros v
zeros-permute {n} π v = trans (zeros-weight {n} (λ i → v (π ⟨$⟩ʳ i))) (trans (weight-permute π (λ i → Data.Bool.Base.not (v i))) (sym (zeros-weight v)))
  where
  import Data.Bool.Base
  zeros-weight : ∀ {n} (v : Vector n) → zeros v ≡ weight (λ i → Data.Bool.Base.not (v i))
  zeros-weight {zero} v = refl
  zeros-weight {suc n} v with v zero
  ... | true = zeros-weight (tail v)
  ... | false = cong suc (zeros-weight (tail v))

open import Data.Bool.Base using (not)

-- Split a count on a Boolean test.
count-split : ∀ {A : Set} (q p : A → Bool) xs → count p xs ≡ count (λ v → q v ∧ p v) xs + count (λ v → not (q v) ∧ p v) xs
count-split q p [] = refl
count-split q p (x ∷ xs) with q x | p x
... | true | true = cong suc (count-split q p xs)
... | true | false = count-split q p xs
... | false | true = trans (cong suc (count-split q p xs)) (sym (NP.+-suc _ _))
... | false | false = count-split q p xs
