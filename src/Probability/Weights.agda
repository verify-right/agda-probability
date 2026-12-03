{-# OPTIONS --safe --without-K #-}
-- Finite weighted outcomes over a commutative semiring. A weight vector
-- w : Fin n → R is a finite measure; with nonnegative rational weights of
-- total 1 it is a probability distribution, and with natural-number
-- weights it counts outcomes.
--
-- Markov kernels are matrices K : Matrix n m, with K i j the weight of
-- moving from i to j. Bind is the row-vector–matrix product and the
-- expectation of f is the product of a row and a column, so the monad
-- laws and E-bind are the identity and associativity laws of Matrix.Base.
open import Algebra.Bundles using (CommutativeSemiring)
module Probability.Weights {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Fin.Permutation using (Permutation; _⟨$⟩ʳ_; _⟨$⟩ˡ_; inverseʳ)
open import Relation.Binary.PropositionalEquality as E using (_≡_)
open import Data.Fin.Properties using (_≟_)
open import Relation.Nullary.Decidable using (does; yes; no)
open import Matrix.Base semiring public
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (sum-permute)
open import Relation.Binary.Reasoning.Setoid setoid

Weights : ℕ → Set c
Weights n = Fin n → Carrier

row : ∀ {n} → Weights n → Matrix 1 n
row w _ = w

col : ∀ {n} → (Fin n → Carrier) → Matrix n 1
col f i _ = f i

-- E_w[f] = Σᵢ wᵢ·f(i).
E : ∀ {n} → Weights n → (Fin n → Carrier) → Carrier
E w f = (row w · col f) zero zero

-- Total mass.
total : ∀ {n} → Weights n → Carrier
total w = E w (λ _ → 1#)

-- (w >>= K)ⱼ = Σᵢ wᵢ·Kᵢⱼ.
infixl 1 _>>=_
_>>=_ : ∀ {n m} → Weights n → Matrix n m → Weights m
(w >>= K) = (row w · K) zero

-- (K ▷ f)ᵢ = E_{Kᵢ}[f].
infixr 9 _▷_
_▷_ : ∀ {n m} → Matrix n m → (Fin m → Carrier) → Fin n → Carrier
(K ▷ f) i = (K · col f) i zero

-- The point mass at i, and the deterministic kernel of a function.
pure : ∀ {n} → Fin n → Weights n
pure i = I i

deterministic : ∀ {n m} → (Fin n → Fin m) → Matrix n m
deterministic f i = I (f i)

map : ∀ {n m} → (Fin n → Fin m) → Weights n → Weights m
map f w = w >>= deterministic f

-- Pointwise equality of weight vectors.
infix 4 _≈ʷ_
_≈ʷ_ : ∀ {n} → Weights n → Weights n → Set ℓ
w ≈ʷ v = ∀ i → w i ≈ v i

------------------------------------------------------------------------
-- Expectation laws.

E-cong : ∀ {n} {w v : Weights n} {f g} → w ≈ʷ v → (∀ i → f i ≈ g i) → E w f ≈ E v g
E-cong {n} e h = sum-cong-≋ {n} (λ i → *-cong (e i) (h i))

E-bind : ∀ {n m} (w : Weights n) (K : Matrix n m) f → E (w >>= K) f ≈ E w (K ▷ f)
E-bind w K f = ·-assoc (row w) K (col f) zero zero

E-pure : ∀ {n} (i : Fin n) f → E (pure i) f ≈ f i
E-pure i f = delta-left i f

▷-deterministic : ∀ {n m} (f : Fin n → Fin m) g i → (deterministic f ▷ g) i ≈ g (f i)
▷-deterministic f g i = E-pure (f i) g

E-map : ∀ {n m} (f : Fin n → Fin m) (w : Weights n) g → E (map f w) g ≈ E w (λ i → g (f i))
E-map {n} f w g = trans (E-bind w (deterministic f) g) (E-cong {n} (λ i → refl) (▷-deterministic f g))

-- Expectations determine weights: E_w[δⱼ] = wⱼ.
E-point : ∀ {n} (w : Weights n) j → E w (λ i → I i j) ≈ w j
E-point w j = delta-right j w

extensional : ∀ {n} {w v : Weights n} → (∀ f → E w f ≈ E v f) → w ≈ʷ v
extensional {w = w} {v} h j = trans (sym (E-point w j)) (trans (h _) (E-point v j))

------------------------------------------------------------------------
-- Monad laws, up to pointwise equality.

bind-pure : ∀ {n m} (i : Fin n) (K : Matrix n m) → (pure i >>= K) ≈ʷ K i
bind-pure i K j = ·-identityˡ K i j

bind-unit : ∀ {n} (w : Weights n) → (w >>= I) ≈ʷ w
bind-unit w j = ·-identityʳ (row w) zero j

bind-assoc : ∀ {n k m} (w : Weights n) (K : Matrix n k) (L : Matrix k m) → ((w >>= K) >>= L) ≈ʷ (w >>= (K · L))
bind-assoc w K L j = ·-assoc (row w) K L zero j

map-∘ : ∀ {n k m} (f : Fin n → Fin k) (g : Fin k → Fin m) (w : Weights n) → map g (map f w) ≈ʷ map (λ i → g (f i)) w
map-∘ f g w j = trans (bind-assoc w (deterministic f) (deterministic g) j)
  (sum-cong-≋ (λ i → *-cong refl (·-identityˡ (deterministic g) (f i) j)))

------------------------------------------------------------------------
-- Linearity.

E-+ : ∀ {n} (w : Weights n) f g → E w (λ i → f i + g i) ≈ E w f + E w g
E-+ {n} w f g = trans (sum-cong-≋ {n} (λ i → distribˡ (w i) (f i) (g i))) (∑-distrib-+ {n} _ _)
  where open import Algebra.Properties.Semiring.Sum semiring using (∑-distrib-+)

E-scale : ∀ {n} (w : Weights n) a f → E w (λ i → a * f i) ≈ a * E w f
E-scale {n} w a f = trans (sum-cong-≋ {n} (λ i → trans (sym (*-assoc _ _ _)) (trans (*-cong (*-comm _ _) refl) (*-assoc _ _ _))))
  (sym (*-distribˡ-sum {n} a _))

-- Scaling the weights.
E-weights : ∀ {n} (w : Weights n) a f → E (λ i → a * w i) f ≈ a * E w f
E-weights {n} w a f = trans (sum-cong-≋ {n} (λ i → *-assoc _ _ _)) (sym (*-distribˡ-sum {n} a _))

------------------------------------------------------------------------
-- Invariance under bijections.

-- Relabelling outcomes and observations by a permutation.
E-permute : ∀ {n} (π : Permutation n n) (w : Weights n) f →
  E w f ≈ E (λ i → w (π ⟨$⟩ʳ i)) (λ i → f (π ⟨$⟩ʳ i))
E-permute π w f = sum-permute (λ i → w i * f i) π

------------------------------------------------------------------------
-- Events.

indicator : Bool → Carrier
indicator true = 1#
indicator false = 0#

-- The weight of an event.
Pr : ∀ {n} → Weights n → (Fin n → Bool) → Carrier
Pr w event = E w (λ i → indicator (event i))

-- The identity matrix decides equality: I i j = [i = j].
I-decide : ∀ {n} (i j : Fin n) → I i j ≡ indicator (does (i ≟ j))
I-decide zero zero = E.refl
I-decide zero (suc j) = E.refl
I-decide (suc i) zero = E.refl
I-decide (suc i) (suc j) with i ≟ j | I-decide i j
... | yes _ | e = e
... | no _ | e = e

Pr-map : ∀ {n m} (f : Fin n → Fin m) (w : Weights n) event → Pr (map f w) event ≈ Pr w (λ i → event (f i))
Pr-map f w event = E-map f w (λ j → indicator (event j))

------------------------------------------------------------------------
-- Joint weights on Fin n × Fin m, as matrices.

-- Independent product.
infixr 7 _⊗_
_⊗_ : ∀ {n m} → Weights n → Weights m → Matrix n m
(w ⊗ v) i j = w i * v j

-- Sequential sampling: i from w, then j from the kernel row K i. Its second
-- marginal is w >>= K; with a constant kernel it is w ⊗ v.
infixr 7 _⋉_
_⋉_ : ∀ {n m} → Weights n → Matrix n m → Matrix n m
(w ⋉ K) i j = w i * K i j

-- Marginals.
first : ∀ {n m} → Matrix n m → Weights n
first C i = sum (λ j → C i j)

second : ∀ {n m} → Matrix n m → Weights m
second C j = sum (λ i → C i j)

E₂ : ∀ {n m} → Matrix n m → (Fin n → Fin m → Carrier) → Carrier
E₂ C f = sum (λ i → sum (λ j → C i j * f i j))

-- E_{w⊗v}[f] = E_w[i ↦ E_v[f i]].
E₂-⊗ : ∀ {n m} (w : Weights n) (v : Weights m) f → E₂ (w ⊗ v) f ≈ E w (λ i → E v (f i))
E₂-⊗ {n} {m} w v f = sum-cong-≋ {n} (λ i → trans (sum-cong-≋ {m} (λ j → *-assoc _ _ _)) (sym (*-distribˡ-sum {m} (w i) _)))

first-⊗ : ∀ {n m} (w : Weights n) (v : Weights m) i → first (w ⊗ v) i ≈ w i * total v
first-⊗ {m = m} w v i = trans (sym (*-distribˡ-sum {m} (w i) v)) (*-cong refl (sum-cong-≋ {m} (λ j → sym (*-identityʳ _))))
