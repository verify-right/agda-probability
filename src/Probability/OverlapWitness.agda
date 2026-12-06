{-# OPTIONS --safe --without-K #-}
-- Choose j positions inside a binary support and k outside it.
module Probability.OverlapWitness where

open import Probability.FixedWeight using (Vector; weight; zeros; common; cons; tail)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_; z≤n; s≤s)
import Data.Nat.Properties as N
import Data.Fin.Base as F
open import Data.Bool.Base using (true; false)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; trans; sym)

select : ∀ {n} (u : Vector n) j k → j ≤ weight u → k ≤ zeros u →
  Σ (Vector n) (λ a → weight a ≡ j + k × common u a ≡ j)
select {zero} u zero zero _ _ = (λ ()) , refl , refl
select {suc n} u j k jw kz with u F.zero | j | k
... | true | zero | k = cons false a , aw , ac
  where
  result = select (tail u) zero k z≤n kz
  a = Data.Product.Base.proj₁ result
  aw = Data.Product.Base.proj₁ (Data.Product.Base.proj₂ result)
  ac = Data.Product.Base.proj₂ (Data.Product.Base.proj₂ result)
... | true | suc j | k = cons true a , cong suc aw , cong suc ac
  where
  result = select (tail u) j k (N.≤-pred jw) kz
  a = Data.Product.Base.proj₁ result
  aw = Data.Product.Base.proj₁ (Data.Product.Base.proj₂ result)
  ac = Data.Product.Base.proj₂ (Data.Product.Base.proj₂ result)
... | false | j | zero = cons false a , aw , ac
  where
  result = select (tail u) j zero jw z≤n
  a = Data.Product.Base.proj₁ result
  aw = Data.Product.Base.proj₁ (Data.Product.Base.proj₂ result)
  ac = Data.Product.Base.proj₂ (Data.Product.Base.proj₂ result)
... | false | j | suc k = cons true a , trans (cong suc aw) (sym (N.+-suc j k)) , ac
  where
  result = select (tail u) j k jw (N.≤-pred kz)
  a = Data.Product.Base.proj₁ result
  aw = Data.Product.Base.proj₁ (Data.Product.Base.proj₂ result)
  ac = Data.Product.Base.proj₂ (Data.Product.Base.proj₂ result)
