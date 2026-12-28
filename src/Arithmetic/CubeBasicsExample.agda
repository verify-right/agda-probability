{-# OPTIONS --safe --without-K #-}
module Arithmetic.CubeBasicsExample where

open import Data.Fin.Base using (zero; suc)
open import Data.Bool.Base using (true; false)
open import Data.Vec.Base using (_∷_; [])
open import Data.Product.Base using (_,_)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.CubeBasics

-- (0,0) ⊕ 1 = (1,0)
_ : flip zero (false ∷ false ∷ []) ≡ true ∷ false ∷ []
_ = refl

_ : hamming (false ∷ false ∷ []) (true ∷ true ∷ []) ≡ 2
_ = refl

_ : Adj (false ∷ false ∷ []) (false ∷ true ∷ [])
_ = suc zero , refl

-- (0,0) and (1,1) are not adjacent.
_ : Adj-dec (false ∷ false ∷ []) (true ∷ true ∷ []) ≡ Adj-dec (false ∷ false ∷ []) (true ∷ true ∷ [])
_ = refl

_ : hamming-flip zero (false ∷ []) ≡ hamming-flip zero (false ∷ [])
_ = refl
