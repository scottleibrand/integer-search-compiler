import PastaLean
import Libraries
import Std.Tactic.Do

open PastaLean
open Libraries
open Std.Do

set_option linter.all false

set_option maxHeartbeats 200000

namespace PastaLean.User.Root

-- @ ensures result >= 0
def delayed := fun (xs : List Int) ↦ fun (ys : List Int) ↦ fun (limit : Int) ↦
  Id.run
    (do
      let mut count : Int := (0 : Int)
      for x in (PastaLean.pyIter xs) do
        -- @ invariant count >= 0
        for y in (PastaLean.pyIter ys) do
          -- @ invariant count >= 0
          if h_1 : limit -ₚ (7 : Int) ≥ y +ₚ x then 
            count := count +ₚ (1 : Int)
      return count)

attribute [simp, taste_ingr] delayed

def delayed'rn := fun (xs : List Int) ↦ fun (ys : List Int) ↦ fun (limit : Int) ↦
  Id.run
    (do
      let mut count : Int := (0 : Int)
      for x in (PastaLean.pyIter xs) do
        -- @ invariant count >= 0
        for y in (PastaLean.pyIter ys) do
          -- @ invariant count >= 0
          if h_1 : limit -ₚ (7 : Int) ≥ y +ₚ x then 
            count := count +ₚ (1 : Int)
      return count)

def optimized := fun (xs : List Int) ↦ fun (ys : List Int) ↦ fun (limit : Int) ↦
  Id.run
    (do
      if h_1 : PastaLean.pyLen xs = (0 : Int) then 
        return (0 : Int)
      let mut first : Int := xs⦋(0 : Int)⦌
      let mut uniform : Bool := Bool.true
      for x in (PastaLean.pyIter xs) do
        if h_2 : x ≠ first then 
          uniform := Bool.false
      if h_2 : PastaLean.pyTruthy uniform then 
        let mut count : Int := (0 : Int)
        for y in (PastaLean.pyIter ys) do
          if h_3 : limit -ₚ (7 : Int) ≥ y +ₚ first then 
            count := count +ₚ (1 : Int)
        let p'_ret_1 := count *ₚ PastaLean.pyLen xs
        return p'_ret_1
      let p'_ret_1 := delayed xs ys limit
      return p'_ret_1)

attribute [simp, taste_ingr] optimized

def optimized'rn := fun (xs : List Int) ↦ fun (ys : List Int) ↦ fun (limit : Int) ↦
  Id.run
    (do
      if h_1 : PastaLean.pyLen xs == (0 : Int) then 
        return (0 : Int)
      let mut first : Int := xs⦋(0 : Int)⦌
      let mut uniform : Bool := Bool.true
      for x in (PastaLean.pyIter xs) do
        if h_2 : x != first then 
          uniform := Bool.false
      if h_2 : PastaLean.pyTruthy uniform then 
        let mut count : Int := (0 : Int)
        for y in (PastaLean.pyIter ys) do
          if h_3 : limit -ₚ (7 : Int) ≥ y +ₚ first then 
            count := count +ₚ (1 : Int)
        let p'_ret_1 := count *ₚ PastaLean.pyLen xs
        return p'_ret_1
      let p'_ret_1 := delayed'rn xs ys limit
      return p'_ret_1)

def dispatch := fun (xs : List Int) ↦ fun (ys : List Int) ↦ fun (limit : Int) ↦
  if PastaLean.pyLen ys < (8 : Int) then delayed xs ys limit
  else
    if PastaLean.pyLen xs = (0 : Int) then delayed xs ys limit
    else if xs⦋(0 : Int)⦌ ≠ xs⦋(-1 : Int)⦌ then delayed xs ys limit else optimized xs ys limit

attribute [simp, taste_ingr] dispatch

def dispatch'rn := fun (xs : List Int) ↦ fun (ys : List Int) ↦ fun (limit : Int) ↦
  if PastaLean.pyLen ys < (8 : Int) then delayed'rn xs ys limit
  else
    if PastaLean.pyLen xs == (0 : Int) then delayed'rn xs ys limit
    else if xs⦋(0 : Int)⦌ != xs⦋(-1 : Int)⦌ then delayed'rn xs ys limit else optimized'rn xs ys limit

def routed := fun (xs : List Int) ↦ fun (ys : List Int) ↦ fun (limit : Int) ↦
  if PastaLean.pyLen xs < (2 : Int) then delayed xs ys limit
  else if PastaLean.pyLen ys ≥ (64 : Int) then optimized xs ys limit else dispatch xs ys limit

attribute [simp, taste_ingr] routed

def routed'rn := fun (xs : List Int) ↦ fun (ys : List Int) ↦ fun (limit : Int) ↦
  if PastaLean.pyLen xs < (2 : Int) then delayed'rn xs ys limit
  else if PastaLean.pyLen ys ≥ (64 : Int) then optimized'rn xs ys limit else dispatch'rn xs ys limit

end PastaLean.User.Root

