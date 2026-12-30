import PastaLean
import Libraries
import Std.Tactic.Do

open PastaLean
open Libraries
open Std.Do

set_option linter.all false

set_option maxHeartbeats 200000

namespace PastaLean.User.Root

def loop := fun (n : Int) ↦
  Id.run
    (do
      let mut sum_of_squares : Int := (0 : Int)
      let mut sum_of_ints : Int := (0 : Int)
      for i in (PastaLean.pyRange (n +ₚ (1 : Int)) (1 : Int)) do
        sum_of_squares := sum_of_squares +ₚ i ^ₚ (2 : Int)
        sum_of_ints := sum_of_ints +ₚ i
      let p'_ret_1 := sum_of_ints ^ₚ (2 : Int) -ₚ sum_of_squares
      return p'_ret_1)

attribute [simp, taste_ingr] loop

def loop'rn := fun (n : Int) ↦
  Id.run
    (do
      let mut sum_of_squares : Int := (0 : Int)
      let mut sum_of_ints : Int := (0 : Int)
      for i in (PastaLean.pyRange (n +ₚ (1 : Int)) (1 : Int)) do
        sum_of_squares := sum_of_squares +ₚ i ^ₚ (2 : Int)
        sum_of_ints := sum_of_ints +ₚ i
      let p'_ret_1 := sum_of_ints ^ₚ (2 : Int) -ₚ sum_of_squares
      return p'_ret_1)

def formula := fun (n : Int) ↦
  let sum_cubes := (PastaLean.pyFloorDiv (n *ₚ (n +ₚ (1 : Int))) (2 : Int) ^ₚ (2 : Int) : Int)
  let sum_squares := (PastaLean.pyFloorDiv (n *ₚ (n +ₚ (1 : Int)) *ₚ ((2 : Int) *ₚ n +ₚ (1 : Int))) (6 : Int) : Int)
  sum_cubes -ₚ sum_squares

attribute [simp, taste_ingr] formula

def formula'rn := fun (n : Int) ↦
  let sum_cubes := (PastaLean.pyFloorDiv (n *ₚ (n +ₚ (1 : Int))) (2 : Int) ^ₚ (2 : Int) : Int)
  let sum_squares := (PastaLean.pyFloorDiv (n *ₚ (n +ₚ (1 : Int)) *ₚ ((2 : Int) *ₚ n +ₚ (1 : Int))) (6 : Int) : Int)
  sum_cubes -ₚ sum_squares

def repaired := fun (n : Int) ↦ if n < (0 : Int) then (0 : Int) else formula n

attribute [simp, taste_ingr] repaired

def repaired'rn := fun (n : Int) ↦ if n < (0 : Int) then (0 : Int) else formula'rn n

def numeric := fun (n : Int) ↦ if n ≥ (100 : Int) then formula n else if n < (0 : Int) then repaired n else loop n

attribute [simp, taste_ingr] numeric

def numeric'rn := fun (n : Int) ↦
  if n ≥ (100 : Int) then formula'rn n else if n < (0 : Int) then repaired'rn n else loop'rn n

end PastaLean.User.Root

