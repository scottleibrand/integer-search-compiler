import PastaLean
import Libraries
import Std.Tactic.Do

open PastaLean
open Libraries
open Std.Do

set_option linter.all false

set_option maxHeartbeats 200000

namespace PastaLean.User.Root

def copying := fun (word : String) ↦ fun (width : Int) ↦
  Id.run
    (do
      let mut result : List String := []
      let mut rest : String := word
      for i in (PastaLean.pyRange (PastaLean.pyLen word) (0 : Int) width) do
        result := PastaLean.pyAppend result (PastaLean.pySlice rest none (some width) none)
        rest := PastaLean.pySlice rest (some width) none none
      return result)

attribute [simp, taste_ingr] copying

def copying'rn := fun (word : String) ↦ fun (width : Int) ↦
  Id.run
    (do
      let mut result : List String := []
      let mut rest : String := word
      for i in (PastaLean.pyRange (PastaLean.pyLen word) (0 : Int) width) do
        result := PastaLean.pyAppend result (PastaLean.pySlice rest none (some width) none)
        rest := PastaLean.pySlice rest (some width) none none
      return result)

def indexed := fun (word : String) ↦ fun (width : Int) ↦
  (PastaLean.pyRange (PastaLean.pyLen word) (0 : Int) width).map fun (i : Int) =>
    PastaLean.pySlice word (some i) (some (i +ₚ width)) none

attribute [simp, taste_ingr] indexed

def indexed'rn := fun (word : String) ↦ fun (width : Int) ↦
  (PastaLean.pyRange (PastaLean.pyLen word) (0 : Int) width).map fun (i : Int) =>
    PastaLean.pySlice word (some i) (some (i +ₚ width)) none

def chunks := fun (word : String) ↦ fun (width : Int) ↦
  if width > (0 : Int) then indexed word width else copying word width

attribute [simp, taste_ingr] chunks

def chunks'rn := fun (word : String) ↦ fun (width : Int) ↦
  if width > (0 : Int) then indexed'rn word width else copying'rn word width

end PastaLean.User.Root

