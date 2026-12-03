/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S001G028.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS001G028082X : Rat := ((12029923171461034079081 : Rat) / 5013827087476470845000)
def q11EdgeS001G028082Y : Rat := ((120424772730000000 : Rat) / 1002765417495294169)
def q11EdgeS001G028082Xp : Rat := ((-134444530114200000 : Rat) / 1002765417495294169)
def q11EdgeS001G028082Yp : Rat := ((228366719393577635299 : Rat) / 200553083499058833800)
theorem q11EdgeS001G028082X_exact : ellXq q11LiteralS001G028082C = q11EdgeS001G028082X := by
  have hBridge1 : q11LiteralS001G028082C = N3.frac (997234582504705831) (1002765417495294169) := by simp only [q11LiteralS001G028082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1002765417495294169 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (10027654174952941690000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (997234582504705831 : Int) * (10027654174952941690000 : Int) = (12747649668157654637673 : Int) * 10000 * 1002765417495294169 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS001G028082C) = N3.frac (12747649668157654637673) (10027654174952941690000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (10027654174952941690000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (5013827087476470845000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 10027654174952941690000 + (12747649668157654637673 : Int) * 10000) * (5013827087476470845000 : Int) = (12029923171461034079081 : Int) * 10000 * 10027654174952941690000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS001G028082C)) = N3.frac (12029923171461034079081) (5013827087476470845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS001G028082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS001G028082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS001G028082C = N3.frac (12029923171461034079081) (5013827087476470845000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS001G028082X = N3.frac (12029923171461034079081) (5013827087476470845000) := by simp only [q11EdgeS001G028082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (5013827087476470845000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5013827087476470845000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (12029923171461034079081 : Int) * 5013827087476470845000 = (12029923171461034079081 : Int) * 5013827087476470845000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS001G028082C = q11EdgeS001G028082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS001G028082Y_exact : ellYq q11LiteralS001G028082S = q11EdgeS001G028082Y := by
  have hBridge1 : q11LiteralS001G028082S = N3.frac (105174474000000000) (1002765417495294169) := by simp only [q11LiteralS001G028082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1002765417495294169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1002765417495294169 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (105174474000000000 : Int) * (1002765417495294169 : Int) = (120424772730000000 : Int) * 200 * 1002765417495294169 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS001G028082S) = N3.frac (120424772730000000) (1002765417495294169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS001G028082S = (((229 : Rat) / 200) * q11LiteralS001G028082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS001G028082S = N3.frac (120424772730000000) (1002765417495294169) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS001G028082Y = N3.frac (120424772730000000) (1002765417495294169) := by simp only [q11EdgeS001G028082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (1002765417495294169 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1002765417495294169 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (120424772730000000 : Int) * 1002765417495294169 = (120424772730000000 : Int) * 1002765417495294169 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS001G028082S = q11EdgeS001G028082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS001G028082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS001G028082S = q11EdgeS001G028082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS001G028082S = N3.frac (105174474000000000) (1002765417495294169) := by simp only [q11LiteralS001G028082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1002765417495294169 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1002765417495294169 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (105174474000000000 : Int) * (1002765417495294169 : Int) = (-134444530114200000 : Int) * 10000 * 1002765417495294169 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS001G028082S) = N3.frac (-134444530114200000) (1002765417495294169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS001G028082Xp = N3.frac (-134444530114200000) (1002765417495294169) := by simp only [q11EdgeS001G028082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1002765417495294169 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1002765417495294169 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-134444530114200000 : Int) * 1002765417495294169 = (-134444530114200000 : Int) * 1002765417495294169 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS001G028082S) = q11EdgeS001G028082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS001G028082Yp_exact : (229 / 200 : Rat) * q11LiteralS001G028082C = q11EdgeS001G028082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS001G028082C = N3.frac (997234582504705831) (1002765417495294169) := by simp only [q11LiteralS001G028082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1002765417495294169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (200553083499058833800 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (997234582504705831 : Int) * (200553083499058833800 : Int) = (228366719393577635299 : Int) * 200 * 1002765417495294169 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS001G028082C) = N3.frac (228366719393577635299) (200553083499058833800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G028082Yp = N3.frac (228366719393577635299) (200553083499058833800) := by simp only [q11EdgeS001G028082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (200553083499058833800 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (200553083499058833800 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (228366719393577635299 : Int) * 200553083499058833800 = (228366719393577635299 : Int) * 200553083499058833800 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS001G028082C) = q11EdgeS001G028082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
