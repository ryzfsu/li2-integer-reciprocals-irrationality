/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S001G012.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS001G012082X : Rat := ((12030780987892386007721 : Rat) / 5008115926149227645000)
def q11EdgeS001G012082Y : Rat := ((92261290170000000 : Rat) / 1001623185229845529)
def q11EdgeS001G012082Xp : Rat := ((-103002277051800000 : Rat) / 1001623185229845529)
def q11EdgeS001G012082Yp : Rat := ((228628290582365373859 : Rat) / 200324637045969105800)
theorem q11EdgeS001G012082X_exact : ellXq q11LiteralS001G012082C = q11EdgeS001G012082X := by
  have hBridge1 : q11LiteralS001G012082C = N3.frac (998376814770154471) (1001623185229845529) := by simp only [q11LiteralS001G012082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1001623185229845529 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (10016231852298455290000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (998376814770154471 : Int) * (10016231852298455290000 : Int) = (12762250823206884602793 : Int) * 10000 * 1001623185229845529 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS001G012082C) = N3.frac (12762250823206884602793) (10016231852298455290000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (10016231852298455290000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (5008115926149227645000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 10016231852298455290000 + (12762250823206884602793 : Int) * 10000) * (5008115926149227645000 : Int) = (12030780987892386007721 : Int) * 10000 * 10016231852298455290000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS001G012082C)) = N3.frac (12030780987892386007721) (5008115926149227645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS001G012082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS001G012082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS001G012082C = N3.frac (12030780987892386007721) (5008115926149227645000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS001G012082X = N3.frac (12030780987892386007721) (5008115926149227645000) := by simp only [q11EdgeS001G012082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (5008115926149227645000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5008115926149227645000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (12030780987892386007721 : Int) * 5008115926149227645000 = (12030780987892386007721 : Int) * 5008115926149227645000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS001G012082C = q11EdgeS001G012082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS001G012082Y_exact : ellYq q11LiteralS001G012082S = q11EdgeS001G012082Y := by
  have hBridge1 : q11LiteralS001G012082S = N3.frac (80577546000000000) (1001623185229845529) := by simp only [q11LiteralS001G012082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1001623185229845529 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1001623185229845529 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (80577546000000000 : Int) * (1001623185229845529 : Int) = (92261290170000000 : Int) * 200 * 1001623185229845529 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS001G012082S) = N3.frac (92261290170000000) (1001623185229845529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS001G012082S = (((229 : Rat) / 200) * q11LiteralS001G012082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS001G012082S = N3.frac (92261290170000000) (1001623185229845529) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS001G012082Y = N3.frac (92261290170000000) (1001623185229845529) := by simp only [q11EdgeS001G012082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (1001623185229845529 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1001623185229845529 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (92261290170000000 : Int) * 1001623185229845529 = (92261290170000000 : Int) * 1001623185229845529 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS001G012082S = q11EdgeS001G012082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS001G012082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS001G012082S = q11EdgeS001G012082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS001G012082S = N3.frac (80577546000000000) (1001623185229845529) := by simp only [q11LiteralS001G012082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1001623185229845529 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1001623185229845529 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (80577546000000000 : Int) * (1001623185229845529 : Int) = (-103002277051800000 : Int) * 10000 * 1001623185229845529 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS001G012082S) = N3.frac (-103002277051800000) (1001623185229845529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS001G012082Xp = N3.frac (-103002277051800000) (1001623185229845529) := by simp only [q11EdgeS001G012082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1001623185229845529 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1001623185229845529 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-103002277051800000 : Int) * 1001623185229845529 = (-103002277051800000 : Int) * 1001623185229845529 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS001G012082S) = q11EdgeS001G012082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS001G012082Yp_exact : (229 / 200 : Rat) * q11LiteralS001G012082C = q11EdgeS001G012082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS001G012082C = N3.frac (998376814770154471) (1001623185229845529) := by simp only [q11LiteralS001G012082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1001623185229845529 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (200324637045969105800 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (998376814770154471 : Int) * (200324637045969105800 : Int) = (228628290582365373859 : Int) * 200 * 1001623185229845529 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS001G012082C) = N3.frac (228628290582365373859) (200324637045969105800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G012082Yp = N3.frac (228628290582365373859) (200324637045969105800) := by simp only [q11EdgeS001G012082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (200324637045969105800 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (200324637045969105800 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (228628290582365373859 : Int) * 200324637045969105800 = (228628290582365373859 : Int) * 200324637045969105800 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS001G012082C) = q11EdgeS001G012082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
