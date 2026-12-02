/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G000.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS005G000082X : Rat := ((729906436926884815961 : Rat) / 459594294761086445000)
def q11EdgeS005G000082Y : Rat := ((98194780357500000 : Rat) / 91918858952217289)
def q11EdgeS005G000082Xp : Rat := ((-109626539503050000 : Rat) / 91918858952217289)
def q11EdgeS005G000082Yp : Rat := ((7575581299942240819 : Rat) / 18383771790443457800)
theorem q11EdgeS005G000082X_exact : ellXq q11LiteralS005G000082C = q11EdgeS005G000082X := by
  have hBridge1 : q11LiteralS005G000082C = N3.frac (33081141047782711) (91918858952217289) := by simp only [q11LiteralS005G000082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (919188589522172890000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (33081141047782711 : Int) * (919188589522172890000 : Int) = (422876226013806394713 : Int) * 10000 * 91918858952217289 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS005G000082C) = N3.frac (422876226013806394713) (919188589522172890000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (919188589522172890000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 919188589522172890000 + (422876226013806394713 : Int) * 10000) * (459594294761086445000 : Int) = (729906436926884815961 : Int) * 10000 * 919188589522172890000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS005G000082C)) = N3.frac (729906436926884815961) (459594294761086445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS005G000082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS005G000082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS005G000082C = N3.frac (729906436926884815961) (459594294761086445000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS005G000082X = N3.frac (729906436926884815961) (459594294761086445000) := by simp only [q11EdgeS005G000082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (729906436926884815961 : Int) * 459594294761086445000 = (729906436926884815961 : Int) * 459594294761086445000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS005G000082C = q11EdgeS005G000082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS005G000082Y_exact : ellYq q11LiteralS005G000082S = q11EdgeS005G000082Y := by
  have hBridge1 : q11LiteralS005G000082S = N3.frac (85759633500000000) (91918858952217289) := by simp only [q11LiteralS005G000082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (85759633500000000 : Int) * (91918858952217289 : Int) = (98194780357500000 : Int) * 200 * 91918858952217289 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS005G000082S) = N3.frac (98194780357500000) (91918858952217289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS005G000082S = (((229 : Rat) / 200) * q11LiteralS005G000082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS005G000082S = N3.frac (98194780357500000) (91918858952217289) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G000082Y = N3.frac (98194780357500000) (91918858952217289) := by simp only [q11EdgeS005G000082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (98194780357500000 : Int) * 91918858952217289 = (98194780357500000 : Int) * 91918858952217289 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS005G000082S = q11EdgeS005G000082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS005G000082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS005G000082S = q11EdgeS005G000082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS005G000082S = N3.frac (85759633500000000) (91918858952217289) := by simp only [q11LiteralS005G000082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (85759633500000000 : Int) * (91918858952217289 : Int) = (-109626539503050000 : Int) * 10000 * 91918858952217289 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS005G000082S) = N3.frac (-109626539503050000) (91918858952217289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS005G000082Xp = N3.frac (-109626539503050000) (91918858952217289) := by simp only [q11EdgeS005G000082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-109626539503050000 : Int) * 91918858952217289 = (-109626539503050000 : Int) * 91918858952217289 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS005G000082S) = q11EdgeS005G000082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS005G000082Yp_exact : (229 / 200 : Rat) * q11LiteralS005G000082C = q11EdgeS005G000082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS005G000082C = N3.frac (33081141047782711) (91918858952217289) := by simp only [q11LiteralS005G000082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (18383771790443457800 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (33081141047782711 : Int) * (18383771790443457800 : Int) = (7575581299942240819 : Int) * 200 * 91918858952217289 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS005G000082C) = N3.frac (7575581299942240819) (18383771790443457800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G000082Yp = N3.frac (7575581299942240819) (18383771790443457800) := by simp only [q11EdgeS005G000082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (18383771790443457800 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (18383771790443457800 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (7575581299942240819 : Int) * 18383771790443457800 = (7575581299942240819 : Int) * 18383771790443457800 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS005G000082C) = q11EdgeS005G000082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
