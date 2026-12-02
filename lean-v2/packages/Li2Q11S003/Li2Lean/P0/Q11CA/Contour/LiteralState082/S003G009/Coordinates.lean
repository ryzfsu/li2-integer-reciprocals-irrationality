/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S003G009.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS003G009082X : Rat := ((12024010947766020327121 : Rat) / 5053189428987880645000)
def q11EdgeS003G009082Y : Rat := ((236190890830000000 : Rat) / 1010637885797576129)
def q11EdgeS003G009082Xp : Rat := ((-263688048688200000 : Rat) / 1010637885797576129)
def q11EdgeS003G009082Yp : Rat := ((226563924152355066459 : Rat) / 202127577159515225800)
theorem q11EdgeS003G009082X_exact : ellXq q11LiteralS003G009082C = q11EdgeS003G009082X := by
  have hBridge1 : q11LiteralS003G009082C = N3.frac (989362114202423871) (1010637885797576129) := by simp only [q11LiteralS003G009082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1010637885797576129 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (10106378857975761290000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (989362114202423871 : Int) * (10106378857975761290000 : Int) = (12647015905849584342993 : Int) * 10000 * 1010637885797576129 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS003G009082C) = N3.frac (12647015905849584342993) (10106378857975761290000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (10106378857975761290000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (5053189428987880645000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 10106378857975761290000 + (12647015905849584342993 : Int) * 10000) * (5053189428987880645000 : Int) = (12024010947766020327121 : Int) * 10000 * 10106378857975761290000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS003G009082C)) = N3.frac (12024010947766020327121) (5053189428987880645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS003G009082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS003G009082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS003G009082C = N3.frac (12024010947766020327121) (5053189428987880645000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS003G009082X = N3.frac (12024010947766020327121) (5053189428987880645000) := by simp only [q11EdgeS003G009082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (5053189428987880645000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5053189428987880645000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (12024010947766020327121 : Int) * 5053189428987880645000 = (12024010947766020327121 : Int) * 5053189428987880645000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS003G009082C = q11EdgeS003G009082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS003G009082Y_exact : ellYq q11LiteralS003G009082S = q11EdgeS003G009082Y := by
  have hBridge1 : q11LiteralS003G009082S = N3.frac (206280254000000000) (1010637885797576129) := by simp only [q11LiteralS003G009082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1010637885797576129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1010637885797576129 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (206280254000000000 : Int) * (1010637885797576129 : Int) = (236190890830000000 : Int) * 200 * 1010637885797576129 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS003G009082S) = N3.frac (236190890830000000) (1010637885797576129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS003G009082S = (((229 : Rat) / 200) * q11LiteralS003G009082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS003G009082S = N3.frac (236190890830000000) (1010637885797576129) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS003G009082Y = N3.frac (236190890830000000) (1010637885797576129) := by simp only [q11EdgeS003G009082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (1010637885797576129 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1010637885797576129 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (236190890830000000 : Int) * 1010637885797576129 = (236190890830000000 : Int) * 1010637885797576129 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS003G009082S = q11EdgeS003G009082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS003G009082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS003G009082S = q11EdgeS003G009082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS003G009082S = N3.frac (206280254000000000) (1010637885797576129) := by simp only [q11LiteralS003G009082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1010637885797576129 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1010637885797576129 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (206280254000000000 : Int) * (1010637885797576129 : Int) = (-263688048688200000 : Int) * 10000 * 1010637885797576129 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS003G009082S) = N3.frac (-263688048688200000) (1010637885797576129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS003G009082Xp = N3.frac (-263688048688200000) (1010637885797576129) := by simp only [q11EdgeS003G009082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1010637885797576129 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1010637885797576129 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-263688048688200000 : Int) * 1010637885797576129 = (-263688048688200000 : Int) * 1010637885797576129 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS003G009082S) = q11EdgeS003G009082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS003G009082Yp_exact : (229 / 200 : Rat) * q11LiteralS003G009082C = q11EdgeS003G009082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS003G009082C = N3.frac (989362114202423871) (1010637885797576129) := by simp only [q11LiteralS003G009082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1010637885797576129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (202127577159515225800 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (989362114202423871 : Int) * (202127577159515225800 : Int) = (226563924152355066459 : Int) * 200 * 1010637885797576129 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS003G009082C) = N3.frac (226563924152355066459) (202127577159515225800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G009082Yp = N3.frac (226563924152355066459) (202127577159515225800) := by simp only [q11EdgeS003G009082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (202127577159515225800 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (202127577159515225800 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (226563924152355066459 : Int) * 202127577159515225800 = (226563924152355066459 : Int) * 202127577159515225800 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS003G009082C) = q11EdgeS003G009082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
