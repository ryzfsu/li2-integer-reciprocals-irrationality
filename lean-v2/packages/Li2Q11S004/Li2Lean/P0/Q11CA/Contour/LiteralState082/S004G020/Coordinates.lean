/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S004G020.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS004G020082X : Rat := ((11918199406461748783289 : Rat) / 5757660409708729805000)
def q11EdgeS004G020082Y : Rat := ((891431091510000000 : Rat) / 1151532081941745961)
def q11EdgeS004G020082Xp : Rat := ((-995210798495400000 : Rat) / 1151532081941745961)
def q11EdgeS004G020082Yp : Rat := ((194299153235340174931 : Rat) / 230306416388349192200)
theorem q11EdgeS004G020082X_exact : ellXq q11LiteralS004G020082C = q11EdgeS004G020082X := by
  have hBridge1 : q11LiteralS004G020082C = N3.frac (848467918058254039) (1151532081941745961) := by simp only [q11LiteralS004G020082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1151532081941745961 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (11515320819417459610000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (848467918058254039 : Int) * (11515320819417459610000 : Int) = (10845965396538661380537 : Int) * 10000 * 1151532081941745961 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS004G020082C) = N3.frac (10845965396538661380537) (11515320819417459610000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (11515320819417459610000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (5757660409708729805000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 11515320819417459610000 + (10845965396538661380537 : Int) * 10000) * (5757660409708729805000 : Int) = (11918199406461748783289 : Int) * 10000 * 11515320819417459610000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS004G020082C)) = N3.frac (11918199406461748783289) (5757660409708729805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS004G020082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS004G020082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS004G020082C = N3.frac (11918199406461748783289) (5757660409708729805000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS004G020082X = N3.frac (11918199406461748783289) (5757660409708729805000) := by simp only [q11EdgeS004G020082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (5757660409708729805000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5757660409708729805000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (11918199406461748783289 : Int) * 5757660409708729805000 = (11918199406461748783289 : Int) * 5757660409708729805000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS004G020082C = q11EdgeS004G020082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS004G020082Y_exact : ellYq q11LiteralS004G020082S = q11EdgeS004G020082Y := by
  have hBridge1 : q11LiteralS004G020082S = N3.frac (778542438000000000) (1151532081941745961) := by simp only [q11LiteralS004G020082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1151532081941745961 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1151532081941745961 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (778542438000000000 : Int) * (1151532081941745961 : Int) = (891431091510000000 : Int) * 200 * 1151532081941745961 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS004G020082S) = N3.frac (891431091510000000) (1151532081941745961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS004G020082S = (((229 : Rat) / 200) * q11LiteralS004G020082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS004G020082S = N3.frac (891431091510000000) (1151532081941745961) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS004G020082Y = N3.frac (891431091510000000) (1151532081941745961) := by simp only [q11EdgeS004G020082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (1151532081941745961 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1151532081941745961 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (891431091510000000 : Int) * 1151532081941745961 = (891431091510000000 : Int) * 1151532081941745961 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS004G020082S = q11EdgeS004G020082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS004G020082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS004G020082S = q11EdgeS004G020082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS004G020082S = N3.frac (778542438000000000) (1151532081941745961) := by simp only [q11LiteralS004G020082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1151532081941745961 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1151532081941745961 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (778542438000000000 : Int) * (1151532081941745961 : Int) = (-995210798495400000 : Int) * 10000 * 1151532081941745961 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS004G020082S) = N3.frac (-995210798495400000) (1151532081941745961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS004G020082Xp = N3.frac (-995210798495400000) (1151532081941745961) := by simp only [q11EdgeS004G020082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1151532081941745961 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1151532081941745961 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-995210798495400000 : Int) * 1151532081941745961 = (-995210798495400000 : Int) * 1151532081941745961 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS004G020082S) = q11EdgeS004G020082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS004G020082Yp_exact : (229 / 200 : Rat) * q11LiteralS004G020082C = q11EdgeS004G020082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS004G020082C = N3.frac (848467918058254039) (1151532081941745961) := by simp only [q11LiteralS004G020082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1151532081941745961 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (230306416388349192200 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (848467918058254039 : Int) * (230306416388349192200 : Int) = (194299153235340174931 : Int) * 200 * 1151532081941745961 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS004G020082C) = N3.frac (194299153235340174931) (230306416388349192200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G020082Yp = N3.frac (194299153235340174931) (230306416388349192200) := by simp only [q11EdgeS004G020082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (230306416388349192200 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (230306416388349192200 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (194299153235340174931 : Int) * 230306416388349192200 = (194299153235340174931 : Int) * 230306416388349192200 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS004G020082C) = q11EdgeS004G020082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
