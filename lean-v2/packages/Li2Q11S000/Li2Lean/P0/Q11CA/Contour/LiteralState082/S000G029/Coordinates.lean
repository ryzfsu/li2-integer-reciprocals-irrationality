/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S000G029.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS000G029082X : Rat := ((12031615397522864773009 : Rat) / 5002560602377731205000)
def q11EdgeS000G029082Y : Rat := ((51822880910000000 : Rat) / 1000512120475546241)
def q11EdgeS000G029082Xp : Rat := ((-57856059971400000 : Rat) / 1000512120475546241)
def q11EdgeS000G029082Yp : Rat := ((228882724411099910811 : Rat) / 200102424095109248200)
theorem q11EdgeS000G029082X_exact : ellXq q11LiteralS000G029082C = q11EdgeS000G029082X := by
  have hBridge1 : q11LiteralS000G029082C = N3.frac (999487879524453759) (1000512120475546241) := by simp only [q11LiteralS000G029082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1000512120475546241 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (10005121204755462410000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (999487879524453759 : Int) * (10005121204755462410000 : Int) = (12776453563961092401297 : Int) * 10000 * 1000512120475546241 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS000G029082C) = N3.frac (12776453563961092401297) (10005121204755462410000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (10005121204755462410000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (5002560602377731205000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 10005121204755462410000 + (12776453563961092401297 : Int) * 10000) * (5002560602377731205000 : Int) = (12031615397522864773009 : Int) * 10000 * 10005121204755462410000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS000G029082C)) = N3.frac (12031615397522864773009) (5002560602377731205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS000G029082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS000G029082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS000G029082C = N3.frac (12031615397522864773009) (5002560602377731205000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS000G029082X = N3.frac (12031615397522864773009) (5002560602377731205000) := by simp only [q11EdgeS000G029082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (5002560602377731205000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5002560602377731205000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (12031615397522864773009 : Int) * 5002560602377731205000 = (12031615397522864773009 : Int) * 5002560602377731205000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS000G029082C = q11EdgeS000G029082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS000G029082Y_exact : ellYq q11LiteralS000G029082S = q11EdgeS000G029082Y := by
  have hBridge1 : q11LiteralS000G029082S = N3.frac (45260158000000000) (1000512120475546241) := by simp only [q11LiteralS000G029082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1000512120475546241 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1000512120475546241 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (45260158000000000 : Int) * (1000512120475546241 : Int) = (51822880910000000 : Int) * 200 * 1000512120475546241 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS000G029082S) = N3.frac (51822880910000000) (1000512120475546241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS000G029082S = (((229 : Rat) / 200) * q11LiteralS000G029082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS000G029082S = N3.frac (51822880910000000) (1000512120475546241) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS000G029082Y = N3.frac (51822880910000000) (1000512120475546241) := by simp only [q11EdgeS000G029082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (1000512120475546241 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1000512120475546241 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (51822880910000000 : Int) * 1000512120475546241 = (51822880910000000 : Int) * 1000512120475546241 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS000G029082S = q11EdgeS000G029082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS000G029082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS000G029082S = q11EdgeS000G029082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS000G029082S = N3.frac (45260158000000000) (1000512120475546241) := by simp only [q11LiteralS000G029082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1000512120475546241 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1000512120475546241 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (45260158000000000 : Int) * (1000512120475546241 : Int) = (-57856059971400000 : Int) * 10000 * 1000512120475546241 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS000G029082S) = N3.frac (-57856059971400000) (1000512120475546241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS000G029082Xp = N3.frac (-57856059971400000) (1000512120475546241) := by simp only [q11EdgeS000G029082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1000512120475546241 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1000512120475546241 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-57856059971400000 : Int) * 1000512120475546241 = (-57856059971400000 : Int) * 1000512120475546241 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS000G029082S) = q11EdgeS000G029082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS000G029082Yp_exact : (229 / 200 : Rat) * q11LiteralS000G029082C = q11EdgeS000G029082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS000G029082C = N3.frac (999487879524453759) (1000512120475546241) := by simp only [q11LiteralS000G029082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1000512120475546241 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (200102424095109248200 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (999487879524453759 : Int) * (200102424095109248200 : Int) = (228882724411099910811 : Int) * 200 * 1000512120475546241 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS000G029082C) = N3.frac (228882724411099910811) (200102424095109248200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G029082Yp = N3.frac (228882724411099910811) (200102424095109248200) := by simp only [q11EdgeS000G029082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (200102424095109248200 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (200102424095109248200 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (228882724411099910811 : Int) * 200102424095109248200 = (228882724411099910811 : Int) * 200102424095109248200 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS000G029082C) = q11EdgeS000G029082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
