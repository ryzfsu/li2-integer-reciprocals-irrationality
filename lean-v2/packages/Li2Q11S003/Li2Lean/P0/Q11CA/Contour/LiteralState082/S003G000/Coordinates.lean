/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S003G000.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS003G000082X : Rat := ((12025548332811750012049 : Rat) / 5042953842797936005000)
def q11EdgeS003G000082Y : Rat := ((212251853710000000 : Rat) / 1008590768559587201)
def q11EdgeS003G000082Xp : Rat := ((-236962047683400000 : Rat) / 1008590768559587201)
def q11EdgeS003G000082Yp : Rat := ((227032713999854530971 : Rat) / 201718153711917440200)
theorem q11EdgeS003G000082X_exact : ellXq q11LiteralS003G000082C = q11EdgeS003G000082X := by
  have hBridge1 : q11LiteralS003G000082C = N3.frac (991409231440412799) (1008590768559587201) := by simp only [q11LiteralS003G000082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1008590768559587201 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (10085907685595872010000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (991409231440412799 : Int) * (10085907685595872010000 : Int) = (12673184205502796809617 : Int) * 10000 * 1008590768559587201 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS003G000082C) = N3.frac (12673184205502796809617) (10085907685595872010000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (10085907685595872010000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (5042953842797936005000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 10085907685595872010000 + (12673184205502796809617 : Int) * 10000) * (5042953842797936005000 : Int) = (12025548332811750012049 : Int) * 10000 * 10085907685595872010000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS003G000082C)) = N3.frac (12025548332811750012049) (5042953842797936005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS003G000082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS003G000082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS003G000082C = N3.frac (12025548332811750012049) (5042953842797936005000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS003G000082X = N3.frac (12025548332811750012049) (5042953842797936005000) := by simp only [q11EdgeS003G000082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (5042953842797936005000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5042953842797936005000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (12025548332811750012049 : Int) * 5042953842797936005000 = (12025548332811750012049 : Int) * 5042953842797936005000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS003G000082C = q11EdgeS003G000082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS003G000082Y_exact : ellYq q11LiteralS003G000082S = q11EdgeS003G000082Y := by
  have hBridge1 : q11LiteralS003G000082S = N3.frac (185372798000000000) (1008590768559587201) := by simp only [q11LiteralS003G000082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1008590768559587201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1008590768559587201 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (185372798000000000 : Int) * (1008590768559587201 : Int) = (212251853710000000 : Int) * 200 * 1008590768559587201 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS003G000082S) = N3.frac (212251853710000000) (1008590768559587201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS003G000082S = (((229 : Rat) / 200) * q11LiteralS003G000082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS003G000082S = N3.frac (212251853710000000) (1008590768559587201) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS003G000082Y = N3.frac (212251853710000000) (1008590768559587201) := by simp only [q11EdgeS003G000082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (1008590768559587201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1008590768559587201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (212251853710000000 : Int) * 1008590768559587201 = (212251853710000000 : Int) * 1008590768559587201 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS003G000082S = q11EdgeS003G000082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS003G000082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS003G000082S = q11EdgeS003G000082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS003G000082S = N3.frac (185372798000000000) (1008590768559587201) := by simp only [q11LiteralS003G000082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1008590768559587201 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1008590768559587201 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (185372798000000000 : Int) * (1008590768559587201 : Int) = (-236962047683400000 : Int) * 10000 * 1008590768559587201 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS003G000082S) = N3.frac (-236962047683400000) (1008590768559587201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS003G000082Xp = N3.frac (-236962047683400000) (1008590768559587201) := by simp only [q11EdgeS003G000082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1008590768559587201 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1008590768559587201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-236962047683400000 : Int) * 1008590768559587201 = (-236962047683400000 : Int) * 1008590768559587201 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS003G000082S) = q11EdgeS003G000082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS003G000082Yp_exact : (229 / 200 : Rat) * q11LiteralS003G000082C = q11EdgeS003G000082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS003G000082C = N3.frac (991409231440412799) (1008590768559587201) := by simp only [q11LiteralS003G000082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1008590768559587201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (201718153711917440200 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (991409231440412799 : Int) * (201718153711917440200 : Int) = (227032713999854530971 : Int) * 200 * 1008590768559587201 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS003G000082C) = N3.frac (227032713999854530971) (201718153711917440200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G000082Yp = N3.frac (227032713999854530971) (201718153711917440200) := by simp only [q11EdgeS003G000082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (201718153711917440200 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (201718153711917440200 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (227032713999854530971 : Int) * 201718153711917440200 = (227032713999854530971 : Int) * 201718153711917440200 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS003G000082C) = q11EdgeS003G000082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
