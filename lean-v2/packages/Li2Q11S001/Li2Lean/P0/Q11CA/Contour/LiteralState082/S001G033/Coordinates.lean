/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S001G033.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS001G033082X : Rat := ((12029608252774466888329 : Rat) / 5015923749837104605000)
def q11EdgeS001G033082Y : Rat := ((129232918810000000 : Rat) / 1003184749967420921)
def q11EdgeS001G033082Xp : Rat := ((-144278113637400000 : Rat) / 1003184749967420921)
def q11EdgeS001G033082Yp : Rat := ((228270692257460609091 : Rat) / 200636949993484184200)
theorem q11EdgeS001G033082X_exact : ellXq q11LiteralS001G033082C = q11EdgeS001G033082X := by
  have hBridge1 : q11LiteralS001G033082C = N3.frac (996815250032579079) (1003184749967420921) := by simp only [q11LiteralS001G033082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1003184749967420921 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (10031847499674209210000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (996815250032579079 : Int) * (10031847499674209210000 : Int) = (12742289341166458366857 : Int) * 10000 * 1003184749967420921 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS001G033082C) = N3.frac (12742289341166458366857) (10031847499674209210000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (10031847499674209210000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (5015923749837104605000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 10031847499674209210000 + (12742289341166458366857 : Int) * 10000) * (5015923749837104605000 : Int) = (12029608252774466888329 : Int) * 10000 * 10031847499674209210000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS001G033082C)) = N3.frac (12029608252774466888329) (5015923749837104605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS001G033082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS001G033082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS001G033082C = N3.frac (12029608252774466888329) (5015923749837104605000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS001G033082X = N3.frac (12029608252774466888329) (5015923749837104605000) := by simp only [q11EdgeS001G033082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (5015923749837104605000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5015923749837104605000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (12029608252774466888329 : Int) * 5015923749837104605000 = (12029608252774466888329 : Int) * 5015923749837104605000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS001G033082C = q11EdgeS001G033082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS001G033082Y_exact : ellYq q11LiteralS001G033082S = q11EdgeS001G033082Y := by
  have hBridge1 : q11LiteralS001G033082S = N3.frac (112867178000000000) (1003184749967420921) := by simp only [q11LiteralS001G033082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1003184749967420921 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1003184749967420921 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (112867178000000000 : Int) * (1003184749967420921 : Int) = (129232918810000000 : Int) * 200 * 1003184749967420921 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS001G033082S) = N3.frac (129232918810000000) (1003184749967420921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS001G033082S = (((229 : Rat) / 200) * q11LiteralS001G033082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS001G033082S = N3.frac (129232918810000000) (1003184749967420921) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS001G033082Y = N3.frac (129232918810000000) (1003184749967420921) := by simp only [q11EdgeS001G033082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (1003184749967420921 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1003184749967420921 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (129232918810000000 : Int) * 1003184749967420921 = (129232918810000000 : Int) * 1003184749967420921 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS001G033082S = q11EdgeS001G033082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS001G033082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS001G033082S = q11EdgeS001G033082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS001G033082S = N3.frac (112867178000000000) (1003184749967420921) := by simp only [q11LiteralS001G033082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1003184749967420921 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1003184749967420921 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (112867178000000000 : Int) * (1003184749967420921 : Int) = (-144278113637400000 : Int) * 10000 * 1003184749967420921 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS001G033082S) = N3.frac (-144278113637400000) (1003184749967420921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS001G033082Xp = N3.frac (-144278113637400000) (1003184749967420921) := by simp only [q11EdgeS001G033082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1003184749967420921 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1003184749967420921 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-144278113637400000 : Int) * 1003184749967420921 = (-144278113637400000 : Int) * 1003184749967420921 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS001G033082S) = q11EdgeS001G033082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS001G033082Yp_exact : (229 / 200 : Rat) * q11LiteralS001G033082C = q11EdgeS001G033082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS001G033082C = N3.frac (996815250032579079) (1003184749967420921) := by simp only [q11LiteralS001G033082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1003184749967420921 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (200636949993484184200 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (996815250032579079 : Int) * (200636949993484184200 : Int) = (228270692257460609091 : Int) * 200 * 1003184749967420921 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS001G033082C) = N3.frac (228270692257460609091) (200636949993484184200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G033082Yp = N3.frac (228270692257460609091) (200636949993484184200) := by simp only [q11EdgeS001G033082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (200636949993484184200 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (200636949993484184200 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (228270692257460609091 : Int) * 200636949993484184200 = (228270692257460609091 : Int) * 200636949993484184200 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS001G033082C) = q11EdgeS001G033082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
