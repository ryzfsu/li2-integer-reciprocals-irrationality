/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S004G012.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS004G012082X : Rat := ((11948340987438316809121 : Rat) / 5556984104937970645000)
def q11EdgeS004G012082Y : Rat := ((764314116670000000 : Rat) / 1111396820987594129)
def q11EdgeS004G012082Xp : Rat := ((-853294965361800000 : Rat) / 1111396820987594129)
def q11EdgeS004G012082Yp : Rat := ((203490127993840944459 : Rat) / 222279364197518825800)
theorem q11EdgeS004G012082X_exact : ellXq q11LiteralS004G012082C = q11EdgeS004G012082X := by
  have hBridge1 : q11LiteralS004G012082C = N3.frac (888603179012405871) (1111396820987594129) := by simp only [q11LiteralS004G012082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1111396820987594129 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (11113968209875941290000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (888603179012405871 : Int) * (11113968209875941290000 : Int) = (11359014437315584248993 : Int) * 10000 * 1111396820987594129 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS004G012082C) = N3.frac (11359014437315584248993) (11113968209875941290000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (11113968209875941290000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (5556984104937970645000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 11113968209875941290000 + (11359014437315584248993 : Int) * 10000) * (5556984104937970645000 : Int) = (11948340987438316809121 : Int) * 10000 * 11113968209875941290000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS004G012082C)) = N3.frac (11948340987438316809121) (5556984104937970645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS004G012082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS004G012082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS004G012082C = N3.frac (11948340987438316809121) (5556984104937970645000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS004G012082X = N3.frac (11948340987438316809121) (5556984104937970645000) := by simp only [q11EdgeS004G012082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (5556984104937970645000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5556984104937970645000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (11948340987438316809121 : Int) * 5556984104937970645000 = (11948340987438316809121 : Int) * 5556984104937970645000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS004G012082C = q11EdgeS004G012082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS004G012082Y_exact : ellYq q11LiteralS004G012082S = q11EdgeS004G012082Y := by
  have hBridge1 : q11LiteralS004G012082S = N3.frac (667523246000000000) (1111396820987594129) := by simp only [q11LiteralS004G012082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1111396820987594129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1111396820987594129 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (667523246000000000 : Int) * (1111396820987594129 : Int) = (764314116670000000 : Int) * 200 * 1111396820987594129 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS004G012082S) = N3.frac (764314116670000000) (1111396820987594129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS004G012082S = (((229 : Rat) / 200) * q11LiteralS004G012082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS004G012082S = N3.frac (764314116670000000) (1111396820987594129) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS004G012082Y = N3.frac (764314116670000000) (1111396820987594129) := by simp only [q11EdgeS004G012082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (1111396820987594129 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1111396820987594129 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (764314116670000000 : Int) * 1111396820987594129 = (764314116670000000 : Int) * 1111396820987594129 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS004G012082S = q11EdgeS004G012082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS004G012082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS004G012082S = q11EdgeS004G012082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS004G012082S = N3.frac (667523246000000000) (1111396820987594129) := by simp only [q11LiteralS004G012082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1111396820987594129 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1111396820987594129 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (667523246000000000 : Int) * (1111396820987594129 : Int) = (-853294965361800000 : Int) * 10000 * 1111396820987594129 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS004G012082S) = N3.frac (-853294965361800000) (1111396820987594129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS004G012082Xp = N3.frac (-853294965361800000) (1111396820987594129) := by simp only [q11EdgeS004G012082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1111396820987594129 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1111396820987594129 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-853294965361800000 : Int) * 1111396820987594129 = (-853294965361800000 : Int) * 1111396820987594129 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS004G012082S) = q11EdgeS004G012082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS004G012082Yp_exact : (229 / 200 : Rat) * q11LiteralS004G012082C = q11EdgeS004G012082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS004G012082C = N3.frac (888603179012405871) (1111396820987594129) := by simp only [q11LiteralS004G012082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1111396820987594129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (222279364197518825800 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (888603179012405871 : Int) * (222279364197518825800 : Int) = (203490127993840944459 : Int) * 200 * 1111396820987594129 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS004G012082C) = N3.frac (203490127993840944459) (222279364197518825800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G012082Yp = N3.frac (203490127993840944459) (222279364197518825800) := by simp only [q11EdgeS004G012082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (222279364197518825800 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (222279364197518825800 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (203490127993840944459 : Int) * 222279364197518825800 = (203490127993840944459 : Int) * 222279364197518825800 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS004G012082C) = q11EdgeS004G012082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
