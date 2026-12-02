/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S002G007.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS002G007082X : Rat := ((3007151833117309471849 : Rat) / 1255646916662387005000)
def q11EdgeS002G007082Y : Rat := ((38479212355000000 : Rat) / 251129383332477401)
def q11EdgeS002G007082Xp : Rat := ((-42958932011700000 : Rat) / 251129383332477401)
def q11EdgeS002G007082Yp : Rat := ((56991371216862675171 : Rat) / 50225876666495480200)
theorem q11EdgeS002G007082X_exact : ellXq q11LiteralS002G007082C = q11EdgeS002G007082X := by
  have hBridge1 : q11LiteralS002G007082C = N3.frac (248870616667522599) (251129383332477401) := by simp only [q11LiteralS002G007082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (251129383332477401 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2511293833324774010000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (248870616667522599 : Int) * (2511293833324774010000 : Int) = (3181313092860941383017 : Int) * 10000 * 251129383332477401 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS002G007082C) = N3.frac (3181313092860941383017) (2511293833324774010000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2511293833324774010000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1255646916662387005000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 2511293833324774010000 + (3181313092860941383017 : Int) * 10000) * (1255646916662387005000 : Int) = (3007151833117309471849 : Int) * 10000 * 2511293833324774010000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS002G007082C)) = N3.frac (3007151833117309471849) (1255646916662387005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS002G007082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS002G007082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS002G007082C = N3.frac (3007151833117309471849) (1255646916662387005000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS002G007082X = N3.frac (3007151833117309471849) (1255646916662387005000) := by simp only [q11EdgeS002G007082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (1255646916662387005000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1255646916662387005000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3007151833117309471849 : Int) * 1255646916662387005000 = (3007151833117309471849 : Int) * 1255646916662387005000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS002G007082C = q11EdgeS002G007082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS002G007082Y_exact : ellYq q11LiteralS002G007082S = q11EdgeS002G007082Y := by
  have hBridge1 : q11LiteralS002G007082S = N3.frac (33606299000000000) (251129383332477401) := by simp only [q11LiteralS002G007082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (251129383332477401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (251129383332477401 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (33606299000000000 : Int) * (251129383332477401 : Int) = (38479212355000000 : Int) * 200 * 251129383332477401 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS002G007082S) = N3.frac (38479212355000000) (251129383332477401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS002G007082S = (((229 : Rat) / 200) * q11LiteralS002G007082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS002G007082S = N3.frac (38479212355000000) (251129383332477401) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS002G007082Y = N3.frac (38479212355000000) (251129383332477401) := by simp only [q11EdgeS002G007082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (251129383332477401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (251129383332477401 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (38479212355000000 : Int) * 251129383332477401 = (38479212355000000 : Int) * 251129383332477401 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS002G007082S = q11EdgeS002G007082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS002G007082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS002G007082S = q11EdgeS002G007082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS002G007082S = N3.frac (33606299000000000) (251129383332477401) := by simp only [q11LiteralS002G007082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (251129383332477401 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (251129383332477401 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (33606299000000000 : Int) * (251129383332477401 : Int) = (-42958932011700000 : Int) * 10000 * 251129383332477401 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS002G007082S) = N3.frac (-42958932011700000) (251129383332477401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS002G007082Xp = N3.frac (-42958932011700000) (251129383332477401) := by simp only [q11EdgeS002G007082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (251129383332477401 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (251129383332477401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-42958932011700000 : Int) * 251129383332477401 = (-42958932011700000 : Int) * 251129383332477401 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS002G007082S) = q11EdgeS002G007082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS002G007082Yp_exact : (229 / 200 : Rat) * q11LiteralS002G007082C = q11EdgeS002G007082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS002G007082C = N3.frac (248870616667522599) (251129383332477401) := by simp only [q11LiteralS002G007082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (251129383332477401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (50225876666495480200 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (248870616667522599 : Int) * (50225876666495480200 : Int) = (56991371216862675171 : Int) * 200 * 251129383332477401 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS002G007082C) = N3.frac (56991371216862675171) (50225876666495480200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G007082Yp = N3.frac (56991371216862675171) (50225876666495480200) := by simp only [q11EdgeS002G007082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (50225876666495480200 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (50225876666495480200 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (56991371216862675171 : Int) * 50225876666495480200 = (56991371216862675171 : Int) * 50225876666495480200 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS002G007082C) = q11EdgeS002G007082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
