/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S002G038.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS002G038082X : Rat := ((3006440473248948785809 : Rat) / 1260383001005667205000)
def q11EdgeS002G038082Y : Rat := ((52177339705000000 : Rat) / 252076600201133441)
def q11EdgeS002G038082Xp : Rat := ((-58251784580700000 : Rat) / 252076600201133441)
def q11EdgeS002G038082Yp : Rat := ((56774458553940442011 : Rat) / 50415320040226688200)
theorem q11EdgeS002G038082X_exact : ellXq q11LiteralS002G038082C = q11EdgeS002G038082X := by
  have hBridge1 : q11LiteralS002G038082C = N3.frac (247923399798866559) (252076600201133441) := by simp only [q11LiteralS002G038082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (252076600201133441 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2520766002011334410000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (247923399798866559 : Int) * (2520766002011334410000 : Int) = (3169204819628911223697 : Int) * 10000 * 252076600201133441 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS002G038082C) = N3.frac (3169204819628911223697) (2520766002011334410000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2520766002011334410000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1260383001005667205000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 2520766002011334410000 + (3169204819628911223697 : Int) * 10000) * (1260383001005667205000 : Int) = (3006440473248948785809 : Int) * 10000 * 2520766002011334410000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS002G038082C)) = N3.frac (3006440473248948785809) (1260383001005667205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS002G038082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS002G038082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS002G038082C = N3.frac (3006440473248948785809) (1260383001005667205000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS002G038082X = N3.frac (3006440473248948785809) (1260383001005667205000) := by simp only [q11EdgeS002G038082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (1260383001005667205000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1260383001005667205000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3006440473248948785809 : Int) * 1260383001005667205000 = (3006440473248948785809 : Int) * 1260383001005667205000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS002G038082C = q11EdgeS002G038082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS002G038082Y_exact : ellYq q11LiteralS002G038082S = q11EdgeS002G038082Y := by
  have hBridge1 : q11LiteralS002G038082S = N3.frac (45569729000000000) (252076600201133441) := by simp only [q11LiteralS002G038082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (252076600201133441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (252076600201133441 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (45569729000000000 : Int) * (252076600201133441 : Int) = (52177339705000000 : Int) * 200 * 252076600201133441 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS002G038082S) = N3.frac (52177339705000000) (252076600201133441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS002G038082S = (((229 : Rat) / 200) * q11LiteralS002G038082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS002G038082S = N3.frac (52177339705000000) (252076600201133441) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS002G038082Y = N3.frac (52177339705000000) (252076600201133441) := by simp only [q11EdgeS002G038082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (252076600201133441 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (252076600201133441 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (52177339705000000 : Int) * 252076600201133441 = (52177339705000000 : Int) * 252076600201133441 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS002G038082S = q11EdgeS002G038082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS002G038082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS002G038082S = q11EdgeS002G038082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS002G038082S = N3.frac (45569729000000000) (252076600201133441) := by simp only [q11LiteralS002G038082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (252076600201133441 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (252076600201133441 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (45569729000000000 : Int) * (252076600201133441 : Int) = (-58251784580700000 : Int) * 10000 * 252076600201133441 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS002G038082S) = N3.frac (-58251784580700000) (252076600201133441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS002G038082Xp = N3.frac (-58251784580700000) (252076600201133441) := by simp only [q11EdgeS002G038082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (252076600201133441 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (252076600201133441 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-58251784580700000 : Int) * 252076600201133441 = (-58251784580700000 : Int) * 252076600201133441 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS002G038082S) = q11EdgeS002G038082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS002G038082Yp_exact : (229 / 200 : Rat) * q11LiteralS002G038082C = q11EdgeS002G038082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS002G038082C = N3.frac (247923399798866559) (252076600201133441) := by simp only [q11LiteralS002G038082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (252076600201133441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (50415320040226688200 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (247923399798866559 : Int) * (50415320040226688200 : Int) = (56774458553940442011 : Int) * 200 * 252076600201133441 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS002G038082C) = N3.frac (56774458553940442011) (50415320040226688200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G038082Yp = N3.frac (56774458553940442011) (50415320040226688200) := by simp only [q11EdgeS002G038082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (50415320040226688200 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (50415320040226688200 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (56774458553940442011 : Int) * 50415320040226688200 = (56774458553940442011 : Int) * 50415320040226688200 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS002G038082C) = q11EdgeS002G038082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
