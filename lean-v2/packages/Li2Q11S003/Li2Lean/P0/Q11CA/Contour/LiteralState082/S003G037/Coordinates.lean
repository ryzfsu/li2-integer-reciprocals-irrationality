/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S003G037.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS003G037082X : Rat := ((11990791805329091982001 : Rat) / 5274355490485406245000)
def q11EdgeS003G037082Y : Rat := ((536422898030000000 : Rat) / 1054871098097081249)
def q11EdgeS003G037082Xp : Rat := ((-598872830176200000 : Rat) / 1054871098097081249)
def q11EdgeS003G037082Yp : Rat := ((216434518535768393979 : Rat) / 210974219619416249800)
theorem q11EdgeS003G037082X_exact : ellXq q11LiteralS003G037082C = q11EdgeS003G037082X := by
  have hBridge1 : q11LiteralS003G037082C = N3.frac (945128901902918751) (1054871098097081249) := by simp only [q11LiteralS003G037082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1054871098097081249 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (10548710980970812490000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (945128901902918751 : Int) * (10548710980970812490000 : Int) = (12081582753025010394033 : Int) * 10000 * 1054871098097081249 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS003G037082C) = N3.frac (12081582753025010394033) (10548710980970812490000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (10548710980970812490000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (5274355490485406245000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 10548710980970812490000 + (12081582753025010394033 : Int) * 10000) * (5274355490485406245000 : Int) = (11990791805329091982001 : Int) * 10000 * 10548710980970812490000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS003G037082C)) = N3.frac (11990791805329091982001) (5274355490485406245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS003G037082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS003G037082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS003G037082C = N3.frac (11990791805329091982001) (5274355490485406245000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS003G037082X = N3.frac (11990791805329091982001) (5274355490485406245000) := by simp only [q11EdgeS003G037082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (5274355490485406245000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5274355490485406245000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (11990791805329091982001 : Int) * 5274355490485406245000 = (11990791805329091982001 : Int) * 5274355490485406245000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS003G037082C = q11EdgeS003G037082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS003G037082Y_exact : ellYq q11LiteralS003G037082S = q11EdgeS003G037082Y := by
  have hBridge1 : q11LiteralS003G037082S = N3.frac (468491614000000000) (1054871098097081249) := by simp only [q11LiteralS003G037082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1054871098097081249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1054871098097081249 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (468491614000000000 : Int) * (1054871098097081249 : Int) = (536422898030000000 : Int) * 200 * 1054871098097081249 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS003G037082S) = N3.frac (536422898030000000) (1054871098097081249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS003G037082S = (((229 : Rat) / 200) * q11LiteralS003G037082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS003G037082S = N3.frac (536422898030000000) (1054871098097081249) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS003G037082Y = N3.frac (536422898030000000) (1054871098097081249) := by simp only [q11EdgeS003G037082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (1054871098097081249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1054871098097081249 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (536422898030000000 : Int) * 1054871098097081249 = (536422898030000000 : Int) * 1054871098097081249 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS003G037082S = q11EdgeS003G037082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS003G037082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS003G037082S = q11EdgeS003G037082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS003G037082S = N3.frac (468491614000000000) (1054871098097081249) := by simp only [q11LiteralS003G037082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1054871098097081249 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1054871098097081249 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (468491614000000000 : Int) * (1054871098097081249 : Int) = (-598872830176200000 : Int) * 10000 * 1054871098097081249 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS003G037082S) = N3.frac (-598872830176200000) (1054871098097081249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS003G037082Xp = N3.frac (-598872830176200000) (1054871098097081249) := by simp only [q11EdgeS003G037082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1054871098097081249 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1054871098097081249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-598872830176200000 : Int) * 1054871098097081249 = (-598872830176200000 : Int) * 1054871098097081249 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS003G037082S) = q11EdgeS003G037082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS003G037082Yp_exact : (229 / 200 : Rat) * q11LiteralS003G037082C = q11EdgeS003G037082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS003G037082C = N3.frac (945128901902918751) (1054871098097081249) := by simp only [q11LiteralS003G037082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1054871098097081249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (210974219619416249800 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (945128901902918751 : Int) * (210974219619416249800 : Int) = (216434518535768393979 : Int) * 200 * 1054871098097081249 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS003G037082C) = N3.frac (216434518535768393979) (210974219619416249800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G037082Yp = N3.frac (216434518535768393979) (210974219619416249800) := by simp only [q11EdgeS003G037082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (210974219619416249800 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (210974219619416249800 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (216434518535768393979 : Int) * 210974219619416249800 = (216434518535768393979 : Int) * 210974219619416249800 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS003G037082C) = q11EdgeS003G037082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
