/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G033.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS005G033082X : Rat := ((-16976180818253340879191 : Rat) / 198130364968397742205000)
def q11EdgeS005G033082Y : Rat := ((14232321995590000000 : Rat) / 39626072993679548441)
def q11EdgeS005G033082Xp : Rat := ((-15889237735338600000 : Rat) / 39626072993679548441)
def q11EdgeS005G033082Yp : Rat := ((-8616370715552616592989 : Rat) / 7925214598735909688200)
theorem q11EdgeS005G033082X_exact : ellXq q11LiteralS005G033082C = q11EdgeS005G033082X := by
  have hBridge1 : q11LiteralS005G033082C = N3.frac (-37626072993679548441) (39626072993679548441) := by simp only [q11LiteralS005G033082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (396260729936795484410000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (-37626072993679548441 : Int) * (396260729936795484410000 : Int) = (-480974091078205667721303 : Int) * 10000 * 39626072993679548441 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS005G033082C) = N3.frac (-480974091078205667721303) (396260729936795484410000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (396260729936795484410000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 396260729936795484410000 + (-480974091078205667721303 : Int) * 10000) * (198130364968397742205000 : Int) = (-16976180818253340879191 : Int) * 10000 * 396260729936795484410000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS005G033082C)) = N3.frac (-16976180818253340879191) (198130364968397742205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS005G033082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS005G033082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS005G033082C = N3.frac (-16976180818253340879191) (198130364968397742205000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS005G033082X = N3.frac (-16976180818253340879191) (198130364968397742205000) := by simp only [q11EdgeS005G033082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-16976180818253340879191 : Int) * 198130364968397742205000 = (-16976180818253340879191 : Int) * 198130364968397742205000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS005G033082C = q11EdgeS005G033082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS005G033082Y_exact : ellYq q11LiteralS005G033082S = q11EdgeS005G033082Y := by
  have hBridge1 : q11LiteralS005G033082S = N3.frac (12429975542000000000) (39626072993679548441) := by simp only [q11LiteralS005G033082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (12429975542000000000 : Int) * (39626072993679548441 : Int) = (14232321995590000000 : Int) * 200 * 39626072993679548441 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS005G033082S) = N3.frac (14232321995590000000) (39626072993679548441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS005G033082S = (((229 : Rat) / 200) * q11LiteralS005G033082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS005G033082S = N3.frac (14232321995590000000) (39626072993679548441) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G033082Y = N3.frac (14232321995590000000) (39626072993679548441) := by simp only [q11EdgeS005G033082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (14232321995590000000 : Int) * 39626072993679548441 = (14232321995590000000 : Int) * 39626072993679548441 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS005G033082S = q11EdgeS005G033082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS005G033082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS005G033082S = q11EdgeS005G033082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS005G033082S = N3.frac (12429975542000000000) (39626072993679548441) := by simp only [q11LiteralS005G033082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (12429975542000000000 : Int) * (39626072993679548441 : Int) = (-15889237735338600000 : Int) * 10000 * 39626072993679548441 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS005G033082S) = N3.frac (-15889237735338600000) (39626072993679548441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS005G033082Xp = N3.frac (-15889237735338600000) (39626072993679548441) := by simp only [q11EdgeS005G033082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-15889237735338600000 : Int) * 39626072993679548441 = (-15889237735338600000 : Int) * 39626072993679548441 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS005G033082S) = q11EdgeS005G033082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS005G033082Yp_exact : (229 / 200 : Rat) * q11LiteralS005G033082C = q11EdgeS005G033082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS005G033082C = N3.frac (-37626072993679548441) (39626072993679548441) := by simp only [q11LiteralS005G033082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (7925214598735909688200 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (-37626072993679548441 : Int) * (7925214598735909688200 : Int) = (-8616370715552616592989 : Int) * 200 * 39626072993679548441 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS005G033082C) = N3.frac (-8616370715552616592989) (7925214598735909688200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G033082Yp = N3.frac (-8616370715552616592989) (7925214598735909688200) := by simp only [q11EdgeS005G033082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (7925214598735909688200 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (7925214598735909688200 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-8616370715552616592989 : Int) * 7925214598735909688200 = (-8616370715552616592989 : Int) * 7925214598735909688200 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS005G033082C) = q11EdgeS005G033082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
