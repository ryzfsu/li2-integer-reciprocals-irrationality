/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.FourierState081
public import N3IntBridge
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeEndpointPi082X : Rat := ((-751 : Rat) / 5000)
def q11EdgeEndpointPi082Y : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082Xp : Rat := ((0 : Rat) / 1)
def q11EdgeEndpointPi082Yp : Rat := ((-229 : Rat) / 200)
theorem q11EdgeEndpointPi082X_exact : ellXq (-1 : Rat) = q11EdgeEndpointPi082X := by
  have ha : (10000 : Int) ≠ 0 := by decide +kernel
  have hb : (1 : Int) ≠ 0 := by decide +kernel
  have hc : (10000 : Int) ≠ 0 := by decide +kernel
  have hprod : (12783 : Int) * (-1) * 10000 = (-12783 : Int) * 10000 * 1 := by decide +kernel
  have hm : N3.frac (12783) 10000 * N3.frac (-1) 1 = N3.frac (-12783) 10000 := N3.mul ha hb hc hprod
  have hq : (10000 : Int) ≠ 0 := by decide +kernel
  have ht : (5000 : Int) ≠ 0 := by decide +kernel
  have hsum : ((11281 : Int) * 10000 + (-12783 : Int) * 10000) * 5000 = (-751 : Int) * 10000 * 10000 := by decide +kernel
  have hs : N3.frac (11281) 10000 + N3.frac (-12783) 10000 = N3.frac (-751) 5000 := N3.add hq hc ht hsum
  have he : N3.frac (11281) 10000 + (N3.frac (12783) 10000 * N3.frac (-1) 1) = N3.frac (-751) 5000 := by rw [hm, hs]
  simpa only [ellXq, q11EdgeEndpointPi082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, div_one] using he
theorem q11EdgeEndpointPi082Y_exact : ellYq (0 : Rat) = q11EdgeEndpointPi082Y := by
  have ha : (200 : Int) ≠ 0 := by decide +kernel
  have hb : (1 : Int) ≠ 0 := by decide +kernel
  have hc : (1 : Int) ≠ 0 := by decide +kernel
  have hprod : (229 : Int) * (0) * 1 = (0 : Int) * 200 * 1 := by decide +kernel
  have hm : N3.frac (229) 200 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul ha hb hc hprod
  simpa only [ellYq, q11EdgeEndpointPi082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, div_one, neg_div] using hm
theorem q11EdgeEndpointPi082Xp_exact : -(12783 / 10000 : Rat) * (0 : Rat) = q11EdgeEndpointPi082Xp := by
  have ha : (10000 : Int) ≠ 0 := by decide +kernel
  have hb : (1 : Int) ≠ 0 := by decide +kernel
  have hc : (1 : Int) ≠ 0 := by decide +kernel
  have hprod : (-12783 : Int) * (0) * 1 = (0 : Int) * 10000 * 1 := by decide +kernel
  have hm : N3.frac (-12783) 10000 * N3.frac (0) 1 = N3.frac (0) 1 := N3.mul ha hb hc hprod
  simpa only [q11EdgeEndpointPi082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, div_one, neg_div] using hm
theorem q11EdgeEndpointPi082Yp_exact : (229 / 200 : Rat) * (-1 : Rat) = q11EdgeEndpointPi082Yp := by
  have ha : (200 : Int) ≠ 0 := by decide +kernel
  have hb : (1 : Int) ≠ 0 := by decide +kernel
  have hc : (200 : Int) ≠ 0 := by decide +kernel
  have hprod : (229 : Int) * (-1) * 200 = (-229 : Int) * 200 * 1 := by decide +kernel
  have hm : N3.frac (229) 200 * N3.frac (-1) 1 = N3.frac (-229) 200 := N3.mul ha hb hc hprod
  simpa only [q11EdgeEndpointPi082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, div_one, neg_div] using hm

end Li2Lean.P0.Q11Data
end
