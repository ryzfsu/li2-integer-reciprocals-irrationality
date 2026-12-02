/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G019.Coordinates
-- ROOT-158 N3 literal encoding shape=LiteralState082 generator_sha256=ffe575e50e7a4914aee3ed00f793399555b3f61f230d20872b76ae9719eaf364
import Li2Lean.P0.Q11CA.Contour.LiteralState082.DyadicCertificate
import Li2Lean.P0.Q11CA.Contour.LiteralFacts
import Li2Lean.P0.Q11CA.Contour.LiteralGeneric
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
private theorem root158_natMulPowRatCast (m k : Nat) :
    (((m * 2 ^ k : Nat) : Int) : Rat) = (m : Rat) * (2 : Rat) ^ k := by
  norm_num [Int.ofNat_eq_coe, Int.cast_natCast, Nat.cast_mul, Nat.cast_pow]
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS001G019082E0U : Rat := ((751902110295853174969 : Rat) / 313151729055571405000)
def q11EdgeS001G019082E0LogArgument : Rat := ((566424824823707979656465920319237728150961 : Rat) / 98064005410494004120506671053674025000000)
def q11EdgeS001G019082E0AtanArgument : Rat := ((751902110295853174969 : Rat) / 32680902012500000000)
theorem q11EdgeS001G019082E0U_exact : q11EdgeS001G019082X = q11EdgeS001G019082E0U := by
  have hBridge1 : q11EdgeS001G019082X = N3.frac (751902110295853174969) (313151729055571405000) := rfl
  have hBridge2 : q11EdgeS001G019082E0U = N3.frac (751902110295853174969) (313151729055571405000) := rfl
  have hInt3 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (751902110295853174969 : Int) * 313151729055571405000 = (751902110295853174969 : Int) * 313151729055571405000 := rfl
  have hBridge6 : q11EdgeS001G019082X = q11EdgeS001G019082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS001G019082E0LogArgument_exact : q11EdgeS001G019082E0U ^ 2 + q11EdgeS001G019082Y ^ 2 = q11EdgeS001G019082E0LogArgument := by
  have hBridge1 : q11EdgeS001G019082E0U = N3.frac (751902110295853174969) (313151729055571405000) := rfl
  have hInt2 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (98064005410494004120506671053674025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (751902110295853174969 : Int) * (751902110295853174969 : Int) * (98064005410494004120506671053674025000000 : Int) = (565356783467357353106309670319237728150961 : Int) * 313151729055571405000 * 313151729055571405000 := rfl
  have hBridge6 : (q11EdgeS001G019082E0U * q11EdgeS001G019082E0U) = N3.frac (565356783467357353106309670319237728150961) (98064005410494004120506671053674025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082E0U ^ 2) = (q11EdgeS001G019082E0U * q11EdgeS001G019082E0U) := pow_two q11EdgeS001G019082E0U
  have hBridge8 : (q11EdgeS001G019082E0U ^ 2) = N3.frac (565356783467357353106309670319237728150961) (98064005410494004120506671053674025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082Y = N3.frac (6536180402500000) (62630345811114281) := rfl
  have hInt10 : (62630345811114281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62630345811114281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3922560216419760164820266842146961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6536180402500000 : Int) * (6536180402500000 : Int) * (3922560216419760164820266842146961 : Int) = (42721654254025062006250000000000 : Int) * 62630345811114281 * 62630345811114281 := rfl
  have hBridge14 : (q11EdgeS001G019082Y * q11EdgeS001G019082Y) = N3.frac (42721654254025062006250000000000) (3922560216419760164820266842146961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G019082Y ^ 2) = (q11EdgeS001G019082Y * q11EdgeS001G019082Y) := pow_two q11EdgeS001G019082Y
  have hBridge16 : (q11EdgeS001G019082Y ^ 2) = N3.frac (42721654254025062006250000000000) (3922560216419760164820266842146961) := hBridge15.trans hBridge14
  have hInt17 : (98064005410494004120506671053674025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3922560216419760164820266842146961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (98064005410494004120506671053674025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((565356783467357353106309670319237728150961 : Int) * 3922560216419760164820266842146961 + (42721654254025062006250000000000 : Int) * 98064005410494004120506671053674025000000) * (98064005410494004120506671053674025000000 : Int) = (566424824823707979656465920319237728150961 : Int) * 98064005410494004120506671053674025000000 * 3922560216419760164820266842146961 := rfl
  have hBridge21 : ((q11EdgeS001G019082E0U ^ 2) + (q11EdgeS001G019082Y ^ 2)) = N3.frac (566424824823707979656465920319237728150961) (98064005410494004120506671053674025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G019082E0LogArgument = N3.frac (566424824823707979656465920319237728150961) (98064005410494004120506671053674025000000) := rfl
  have hInt23 : (98064005410494004120506671053674025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (98064005410494004120506671053674025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (566424824823707979656465920319237728150961 : Int) * 98064005410494004120506671053674025000000 = (566424824823707979656465920319237728150961 : Int) * 98064005410494004120506671053674025000000 := rfl
  have hBridge26 : ((q11EdgeS001G019082E0U ^ 2) + (q11EdgeS001G019082Y ^ 2)) = q11EdgeS001G019082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G019082E0AtanArgument_exact : q11EdgeS001G019082E0U / q11EdgeS001G019082Y = q11EdgeS001G019082E0AtanArgument := by
  have hBridge1 : q11EdgeS001G019082E0U = N3.frac (751902110295853174969) (313151729055571405000) := rfl
  have hBridge2 : q11EdgeS001G019082Y = N3.frac (6536180402500000) (62630345811114281) := rfl
  have hInt3 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62630345811114281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32680902012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6536180402500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (751902110295853174969 : Int) * 62630345811114281 * (32680902012500000000 : Int) = (751902110295853174969 : Int) * 313151729055571405000 * (6536180402500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G019082E0U / q11EdgeS001G019082Y) = N3.frac (751902110295853174969) (32680902012500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G019082E0AtanArgument = N3.frac (751902110295853174969) (32680902012500000000) := rfl
  have hInt10 : (32680902012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (32680902012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (751902110295853174969 : Int) * 32680902012500000000 = (751902110295853174969 : Int) * 32680902012500000000 := rfl
  have hBridge13 : (q11EdgeS001G019082E0U / q11EdgeS001G019082Y) = q11EdgeS001G019082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G019082E0LogK : Int := 3
def q11EdgeS001G019082E0LogDown : Rat := ((793857387513 : Rat) / 1099511627776)
def q11EdgeS001G019082E0LogUp : Rat := ((396928693757 : Rat) / 549755813888)
def q11EdgeS001G019082E0LogY : Rat := ((-305654240263 : Rat) / 1893369015289)
theorem q11EdgeS001G019082E0LogK_exact : logRed q11EdgeS001G019082E0LogArgument = q11EdgeS001G019082E0LogK := by
  have hBridge1 : q11EdgeS001G019082E0LogArgument = N3.frac (566424824823707979656465920319237728150961) (98064005410494004120506671053674025000000) := rfl
  have hInt2 : (98064005410494004120506671053674025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1544763952111067703719949502152124005359 : Int) * 566424824823707979656465920319237728150961 + (8922668896765824154298968925303474278973 : Int) * 98064005410494004120506671053674025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G019082E0LogArgument.num = (566424824823707979656465920319237728150961 : Int) ∧ q11EdgeS001G019082E0LogArgument.den = (98064005410494004120506671053674025000000 : Nat) := N3.canonical hInt2 (-1544763952111067703719949502152124005359) (8922668896765824154298968925303474278973) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 566424824823707979656465920319237728150961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (566424824823707979656465920319237728150961 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 566424824823707979656465920319237728150961 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 98064005410494004120506671053674025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (98064005410494004120506671053674025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 98064005410494004120506671053674025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (98064005410494004120506671053674025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (392256021641976016482026684214696100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (566424824823707979656465920319237728150961 : Int) * 1 * (392256021641976016482026684214696100000000 : Int) = (566424824823707979656465920319237728150961 : Int) * 98064005410494004120506671053674025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G019082E0LogArgument / pow2z (2 : Int)) = N3.frac (566424824823707979656465920319237728150961) (392256021641976016482026684214696100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
  have hBridge23 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge24 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge30 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge23 hBridge24).trans (N3.div hInt25 hInt28 hInt26 hInt27 hInt29)
  have hBridge31 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge32 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt33 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge38 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge32).trans (N3.div hInt33 hInt36 hInt34 hInt35 hInt37)
  have hInt39 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt40 : 0 < (392256021641976016482026684214696100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 392256021641976016482026684214696099999999 rfl
  have hInt41 : (4 : Int) * 392256021641976016482026684214696100000000 < (566424824823707979656465920319237728150961 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 130250387903219873041291024098928784452882 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G019082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 136 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G019082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G019082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 566424824823707979656465920319237728150961 : Int) - (Nat.log2 98064005410494004120506671053674025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G019082E0LogArgument (2) he hBridge42
theorem q11EdgeS001G019082E0LogDown_exact : rdn (q11EdgeS001G019082E0LogArgument / pow2z q11EdgeS001G019082E0LogK) = q11EdgeS001G019082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G019082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G019082E0LogK]
  have hBridge8 : pow2z q11EdgeS001G019082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082E0LogArgument = N3.frac (566424824823707979656465920319237728150961) (98064005410494004120506671053674025000000) := rfl
  have hInt10 : (98064005410494004120506671053674025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (784512043283952032964053368429392200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (566424824823707979656465920319237728150961 : Int) * 1 * (784512043283952032964053368429392200000000 : Int) = (566424824823707979656465920319237728150961 : Int) * 98064005410494004120506671053674025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082E0LogArgument / pow2z q11EdgeS001G019082E0LogK) = N3.frac (566424824823707979656465920319237728150961) (784512043283952032964053368429392200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (784512043283952032964053368429392200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (793857387513 : Int) * 784512043283952032964053368429392200000000 ≤ (566424824823707979656465920319237728150961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 767074821312472433210024152315709168692736 rfl
  have hInt18 : (566424824823707979656465920319237728150961 : Int) * 1099511627776 < ((793857387513 : Int)+1) * 784512043283952032964053368429392200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17437221971479599754029216113683031307263 rfl
  have hBridge19 : (rdn (q11EdgeS001G019082E0LogArgument / pow2z q11EdgeS001G019082E0LogK)) = N3.frac (793857387513) 1099511627776 := root129_rdn_cert (793857387513 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G019082E0LogDown = N3.frac (793857387513) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (793857387513 : Int) * 1099511627776 = (793857387513 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G019082E0LogArgument / pow2z q11EdgeS001G019082E0LogK)) = q11EdgeS001G019082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G019082E0LogUp_exact : rup (q11EdgeS001G019082E0LogArgument / pow2z q11EdgeS001G019082E0LogK) = q11EdgeS001G019082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G019082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G019082E0LogK]
  have hBridge8 : pow2z q11EdgeS001G019082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082E0LogArgument = N3.frac (566424824823707979656465920319237728150961) (98064005410494004120506671053674025000000) := rfl
  have hInt10 : (98064005410494004120506671053674025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (784512043283952032964053368429392200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (566424824823707979656465920319237728150961 : Int) * 1 * (784512043283952032964053368429392200000000 : Int) = (566424824823707979656465920319237728150961 : Int) * 98064005410494004120506671053674025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082E0LogArgument / pow2z q11EdgeS001G019082E0LogK) = N3.frac (566424824823707979656465920319237728150961) (784512043283952032964053368429392200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (784512043283952032964053368429392200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((793857387514 : Int)-1) * 784512043283952032964053368429392200000000 < (566424824823707979656465920319237728150961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 767074821312472433210024152315709168692735 rfl
  have hInt18 : (566424824823707979656465920319237728150961 : Int) * 1099511627776 ≤ (793857387514 : Int) * 784512043283952032964053368429392200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17437221971479599754029216113683031307264 rfl
  have hBridge19 : (rup (q11EdgeS001G019082E0LogArgument / pow2z q11EdgeS001G019082E0LogK)) = N3.frac (793857387514) 1099511627776 := root129_rup_cert (793857387514 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G019082E0LogUp = N3.frac (396928693757) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (793857387514 : Int) * 549755813888 = (396928693757 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G019082E0LogArgument / pow2z q11EdgeS001G019082E0LogK)) = q11EdgeS001G019082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G019082E0LogY_exact : logCoordinate q11EdgeS001G019082E0LogDown = q11EdgeS001G019082E0LogY := by
  have hBridge1 : q11EdgeS001G019082E0LogDown = N3.frac (793857387513) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((793857387513 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-305654240263 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G019082E0LogDown - (1 : Rat)) = N3.frac (-305654240263) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((793857387513 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1893369015289 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G019082E0LogDown + (1 : Rat)) = N3.frac (1893369015289) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1893369015289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1893369015289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-305654240263 : Int) * 1099511627776 * (1893369015289 : Int) = (-305654240263 : Int) * 1099511627776 * (1893369015289 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G019082E0LogDown - (1 : Rat)) / (q11EdgeS001G019082E0LogDown + (1 : Rat))) = N3.frac (-305654240263) (1893369015289) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G019082E0LogDown = ((q11EdgeS001G019082E0LogDown - (1 : Rat)) / (q11EdgeS001G019082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G019082E0LogDown = N3.frac (-305654240263) (1893369015289) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G019082E0LogY = N3.frac (-305654240263) (1893369015289) := rfl
  have hInt23 : (1893369015289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1893369015289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-305654240263 : Int) * 1893369015289 = (-305654240263 : Int) * 1893369015289 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G019082E0LogDown = q11EdgeS001G019082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G019082E0LogH0 : Rat := ((2069530847285194364404191877787806740802768379437026490062224074887597792667994366803923119145277051407114061168763623506249388 : Rat) / 2051426189725613739931313404504165810123550554383999367301764379390716207171472855480620218193726972561324535189774572824297465)
def q11EdgeS001G019082E0LogH1 : Rat := ((193789153081378052177033101900982738325241238136155853472324631575414277344250005902606543929472530467 : Rat) / 572249424165068372366474079461246240867458307870445941865588834647537805845244070139154329525197486665)
def q11EdgeS001G019082E0LogH2 : Rat := ((32532628504083572839518820571314094479926523939186752964034265923267660369248 : Rat) / 159630117377536575636416099194054087251863149352791367963784319778289386771865)
def q11EdgeS001G019082E0LogH3 : Rat := ((1298599262160483717877346594972775416830972906213775 : Rat) / 8905827877815654057151054002589149417216557760926613)
def q11EdgeS001G019082E0LogH4 : Rat := ((40274129139937578246071252 : Rat) / 354899776577587314059598579)
def q11EdgeS001G019082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G019082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G019082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G019082E0LogP1 : Rat := ((93424514590751730309169 : Rat) / 3584846228056437515753521)
def q11EdgeS001G019082E0LogP2 : Rat := ((8728139926517582946573974001009143320325470561 : Rat) / 12851122478810467614936585862322004931048423897441)
def q11EdgeS001G019082E0LogP3 : Rat := ((815422235915064663209166780141502040338255539200944082176525937873809 : Rat) / 46069297944455000183669869897273906854794559697775286569634724322738639761)
def q11EdgeS001G019082E0LogP4 : Rat := ((76180426576870358238285946887971933435446778735578438492896658932516343285085536126077654721 : Rat) / 165151348965387697652662071994587659702008169659580358402767340446619857386794825436985376486348481)
def q11EdgeS001G019082E0LogP5 : Rat := ((7117119374260515675394529200370197471777129458079372674351583038271442394480629855453556620133713353336719762436849 : Rat) / 592042190397002522346699395239297492099148789144011361414650614542775240164927231018938013908723513004711265567034508751601)
def q11EdgeS001G019082E0LogP6 : Rat := ((664913422824723371524425434555580247385069031179367749472392132594018784237464507153756889065495144828457963657746569438903874731608168481 : Rat) / 2122380213094965705188330944433596191882009394573595254575044672596144114699579523492047760545354933378513109671661277207941364945551522780530137121)
theorem q11EdgeS001G019082E0LogH6_exact : hsum (q11EdgeS001G019082E0LogY ^ 2) 6 0 = q11EdgeS001G019082E0LogH6 := by
  have hBridge1 : q11EdgeS001G019082E0LogY = N3.frac (-305654240263) (1893369015289) := rfl
  have hInt2 : (1893369015289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893369015289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3584846228056437515753521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305654240263 : Int) * (-305654240263 : Int) * (3584846228056437515753521 : Int) = (93424514590751730309169 : Int) * 1893369015289 * 1893369015289 := rfl
  have hBridge6 : (q11EdgeS001G019082E0LogY * q11EdgeS001G019082E0LogY) = N3.frac (93424514590751730309169) (3584846228056437515753521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082E0LogY ^ 2) = (q11EdgeS001G019082E0LogY * q11EdgeS001G019082E0LogY) := pow_two q11EdgeS001G019082E0LogY
  have hBridge8 : (q11EdgeS001G019082E0LogY ^ 2) = N3.frac (93424514590751730309169) (3584846228056437515753521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G019082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G019082E0LogH5_exact : hsum (q11EdgeS001G019082E0LogY ^ 2) 5 1 = q11EdgeS001G019082E0LogH5 := by
  have hBridge1 : q11EdgeS001G019082E0LogY = N3.frac (-305654240263) (1893369015289) := rfl
  have hInt2 : (1893369015289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893369015289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3584846228056437515753521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305654240263 : Int) * (-305654240263 : Int) * (3584846228056437515753521 : Int) = (93424514590751730309169 : Int) * 1893369015289 * 1893369015289 := rfl
  have hBridge6 : (q11EdgeS001G019082E0LogY * q11EdgeS001G019082E0LogY) = N3.frac (93424514590751730309169) (3584846228056437515753521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082E0LogY ^ 2) = (q11EdgeS001G019082E0LogY * q11EdgeS001G019082E0LogY) := pow_two q11EdgeS001G019082E0LogY
  have hBridge8 : (q11EdgeS001G019082E0LogY ^ 2) = N3.frac (93424514590751730309169) (3584846228056437515753521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3584846228056437515753521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93424514590751730309169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3584846228056437515753521 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G019082E0LogY ^ 2) * q11EdgeS001G019082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G019082E0LogY ^ 2) * q11EdgeS001G019082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G019082E0LogY ^ 2) * q11EdgeS001G019082E0LogH6)) = q11EdgeS001G019082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082E0LogY ^ 2) 5 0 q11EdgeS001G019082E0LogH6 q11EdgeS001G019082E0LogH5 q11EdgeS001G019082E0LogH6_exact hBridge32
theorem q11EdgeS001G019082E0LogH4_exact : hsum (q11EdgeS001G019082E0LogY ^ 2) 4 2 = q11EdgeS001G019082E0LogH4 := by
  have hBridge1 : q11EdgeS001G019082E0LogY = N3.frac (-305654240263) (1893369015289) := rfl
  have hInt2 : (1893369015289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893369015289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3584846228056437515753521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305654240263 : Int) * (-305654240263 : Int) * (3584846228056437515753521 : Int) = (93424514590751730309169 : Int) * 1893369015289 * 1893369015289 := rfl
  have hBridge6 : (q11EdgeS001G019082E0LogY * q11EdgeS001G019082E0LogY) = N3.frac (93424514590751730309169) (3584846228056437515753521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082E0LogY ^ 2) = (q11EdgeS001G019082E0LogY * q11EdgeS001G019082E0LogY) := pow_two q11EdgeS001G019082E0LogY
  have hBridge8 : (q11EdgeS001G019082E0LogY ^ 2) = N3.frac (93424514590751730309169) (3584846228056437515753521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082E0LogH4 = N3.frac (40274129139937578246071252) (354899776577587314059598579) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3584846228056437515753521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39433308508620812673288731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93424514590751730309169 : Int) * (1 : Int) * (39433308508620812673288731 : Int) = (93424514590751730309169 : Int) * 3584846228056437515753521 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G019082E0LogY ^ 2) * q11EdgeS001G019082E0LogH5) = N3.frac (93424514590751730309169) (39433308508620812673288731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39433308508620812673288731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (354899776577587314059598579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39433308508620812673288731 + (93424514590751730309169 : Int) * 9) * (354899776577587314059598579 : Int) = (40274129139937578246071252 : Int) * 9 * 39433308508620812673288731 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G019082E0LogY ^ 2) * q11EdgeS001G019082E0LogH5)) = N3.frac (40274129139937578246071252) (354899776577587314059598579) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (354899776577587314059598579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (354899776577587314059598579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40274129139937578246071252 : Int) * 354899776577587314059598579 = (40274129139937578246071252 : Int) * 354899776577587314059598579 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G019082E0LogY ^ 2) * q11EdgeS001G019082E0LogH5)) = q11EdgeS001G019082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082E0LogY ^ 2) 4 1 q11EdgeS001G019082E0LogH5 q11EdgeS001G019082E0LogH4 q11EdgeS001G019082E0LogH5_exact hBridge32
theorem q11EdgeS001G019082E0LogH3_exact : hsum (q11EdgeS001G019082E0LogY ^ 2) 3 3 = q11EdgeS001G019082E0LogH3 := by
  have hBridge1 : q11EdgeS001G019082E0LogY = N3.frac (-305654240263) (1893369015289) := rfl
  have hInt2 : (1893369015289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893369015289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3584846228056437515753521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305654240263 : Int) * (-305654240263 : Int) * (3584846228056437515753521 : Int) = (93424514590751730309169 : Int) * 1893369015289 * 1893369015289 := rfl
  have hBridge6 : (q11EdgeS001G019082E0LogY * q11EdgeS001G019082E0LogY) = N3.frac (93424514590751730309169) (3584846228056437515753521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082E0LogY ^ 2) = (q11EdgeS001G019082E0LogY * q11EdgeS001G019082E0LogY) := pow_two q11EdgeS001G019082E0LogY
  have hBridge8 : (q11EdgeS001G019082E0LogY ^ 2) = N3.frac (93424514590751730309169) (3584846228056437515753521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082E0LogH3 = N3.frac (1298599262160483717877346594972775416830972906213775) (8905827877815654057151054002589149417216557760926613) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082E0LogH4 = N3.frac (40274129139937578246071252) (354899776577587314059598579) := rfl
  have hInt19 : (3584846228056437515753521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (354899776577587314059598579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1272261125402236293878722000369878488173793965846659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93424514590751730309169 : Int) * (40274129139937578246071252 : Int) * (1272261125402236293878722000369878488173793965846659 : Int) = (3762590965463917714089227800413846951025562909588 : Int) * 3584846228056437515753521 * 354899776577587314059598579 := rfl
  have hBridge23 : ((q11EdgeS001G019082E0LogY ^ 2) * q11EdgeS001G019082E0LogH4) = N3.frac (3762590965463917714089227800413846951025562909588) (1272261125402236293878722000369878488173793965846659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1272261125402236293878722000369878488173793965846659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8905827877815654057151054002589149417216557760926613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1272261125402236293878722000369878488173793965846659 + (3762590965463917714089227800413846951025562909588 : Int) * 7) * (8905827877815654057151054002589149417216557760926613 : Int) = (1298599262160483717877346594972775416830972906213775 : Int) * 7 * 1272261125402236293878722000369878488173793965846659 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G019082E0LogY ^ 2) * q11EdgeS001G019082E0LogH4)) = N3.frac (1298599262160483717877346594972775416830972906213775) (8905827877815654057151054002589149417216557760926613) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8905827877815654057151054002589149417216557760926613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8905827877815654057151054002589149417216557760926613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1298599262160483717877346594972775416830972906213775 : Int) * 8905827877815654057151054002589149417216557760926613 = (1298599262160483717877346594972775416830972906213775 : Int) * 8905827877815654057151054002589149417216557760926613 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G019082E0LogY ^ 2) * q11EdgeS001G019082E0LogH4)) = q11EdgeS001G019082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082E0LogY ^ 2) 3 2 q11EdgeS001G019082E0LogH4 q11EdgeS001G019082E0LogH3 q11EdgeS001G019082E0LogH4_exact hBridge32
theorem q11EdgeS001G019082E0LogH2_exact : hsum (q11EdgeS001G019082E0LogY ^ 2) 2 4 = q11EdgeS001G019082E0LogH2 := by
  have hBridge1 : q11EdgeS001G019082E0LogY = N3.frac (-305654240263) (1893369015289) := rfl
  have hInt2 : (1893369015289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893369015289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3584846228056437515753521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305654240263 : Int) * (-305654240263 : Int) * (3584846228056437515753521 : Int) = (93424514590751730309169 : Int) * 1893369015289 * 1893369015289 := rfl
  have hBridge6 : (q11EdgeS001G019082E0LogY * q11EdgeS001G019082E0LogY) = N3.frac (93424514590751730309169) (3584846228056437515753521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082E0LogY ^ 2) = (q11EdgeS001G019082E0LogY * q11EdgeS001G019082E0LogY) := pow_two q11EdgeS001G019082E0LogY
  have hBridge8 : (q11EdgeS001G019082E0LogY ^ 2) = N3.frac (93424514590751730309169) (3584846228056437515753521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082E0LogH2 = N3.frac (32532628504083572839518820571314094479926523939186752964034265923267660369248) (159630117377536575636416099194054087251863149352791367963784319778289386771865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082E0LogH3 = N3.frac (1298599262160483717877346594972775416830972906213775) (8905827877815654057151054002589149417216557760926613) := rfl
  have hInt19 : (3584846228056437515753521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8905827877815654057151054002589149417216557760926613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (31926023475507315127283219838810817450372629870558273592756863955657877354373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93424514590751730309169 : Int) * (1298599262160483717877346594972775416830972906213775 : Int) * (31926023475507315127283219838810817450372629870558273592756863955657877354373 : Int) = (121321005715251542447120146500655405910778813725695874255480393521956602975 : Int) * 3584846228056437515753521 * 8905827877815654057151054002589149417216557760926613 := rfl
  have hBridge23 : ((q11EdgeS001G019082E0LogY ^ 2) * q11EdgeS001G019082E0LogH3) = N3.frac (121321005715251542447120146500655405910778813725695874255480393521956602975) (31926023475507315127283219838810817450372629870558273592756863955657877354373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (31926023475507315127283219838810817450372629870558273592756863955657877354373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (159630117377536575636416099194054087251863149352791367963784319778289386771865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 31926023475507315127283219838810817450372629870558273592756863955657877354373 + (121321005715251542447120146500655405910778813725695874255480393521956602975 : Int) * 5) * (159630117377536575636416099194054087251863149352791367963784319778289386771865 : Int) = (32532628504083572839518820571314094479926523939186752964034265923267660369248 : Int) * 5 * 31926023475507315127283219838810817450372629870558273592756863955657877354373 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G019082E0LogY ^ 2) * q11EdgeS001G019082E0LogH3)) = N3.frac (32532628504083572839518820571314094479926523939186752964034265923267660369248) (159630117377536575636416099194054087251863149352791367963784319778289386771865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (159630117377536575636416099194054087251863149352791367963784319778289386771865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (159630117377536575636416099194054087251863149352791367963784319778289386771865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (32532628504083572839518820571314094479926523939186752964034265923267660369248 : Int) * 159630117377536575636416099194054087251863149352791367963784319778289386771865 = (32532628504083572839518820571314094479926523939186752964034265923267660369248 : Int) * 159630117377536575636416099194054087251863149352791367963784319778289386771865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G019082E0LogY ^ 2) * q11EdgeS001G019082E0LogH3)) = q11EdgeS001G019082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082E0LogY ^ 2) 2 3 q11EdgeS001G019082E0LogH3 q11EdgeS001G019082E0LogH2 q11EdgeS001G019082E0LogH3_exact hBridge32
theorem q11EdgeS001G019082E0LogH1_exact : hsum (q11EdgeS001G019082E0LogY ^ 2) 1 5 = q11EdgeS001G019082E0LogH1 := by
  have hBridge1 : q11EdgeS001G019082E0LogY = N3.frac (-305654240263) (1893369015289) := rfl
  have hInt2 : (1893369015289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893369015289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3584846228056437515753521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305654240263 : Int) * (-305654240263 : Int) * (3584846228056437515753521 : Int) = (93424514590751730309169 : Int) * 1893369015289 * 1893369015289 := rfl
  have hBridge6 : (q11EdgeS001G019082E0LogY * q11EdgeS001G019082E0LogY) = N3.frac (93424514590751730309169) (3584846228056437515753521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082E0LogY ^ 2) = (q11EdgeS001G019082E0LogY * q11EdgeS001G019082E0LogY) := pow_two q11EdgeS001G019082E0LogY
  have hBridge8 : (q11EdgeS001G019082E0LogY ^ 2) = N3.frac (93424514590751730309169) (3584846228056437515753521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082E0LogH1 = N3.frac (193789153081378052177033101900982738325241238136155853472324631575414277344250005902606543929472530467) (572249424165068372366474079461246240867458307870445941865588834647537805845244070139154329525197486665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082E0LogH2 = N3.frac (32532628504083572839518820571314094479926523939186752964034265923267660369248) (159630117377536575636416099194054087251863149352791367963784319778289386771865) := rfl
  have hInt19 : (3584846228056437515753521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (159630117377536575636416099194054087251863149352791367963784319778289386771865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (572249424165068372366474079461246240867458307870445941865588834647537805845244070139154329525197486665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93424514590751730309169 : Int) * (32532628504083572839518820571314094479926523939186752964034265923267660369248 : Int) * (572249424165068372366474079461246240867458307870445941865588834647537805845244070139154329525197486665 : Int) = (3039345026355261388208408747233991369421802179340539517128353359568342062501982522888434087740034912 : Int) * 3584846228056437515753521 * 159630117377536575636416099194054087251863149352791367963784319778289386771865 := rfl
  have hBridge23 : ((q11EdgeS001G019082E0LogY ^ 2) * q11EdgeS001G019082E0LogH2) = N3.frac (3039345026355261388208408747233991369421802179340539517128353359568342062501982522888434087740034912) (572249424165068372366474079461246240867458307870445941865588834647537805845244070139154329525197486665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (572249424165068372366474079461246240867458307870445941865588834647537805845244070139154329525197486665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (572249424165068372366474079461246240867458307870445941865588834647537805845244070139154329525197486665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 572249424165068372366474079461246240867458307870445941865588834647537805845244070139154329525197486665 + (3039345026355261388208408747233991369421802179340539517128353359568342062501982522888434087740034912 : Int) * 3) * (572249424165068372366474079461246240867458307870445941865588834647537805845244070139154329525197486665 : Int) = (193789153081378052177033101900982738325241238136155853472324631575414277344250005902606543929472530467 : Int) * 3 * 572249424165068372366474079461246240867458307870445941865588834647537805845244070139154329525197486665 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G019082E0LogY ^ 2) * q11EdgeS001G019082E0LogH2)) = N3.frac (193789153081378052177033101900982738325241238136155853472324631575414277344250005902606543929472530467) (572249424165068372366474079461246240867458307870445941865588834647537805845244070139154329525197486665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (572249424165068372366474079461246240867458307870445941865588834647537805845244070139154329525197486665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (572249424165068372366474079461246240867458307870445941865588834647537805845244070139154329525197486665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (193789153081378052177033101900982738325241238136155853472324631575414277344250005902606543929472530467 : Int) * 572249424165068372366474079461246240867458307870445941865588834647537805845244070139154329525197486665 = (193789153081378052177033101900982738325241238136155853472324631575414277344250005902606543929472530467 : Int) * 572249424165068372366474079461246240867458307870445941865588834647537805845244070139154329525197486665 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G019082E0LogY ^ 2) * q11EdgeS001G019082E0LogH2)) = q11EdgeS001G019082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082E0LogY ^ 2) 1 4 q11EdgeS001G019082E0LogH2 q11EdgeS001G019082E0LogH1 q11EdgeS001G019082E0LogH2_exact hBridge32
theorem q11EdgeS001G019082E0LogH0_exact : hsum (q11EdgeS001G019082E0LogY ^ 2) 0 6 = q11EdgeS001G019082E0LogH0 := by
  have hBridge1 : q11EdgeS001G019082E0LogY = N3.frac (-305654240263) (1893369015289) := rfl
  have hInt2 : (1893369015289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893369015289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3584846228056437515753521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305654240263 : Int) * (-305654240263 : Int) * (3584846228056437515753521 : Int) = (93424514590751730309169 : Int) * 1893369015289 * 1893369015289 := rfl
  have hBridge6 : (q11EdgeS001G019082E0LogY * q11EdgeS001G019082E0LogY) = N3.frac (93424514590751730309169) (3584846228056437515753521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082E0LogY ^ 2) = (q11EdgeS001G019082E0LogY * q11EdgeS001G019082E0LogY) := pow_two q11EdgeS001G019082E0LogY
  have hBridge8 : (q11EdgeS001G019082E0LogY ^ 2) = N3.frac (93424514590751730309169) (3584846228056437515753521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082E0LogH0 = N3.frac (2069530847285194364404191877787806740802768379437026490062224074887597792667994366803923119145277051407114061168763623506249388) (2051426189725613739931313404504165810123550554383999367301764379390716207171472855480620218193726972561324535189774572824297465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082E0LogH1 = N3.frac (193789153081378052177033101900982738325241238136155853472324631575414277344250005902606543929472530467) (572249424165068372366474079461246240867458307870445941865588834647537805845244070139154329525197486665) := rfl
  have hInt19 : (3584846228056437515753521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (572249424165068372366474079461246240867458307870445941865588834647537805845244070139154329525197486665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2051426189725613739931313404504165810123550554383999367301764379390716207171472855480620218193726972561324535189774572824297465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93424514590751730309169 : Int) * (193789153081378052177033101900982738325241238136155853472324631575414277344250005902606543929472530467 : Int) * (2051426189725613739931313404504165810123550554383999367301764379390716207171472855480620218193726972561324535189774572824297465 : Int) = (18104657559580624472878473283640930679217825053027122760459695496881585496521511323302900951550078845789525978989050681951923 : Int) * 3584846228056437515753521 * 572249424165068372366474079461246240867458307870445941865588834647537805845244070139154329525197486665 := rfl
  have hBridge23 : ((q11EdgeS001G019082E0LogY ^ 2) * q11EdgeS001G019082E0LogH1) = N3.frac (18104657559580624472878473283640930679217825053027122760459695496881585496521511323302900951550078845789525978989050681951923) (2051426189725613739931313404504165810123550554383999367301764379390716207171472855480620218193726972561324535189774572824297465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2051426189725613739931313404504165810123550554383999367301764379390716207171472855480620218193726972561324535189774572824297465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2051426189725613739931313404504165810123550554383999367301764379390716207171472855480620218193726972561324535189774572824297465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2051426189725613739931313404504165810123550554383999367301764379390716207171472855480620218193726972561324535189774572824297465 + (18104657559580624472878473283640930679217825053027122760459695496881585496521511323302900951550078845789525978989050681951923 : Int) * 1) * (2051426189725613739931313404504165810123550554383999367301764379390716207171472855480620218193726972561324535189774572824297465 : Int) = (2069530847285194364404191877787806740802768379437026490062224074887597792667994366803923119145277051407114061168763623506249388 : Int) * 1 * 2051426189725613739931313404504165810123550554383999367301764379390716207171472855480620218193726972561324535189774572824297465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G019082E0LogY ^ 2) * q11EdgeS001G019082E0LogH1)) = N3.frac (2069530847285194364404191877787806740802768379437026490062224074887597792667994366803923119145277051407114061168763623506249388) (2051426189725613739931313404504165810123550554383999367301764379390716207171472855480620218193726972561324535189774572824297465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2051426189725613739931313404504165810123550554383999367301764379390716207171472855480620218193726972561324535189774572824297465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2051426189725613739931313404504165810123550554383999367301764379390716207171472855480620218193726972561324535189774572824297465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2069530847285194364404191877787806740802768379437026490062224074887597792667994366803923119145277051407114061168763623506249388 : Int) * 2051426189725613739931313404504165810123550554383999367301764379390716207171472855480620218193726972561324535189774572824297465 = (2069530847285194364404191877787806740802768379437026490062224074887597792667994366803923119145277051407114061168763623506249388 : Int) * 2051426189725613739931313404504165810123550554383999367301764379390716207171472855480620218193726972561324535189774572824297465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G019082E0LogY ^ 2) * q11EdgeS001G019082E0LogH1)) = q11EdgeS001G019082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082E0LogY ^ 2) 0 5 q11EdgeS001G019082E0LogH1 q11EdgeS001G019082E0LogH0 q11EdgeS001G019082E0LogH1_exact hBridge32
theorem q11EdgeS001G019082E0LogP0_exact : (q11EdgeS001G019082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G019082E0LogP0 := by
  have hBridge1 : q11EdgeS001G019082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G019082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G019082E0LogP1_exact : (q11EdgeS001G019082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G019082E0LogP1 := by
  have hBridge1 : q11EdgeS001G019082E0LogP1 = N3.frac (93424514590751730309169) (3584846228056437515753521) := rfl
  have hBridge2 : q11EdgeS001G019082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G019082E0LogY = N3.frac (-305654240263) (1893369015289) := rfl
  have hInt4 : (1893369015289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1893369015289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3584846228056437515753521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-305654240263 : Int) * (-305654240263 : Int) * (3584846228056437515753521 : Int) = (93424514590751730309169 : Int) * 1893369015289 * 1893369015289 := rfl
  have hBridge8 : (q11EdgeS001G019082E0LogY * q11EdgeS001G019082E0LogY) = N3.frac (93424514590751730309169) (3584846228056437515753521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082E0LogY ^ 2) = (q11EdgeS001G019082E0LogY * q11EdgeS001G019082E0LogY) := pow_two q11EdgeS001G019082E0LogY
  have hBridge10 : (q11EdgeS001G019082E0LogY ^ 2) = N3.frac (93424514590751730309169) (3584846228056437515753521) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3584846228056437515753521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3584846228056437515753521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (93424514590751730309169 : Int) * (3584846228056437515753521 : Int) = (93424514590751730309169 : Int) * 1 * 3584846228056437515753521 := rfl
  have hBridge15 : (q11EdgeS001G019082E0LogP0 * (q11EdgeS001G019082E0LogY ^ 2)) = N3.frac (93424514590751730309169) (3584846228056437515753521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3584846228056437515753521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3584846228056437515753521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (93424514590751730309169 : Int) * 3584846228056437515753521 = (93424514590751730309169 : Int) * 3584846228056437515753521 := rfl
  have hBridge19 : (q11EdgeS001G019082E0LogP0 * (q11EdgeS001G019082E0LogY ^ 2)) = q11EdgeS001G019082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082E0LogY ^ 2) 0 q11EdgeS001G019082E0LogP0 q11EdgeS001G019082E0LogP1 q11EdgeS001G019082E0LogP0_exact hBridge19
theorem q11EdgeS001G019082E0LogP2_exact : (q11EdgeS001G019082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G019082E0LogP2 := by
  have hBridge1 : q11EdgeS001G019082E0LogP2 = N3.frac (8728139926517582946573974001009143320325470561) (12851122478810467614936585862322004931048423897441) := rfl
  have hBridge2 : q11EdgeS001G019082E0LogP1 = N3.frac (93424514590751730309169) (3584846228056437515753521) := rfl
  have hBridge3 : q11EdgeS001G019082E0LogY = N3.frac (-305654240263) (1893369015289) := rfl
  have hInt4 : (1893369015289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1893369015289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3584846228056437515753521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-305654240263 : Int) * (-305654240263 : Int) * (3584846228056437515753521 : Int) = (93424514590751730309169 : Int) * 1893369015289 * 1893369015289 := rfl
  have hBridge8 : (q11EdgeS001G019082E0LogY * q11EdgeS001G019082E0LogY) = N3.frac (93424514590751730309169) (3584846228056437515753521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082E0LogY ^ 2) = (q11EdgeS001G019082E0LogY * q11EdgeS001G019082E0LogY) := pow_two q11EdgeS001G019082E0LogY
  have hBridge10 : (q11EdgeS001G019082E0LogY ^ 2) = N3.frac (93424514590751730309169) (3584846228056437515753521) := hBridge9.trans hBridge8
  have hInt11 : (3584846228056437515753521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3584846228056437515753521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12851122478810467614936585862322004931048423897441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (93424514590751730309169 : Int) * (93424514590751730309169 : Int) * (12851122478810467614936585862322004931048423897441 : Int) = (8728139926517582946573974001009143320325470561 : Int) * 3584846228056437515753521 * 3584846228056437515753521 := rfl
  have hBridge15 : (q11EdgeS001G019082E0LogP1 * (q11EdgeS001G019082E0LogY ^ 2)) = N3.frac (8728139926517582946573974001009143320325470561) (12851122478810467614936585862322004931048423897441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12851122478810467614936585862322004931048423897441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12851122478810467614936585862322004931048423897441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8728139926517582946573974001009143320325470561 : Int) * 12851122478810467614936585862322004931048423897441 = (8728139926517582946573974001009143320325470561 : Int) * 12851122478810467614936585862322004931048423897441 := rfl
  have hBridge19 : (q11EdgeS001G019082E0LogP1 * (q11EdgeS001G019082E0LogY ^ 2)) = q11EdgeS001G019082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082E0LogY ^ 2) 1 q11EdgeS001G019082E0LogP1 q11EdgeS001G019082E0LogP2 q11EdgeS001G019082E0LogP1_exact hBridge19
theorem q11EdgeS001G019082E0LogP3_exact : (q11EdgeS001G019082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G019082E0LogP3 := by
  have hBridge1 : q11EdgeS001G019082E0LogP3 = N3.frac (815422235915064663209166780141502040338255539200944082176525937873809) (46069297944455000183669869897273906854794559697775286569634724322738639761) := rfl
  have hBridge2 : q11EdgeS001G019082E0LogP2 = N3.frac (8728139926517582946573974001009143320325470561) (12851122478810467614936585862322004931048423897441) := rfl
  have hBridge3 : q11EdgeS001G019082E0LogY = N3.frac (-305654240263) (1893369015289) := rfl
  have hInt4 : (1893369015289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1893369015289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3584846228056437515753521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-305654240263 : Int) * (-305654240263 : Int) * (3584846228056437515753521 : Int) = (93424514590751730309169 : Int) * 1893369015289 * 1893369015289 := rfl
  have hBridge8 : (q11EdgeS001G019082E0LogY * q11EdgeS001G019082E0LogY) = N3.frac (93424514590751730309169) (3584846228056437515753521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082E0LogY ^ 2) = (q11EdgeS001G019082E0LogY * q11EdgeS001G019082E0LogY) := pow_two q11EdgeS001G019082E0LogY
  have hBridge10 : (q11EdgeS001G019082E0LogY ^ 2) = N3.frac (93424514590751730309169) (3584846228056437515753521) := hBridge9.trans hBridge8
  have hInt11 : (12851122478810467614936585862322004931048423897441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3584846228056437515753521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (46069297944455000183669869897273906854794559697775286569634724322738639761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8728139926517582946573974001009143320325470561 : Int) * (93424514590751730309169 : Int) * (46069297944455000183669869897273906854794559697775286569634724322738639761 : Int) = (815422235915064663209166780141502040338255539200944082176525937873809 : Int) * 12851122478810467614936585862322004931048423897441 * 3584846228056437515753521 := rfl
  have hBridge15 : (q11EdgeS001G019082E0LogP2 * (q11EdgeS001G019082E0LogY ^ 2)) = N3.frac (815422235915064663209166780141502040338255539200944082176525937873809) (46069297944455000183669869897273906854794559697775286569634724322738639761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (46069297944455000183669869897273906854794559697775286569634724322738639761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (46069297944455000183669869897273906854794559697775286569634724322738639761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (815422235915064663209166780141502040338255539200944082176525937873809 : Int) * 46069297944455000183669869897273906854794559697775286569634724322738639761 = (815422235915064663209166780141502040338255539200944082176525937873809 : Int) * 46069297944455000183669869897273906854794559697775286569634724322738639761 := rfl
  have hBridge19 : (q11EdgeS001G019082E0LogP2 * (q11EdgeS001G019082E0LogY ^ 2)) = q11EdgeS001G019082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082E0LogY ^ 2) 2 q11EdgeS001G019082E0LogP2 q11EdgeS001G019082E0LogP3 q11EdgeS001G019082E0LogP2_exact hBridge19
theorem q11EdgeS001G019082E0LogP4_exact : (q11EdgeS001G019082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G019082E0LogP4 := by
  have hBridge1 : q11EdgeS001G019082E0LogP4 = N3.frac (76180426576870358238285946887971933435446778735578438492896658932516343285085536126077654721) (165151348965387697652662071994587659702008169659580358402767340446619857386794825436985376486348481) := rfl
  have hBridge2 : q11EdgeS001G019082E0LogP3 = N3.frac (815422235915064663209166780141502040338255539200944082176525937873809) (46069297944455000183669869897273906854794559697775286569634724322738639761) := rfl
  have hBridge3 : q11EdgeS001G019082E0LogY = N3.frac (-305654240263) (1893369015289) := rfl
  have hInt4 : (1893369015289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1893369015289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3584846228056437515753521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-305654240263 : Int) * (-305654240263 : Int) * (3584846228056437515753521 : Int) = (93424514590751730309169 : Int) * 1893369015289 * 1893369015289 := rfl
  have hBridge8 : (q11EdgeS001G019082E0LogY * q11EdgeS001G019082E0LogY) = N3.frac (93424514590751730309169) (3584846228056437515753521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082E0LogY ^ 2) = (q11EdgeS001G019082E0LogY * q11EdgeS001G019082E0LogY) := pow_two q11EdgeS001G019082E0LogY
  have hBridge10 : (q11EdgeS001G019082E0LogY ^ 2) = N3.frac (93424514590751730309169) (3584846228056437515753521) := hBridge9.trans hBridge8
  have hInt11 : (46069297944455000183669869897273906854794559697775286569634724322738639761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3584846228056437515753521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (165151348965387697652662071994587659702008169659580358402767340446619857386794825436985376486348481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (815422235915064663209166780141502040338255539200944082176525937873809 : Int) * (93424514590751730309169 : Int) * (165151348965387697652662071994587659702008169659580358402767340446619857386794825436985376486348481 : Int) = (76180426576870358238285946887971933435446778735578438492896658932516343285085536126077654721 : Int) * 46069297944455000183669869897273906854794559697775286569634724322738639761 * 3584846228056437515753521 := rfl
  have hBridge15 : (q11EdgeS001G019082E0LogP3 * (q11EdgeS001G019082E0LogY ^ 2)) = N3.frac (76180426576870358238285946887971933435446778735578438492896658932516343285085536126077654721) (165151348965387697652662071994587659702008169659580358402767340446619857386794825436985376486348481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (165151348965387697652662071994587659702008169659580358402767340446619857386794825436985376486348481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (165151348965387697652662071994587659702008169659580358402767340446619857386794825436985376486348481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (76180426576870358238285946887971933435446778735578438492896658932516343285085536126077654721 : Int) * 165151348965387697652662071994587659702008169659580358402767340446619857386794825436985376486348481 = (76180426576870358238285946887971933435446778735578438492896658932516343285085536126077654721 : Int) * 165151348965387697652662071994587659702008169659580358402767340446619857386794825436985376486348481 := rfl
  have hBridge19 : (q11EdgeS001G019082E0LogP3 * (q11EdgeS001G019082E0LogY ^ 2)) = q11EdgeS001G019082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082E0LogY ^ 2) 3 q11EdgeS001G019082E0LogP3 q11EdgeS001G019082E0LogP4 q11EdgeS001G019082E0LogP3_exact hBridge19
theorem q11EdgeS001G019082E0LogP5_exact : (q11EdgeS001G019082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G019082E0LogP5 := by
  have hBridge1 : q11EdgeS001G019082E0LogP5 = N3.frac (7117119374260515675394529200370197471777129458079372674351583038271442394480629855453556620133713353336719762436849) (592042190397002522346699395239297492099148789144011361414650614542775240164927231018938013908723513004711265567034508751601) := rfl
  have hBridge2 : q11EdgeS001G019082E0LogP4 = N3.frac (76180426576870358238285946887971933435446778735578438492896658932516343285085536126077654721) (165151348965387697652662071994587659702008169659580358402767340446619857386794825436985376486348481) := rfl
  have hBridge3 : q11EdgeS001G019082E0LogY = N3.frac (-305654240263) (1893369015289) := rfl
  have hInt4 : (1893369015289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1893369015289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3584846228056437515753521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-305654240263 : Int) * (-305654240263 : Int) * (3584846228056437515753521 : Int) = (93424514590751730309169 : Int) * 1893369015289 * 1893369015289 := rfl
  have hBridge8 : (q11EdgeS001G019082E0LogY * q11EdgeS001G019082E0LogY) = N3.frac (93424514590751730309169) (3584846228056437515753521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082E0LogY ^ 2) = (q11EdgeS001G019082E0LogY * q11EdgeS001G019082E0LogY) := pow_two q11EdgeS001G019082E0LogY
  have hBridge10 : (q11EdgeS001G019082E0LogY ^ 2) = N3.frac (93424514590751730309169) (3584846228056437515753521) := hBridge9.trans hBridge8
  have hInt11 : (165151348965387697652662071994587659702008169659580358402767340446619857386794825436985376486348481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3584846228056437515753521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (592042190397002522346699395239297492099148789144011361414650614542775240164927231018938013908723513004711265567034508751601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (76180426576870358238285946887971933435446778735578438492896658932516343285085536126077654721 : Int) * (93424514590751730309169 : Int) * (592042190397002522346699395239297492099148789144011361414650614542775240164927231018938013908723513004711265567034508751601 : Int) = (7117119374260515675394529200370197471777129458079372674351583038271442394480629855453556620133713353336719762436849 : Int) * 165151348965387697652662071994587659702008169659580358402767340446619857386794825436985376486348481 * 3584846228056437515753521 := rfl
  have hBridge15 : (q11EdgeS001G019082E0LogP4 * (q11EdgeS001G019082E0LogY ^ 2)) = N3.frac (7117119374260515675394529200370197471777129458079372674351583038271442394480629855453556620133713353336719762436849) (592042190397002522346699395239297492099148789144011361414650614542775240164927231018938013908723513004711265567034508751601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (592042190397002522346699395239297492099148789144011361414650614542775240164927231018938013908723513004711265567034508751601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (592042190397002522346699395239297492099148789144011361414650614542775240164927231018938013908723513004711265567034508751601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7117119374260515675394529200370197471777129458079372674351583038271442394480629855453556620133713353336719762436849 : Int) * 592042190397002522346699395239297492099148789144011361414650614542775240164927231018938013908723513004711265567034508751601 = (7117119374260515675394529200370197471777129458079372674351583038271442394480629855453556620133713353336719762436849 : Int) * 592042190397002522346699395239297492099148789144011361414650614542775240164927231018938013908723513004711265567034508751601 := rfl
  have hBridge19 : (q11EdgeS001G019082E0LogP4 * (q11EdgeS001G019082E0LogY ^ 2)) = q11EdgeS001G019082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082E0LogY ^ 2) 4 q11EdgeS001G019082E0LogP4 q11EdgeS001G019082E0LogP5 q11EdgeS001G019082E0LogP4_exact hBridge19
theorem q11EdgeS001G019082E0LogP6_exact : (q11EdgeS001G019082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G019082E0LogP6 := by
  have hBridge1 : q11EdgeS001G019082E0LogP6 = N3.frac (664913422824723371524425434555580247385069031179367749472392132594018784237464507153756889065495144828457963657746569438903874731608168481) (2122380213094965705188330944433596191882009394573595254575044672596144114699579523492047760545354933378513109671661277207941364945551522780530137121) := rfl
  have hBridge2 : q11EdgeS001G019082E0LogP5 = N3.frac (7117119374260515675394529200370197471777129458079372674351583038271442394480629855453556620133713353336719762436849) (592042190397002522346699395239297492099148789144011361414650614542775240164927231018938013908723513004711265567034508751601) := rfl
  have hBridge3 : q11EdgeS001G019082E0LogY = N3.frac (-305654240263) (1893369015289) := rfl
  have hInt4 : (1893369015289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1893369015289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3584846228056437515753521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-305654240263 : Int) * (-305654240263 : Int) * (3584846228056437515753521 : Int) = (93424514590751730309169 : Int) * 1893369015289 * 1893369015289 := rfl
  have hBridge8 : (q11EdgeS001G019082E0LogY * q11EdgeS001G019082E0LogY) = N3.frac (93424514590751730309169) (3584846228056437515753521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082E0LogY ^ 2) = (q11EdgeS001G019082E0LogY * q11EdgeS001G019082E0LogY) := pow_two q11EdgeS001G019082E0LogY
  have hBridge10 : (q11EdgeS001G019082E0LogY ^ 2) = N3.frac (93424514590751730309169) (3584846228056437515753521) := hBridge9.trans hBridge8
  have hInt11 : (592042190397002522346699395239297492099148789144011361414650614542775240164927231018938013908723513004711265567034508751601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3584846228056437515753521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2122380213094965705188330944433596191882009394573595254575044672596144114699579523492047760545354933378513109671661277207941364945551522780530137121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7117119374260515675394529200370197471777129458079372674351583038271442394480629855453556620133713353336719762436849 : Int) * (93424514590751730309169 : Int) * (2122380213094965705188330944433596191882009394573595254575044672596144114699579523492047760545354933378513109671661277207941364945551522780530137121 : Int) = (664913422824723371524425434555580247385069031179367749472392132594018784237464507153756889065495144828457963657746569438903874731608168481 : Int) * 592042190397002522346699395239297492099148789144011361414650614542775240164927231018938013908723513004711265567034508751601 * 3584846228056437515753521 := rfl
  have hBridge15 : (q11EdgeS001G019082E0LogP5 * (q11EdgeS001G019082E0LogY ^ 2)) = N3.frac (664913422824723371524425434555580247385069031179367749472392132594018784237464507153756889065495144828457963657746569438903874731608168481) (2122380213094965705188330944433596191882009394573595254575044672596144114699579523492047760545354933378513109671661277207941364945551522780530137121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2122380213094965705188330944433596191882009394573595254575044672596144114699579523492047760545354933378513109671661277207941364945551522780530137121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2122380213094965705188330944433596191882009394573595254575044672596144114699579523492047760545354933378513109671661277207941364945551522780530137121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (664913422824723371524425434555580247385069031179367749472392132594018784237464507153756889065495144828457963657746569438903874731608168481 : Int) * 2122380213094965705188330944433596191882009394573595254575044672596144114699579523492047760545354933378513109671661277207941364945551522780530137121 = (664913422824723371524425434555580247385069031179367749472392132594018784237464507153756889065495144828457963657746569438903874731608168481 : Int) * 2122380213094965705188330944433596191882009394573595254575044672596144114699579523492047760545354933378513109671661277207941364945551522780530137121 := rfl
  have hBridge19 : (q11EdgeS001G019082E0LogP5 * (q11EdgeS001G019082E0LogY ^ 2)) = q11EdgeS001G019082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082E0LogY ^ 2) 5 q11EdgeS001G019082E0LogP5 q11EdgeS001G019082E0LogP6 q11EdgeS001G019082E0LogP5_exact hBridge19
def q11EdgeS001G019082E0LogPositive : QI := ⟨((1928239917313 : Rat) / 1099511627776), ((1928239917543 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G019082E0LogPositive_exact : logPos q11EdgeS001G019082E0LogArgument q11EdgeS001G019082E0LogK = q11EdgeS001G019082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G019082E0LogArgument q11EdgeS001G019082E0LogK q11EdgeS001G019082E0LogDown q11EdgeS001G019082E0LogUp q11EdgeS001G019082E0LogY q11EdgeS001G019082E0LogH0 q11EdgeS001G019082E0LogP6 q11EdgeS001G019082E0LogPositive
    q11EdgeS001G019082E0LogDown_exact q11EdgeS001G019082E0LogUp_exact q11EdgeS001G019082E0LogY_exact q11EdgeS001G019082E0LogH0_exact q11EdgeS001G019082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082E0LogDown = N3.frac (793857387513) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G019082E0LogUp = N3.frac (396928693757) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G019082E0LogY = N3.frac (-305654240263) (1893369015289) := rfl
  have hBridge7 : q11EdgeS001G019082E0LogH0 = N3.frac (2069530847285194364404191877787806740802768379437026490062224074887597792667994366803923119145277051407114061168763623506249388) (2051426189725613739931313404504165810123550554383999367301764379390716207171472855480620218193726972561324535189774572824297465) := rfl
  have hBridge8 : q11EdgeS001G019082E0LogP6 = N3.frac (664913422824723371524425434555580247385069031179367749472392132594018784237464507153756889065495144828457963657746569438903874731608168481) (2122380213094965705188330944433596191882009394573595254575044672596144114699579523492047760545354933378513109671661277207941364945551522780530137121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (793857387513 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 793857387512 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G019082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1893369015289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1893369015288 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-305654240263 : Int) * 1 < (0 : Int) * 1893369015289 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 305654240262 rfl
  have hBridge16 : q11EdgeS001G019082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G019082E0LogY) = N3.frac (305654240263) (1893369015289) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-305654240263) (1893369015289))
  have hInt18 : (1893369015289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2051426189725613739931313404504165810123550554383999367301764379390716207171472855480620218193726972561324535189774572824297465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3884106784778850575874919399182498557212007860582442924045740647919296550960704480353134909344441160275354157357819111690230710920268942385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-305654240263 : Int) * (2069530847285194364404191877787806740802768379437026490062224074887597792667994366803923119145277051407114061168763623506249388 : Int) * (3884106784778850575874919399182498557212007860582442924045740647919296550960704480353134909344441160275354157357819111690230710920268942385 : Int) = (-632560878827798759540252439057707414485140331743984043471774619205836720439051609981416868470210887072490243479922955169833624921748709044 : Int) * 1893369015289 * 2051426189725613739931313404504165810123550554383999367301764379390716207171472855480620218193726972561324535189774572824297465 := rfl
  have hBridge22 : (q11EdgeS001G019082E0LogY * q11EdgeS001G019082E0LogH0) = N3.frac (-632560878827798759540252439057707414485140331743984043471774619205836720439051609981416868470210887072490243479922955169833624921748709044) (3884106784778850575874919399182498557212007860582442924045740647919296550960704480353134909344441160275354157357819111690230710920268942385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3884106784778850575874919399182498557212007860582442924045740647919296550960704480353134909344441160275354157357819111690230710920268942385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3884106784778850575874919399182498557212007860582442924045740647919296550960704480353134909344441160275354157357819111690230710920268942385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-632560878827798759540252439057707414485140331743984043471774619205836720439051609981416868470210887072490243479922955169833624921748709044 : Int) * (3884106784778850575874919399182498557212007860582442924045740647919296550960704480353134909344441160275354157357819111690230710920268942385 : Int) = (-1265121757655597519080504878115414828970280663487968086943549238411673440878103219962833736940421774144980486959845910339667249843497418088 : Int) * 1 * 3884106784778850575874919399182498557212007860582442924045740647919296550960704480353134909344441160275354157357819111690230710920268942385 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G019082E0LogY * q11EdgeS001G019082E0LogH0)) = N3.frac (-1265121757655597519080504878115414828970280663487968086943549238411673440878103219962833736940421774144980486959845910339667249843497418088) (3884106784778850575874919399182498557212007860582442924045740647919296550960704480353134909344441160275354157357819111690230710920268942385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1893369015289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2122380213094965705188330944433596191882009394573595254575044672596144114699579523492047760545354933378513109671661277207941364945551522780530137121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4018448934136473200275655638555685397672700423078455107195195603906546785627075552456486311005916335833873564370010574535952001437809469787986796982175915442969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (305654240263 : Int) * (664913422824723371524425434555580247385069031179367749472392132594018784237464507153756889065495144828457963657746569438903874731608168481 : Int) * (4018448934136473200275655638555685397672700423078455107195195603906546785627075552456486311005916335833873564370010574535952001437809469787986796982175915442969 : Int) = (203233607094161705536438144346679507561612867134939108345668136381243170914053133715509290453516290540457472343640592236442738026576617769264957750503 : Int) * 1893369015289 * 2122380213094965705188330944433596191882009394573595254575044672596144114699579523492047760545354933378513109671661277207941364945551522780530137121 := rfl
  have hBridge32 : ((-q11EdgeS001G019082E0LogY) * q11EdgeS001G019082E0LogP6) = N3.frac (203233607094161705536438144346679507561612867134939108345668136381243170914053133715509290453516290540457472343640592236442738026576617769264957750503) (4018448934136473200275655638555685397672700423078455107195195603906546785627075552456486311005916335833873564370010574535952001437809469787986796982175915442969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1893369015289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1893369015289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3584846228056437515753521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-305654240263 : Int) * (-305654240263 : Int) * (3584846228056437515753521 : Int) = (93424514590751730309169 : Int) * 1893369015289 * 1893369015289 := rfl
  have hBridge37 : (q11EdgeS001G019082E0LogY * q11EdgeS001G019082E0LogY) = N3.frac (93424514590751730309169) (3584846228056437515753521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G019082E0LogY ^ 2) = (q11EdgeS001G019082E0LogY * q11EdgeS001G019082E0LogY) := pow_two q11EdgeS001G019082E0LogY
  have hBridge39 : (q11EdgeS001G019082E0LogY ^ 2) = N3.frac (93424514590751730309169) (3584846228056437515753521) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3584846228056437515753521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3584846228056437515753521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3584846228056437515753521 - (93424514590751730309169 : Int) * 1) * (3584846228056437515753521 : Int) = (3491421713465685785444352 : Int) * 1 * 3584846228056437515753521 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G019082E0LogY ^ 2)) = N3.frac (3491421713465685785444352) (3584846228056437515753521) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4018448934136473200275655638555685397672700423078455107195195603906546785627075552456486311005916335833873564370010574535952001437809469787986796982175915442969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3584846228056437515753521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3913724319133122690508433841929222402756819443724791036788538040542449072850936165035347925310887771301336416770582566307217120788508687043672703379371383062528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3491421713465685785444352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (203233607094161705536438144346679507561612867134939108345668136381243170914053133715509290453516290540457472343640592236442738026576617769264957750503 : Int) * 3584846228056437515753521 * (3913724319133122690508433841929222402756819443724791036788538040542449072850936165035347925310887771301336416770582566307217120788508687043672703379371383062528 : Int) = (203233607094161705536438144346679507561612867134939108345668136381243170914053133715509290453516290540457472343640592236442738026576617769264957750503 : Int) * 4018448934136473200275655638555685397672700423078455107195195603906546785627075552456486311005916335833873564370010574535952001437809469787986796982175915442969 * (3491421713465685785444352 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G019082E0LogY) * q11EdgeS001G019082E0LogP6) / ((1 : Rat) - (q11EdgeS001G019082E0LogY ^ 2))) = N3.frac (203233607094161705536438144346679507561612867134939108345668136381243170914053133715509290453516290540457472343640592236442738026576617769264957750503) (3913724319133122690508433841929222402756819443724791036788538040542449072850936165035347925310887771301336416770582566307217120788508687043672703379371383062528) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3913724319133122690508433841929222402756819443724791036788538040542449072850936165035347925310887771301336416770582566307217120788508687043672703379371383062528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1956862159566561345254216920964611201378409721862395518394269020271224536425468082517673962655443885650668208385291283153608560394254343521836351689685691531264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (203233607094161705536438144346679507561612867134939108345668136381243170914053133715509290453516290540457472343640592236442738026576617769264957750503 : Int) * (1956862159566561345254216920964611201378409721862395518394269020271224536425468082517673962655443885650668208385291283153608560394254343521836351689685691531264 : Int) = (203233607094161705536438144346679507561612867134939108345668136381243170914053133715509290453516290540457472343640592236442738026576617769264957750503 : Int) * 1 * 3913724319133122690508433841929222402756819443724791036788538040542449072850936165035347925310887771301336416770582566307217120788508687043672703379371383062528 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G019082E0LogY) * q11EdgeS001G019082E0LogP6) / ((1 : Rat) - (q11EdgeS001G019082E0LogY ^ 2)))) = N3.frac (203233607094161705536438144346679507561612867134939108345668136381243170914053133715509290453516290540457472343640592236442738026576617769264957750503) (1956862159566561345254216920964611201378409721862395518394269020271224536425468082517673962655443885650668208385291283153608560394254343521836351689685691531264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS001G019082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS001G019082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G019082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G019082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((396928693757 : Int) * 1099511627776 - (793857387513 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G019082E0LogUp - q11EdgeS001G019082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (793857387513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (793857387513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (793857387513 : Int) = (1 : Int) * 1099511627776 * (793857387513 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G019082E0LogUp - q11EdgeS001G019082E0LogDown) / q11EdgeS001G019082E0LogDown) = N3.frac (1) (793857387513) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3884106784778850575874919399182498557212007860582442924045740647919296550960704480353134909344441160275354157357819111690230710920268942385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1956862159566561345254216920964611201378409721862395518394269020271224536425468082517673962655443885650668208385291283153608560394254343521836351689685691531264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2260175794299378353768620543714125937592063228751066823745380718413264339571415635307913426867037687926521780685011432042417887255363766767720986201586973718609920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1265121757655597519080504878115414828970280663487968086943549238411673440878103219962833736940421774144980486959845910339667249843497418088 : Int) * 1956862159566561345254216920964611201378409721862395518394269020271224536425468082517673962655443885650668208385291283153608560394254343521836351689685691531264 - (203233607094161705536438144346679507561612867134939108345668136381243170914053133715509290453516290540457472343640592236442738026576617769264957750503 : Int) * 3884106784778850575874919399182498557212007860582442924045740647919296550960704480353134909344441160275354157357819111690230710920268942385) * (2260175794299378353768620543714125937592063228751066823745380718413264339571415635307913426867037687926521780685011432042417887255363766767720986201586973718609920 : Int) = (-736178929377505878444288869899488609225245851072986994130037507852678507069113138922252580485280829013190614063172981983340536845713320288245024995874566835537461 : Int) * 3884106784778850575874919399182498557212007860582442924045740647919296550960704480353134909344441160275354157357819111690230710920268942385 * 1956862159566561345254216920964611201378409721862395518394269020271224536425468082517673962655443885650668208385291283153608560394254343521836351689685691531264 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G019082E0LogY * q11EdgeS001G019082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G019082E0LogY) * q11EdgeS001G019082E0LogP6) / ((1 : Rat) - (q11EdgeS001G019082E0LogY ^ 2))))) = N3.frac (-736178929377505878444288869899488609225245851072986994130037507852678507069113138922252580485280829013190614063172981983340536845713320288245024995874566835537461) (2260175794299378353768620543714125937592063228751066823745380718413264339571415635307913426867037687926521780685011432042417887255363766767720986201586973718609920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G019082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2260175794299378353768620543714125937592063228751066823745380718413264339571415635307913426867037687926521780685011432042417887255363766767720986201586973718609920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (215547160558641276718961767550861924895483324885470087408578941193891939122335017710486738859847801964428117817402976230851925588165642430088137264403054592000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-736178929377505878444288869899488609225245851072986994130037507852678507069113138922252580485280829013190614063172981983340536845713320288245024995874566835537461 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 2260175794299378353768620543714125937592063228751066823745380718413264339571415635307913426867037687926521780685011432042417887255363766767720986201586973718609920) * (215547160558641276718961767550861924895483324885470087408578941193891939122335017710486738859847801964428117817402976230851925588165642430088137264403054592000000000000000000000 : Int) = (378010226134094349859841700391027231723875529160936632930879405060172851107167957252263903170527747882262411275926496135647380975689748819683626238670220279459409171103271125467 : Int) * 2260175794299378353768620543714125937592063228751066823745380718413264339571415635307913426867037687926521780685011432042417887255363766767720986201586973718609920 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G019082E0LogY * q11EdgeS001G019082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G019082E0LogY) * q11EdgeS001G019082E0LogP6) / ((1 : Rat) - (q11EdgeS001G019082E0LogY ^ 2))))) + ((q11EdgeS001G019082E0LogK : Rat) * L2.lo)) = N3.frac (378010226134094349859841700391027231723875529160936632930879405060172851107167957252263903170527747882262411275926496135647380975689748819683626238670220279459409171103271125467) (215547160558641276718961767550861924895483324885470087408578941193891939122335017710486738859847801964428117817402976230851925588165642430088137264403054592000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3884106784778850575874919399182498557212007860582442924045740647919296550960704480353134909344441160275354157357819111690230710920268942385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1956862159566561345254216920964611201378409721862395518394269020271224536425468082517673962655443885650668208385291283153608560394254343521836351689685691531264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2260175794299378353768620543714125937592063228751066823745380718413264339571415635307913426867037687926521780685011432042417887255363766767720986201586973718609920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1265121757655597519080504878115414828970280663487968086943549238411673440878103219962833736940421774144980486959845910339667249843497418088 : Int) * 1956862159566561345254216920964611201378409721862395518394269020271224536425468082517673962655443885650668208385291283153608560394254343521836351689685691531264 + (203233607094161705536438144346679507561612867134939108345668136381243170914053133715509290453516290540457472343640592236442738026576617769264957750503 : Int) * 3884106784778850575874919399182498557212007860582442924045740647919296550960704480353134909344441160275354157357819111690230710920268942385) * (2260175794299378353768620543714125937592063228751066823745380718413264339571415635307913426867037687926521780685011432042417887255363766767720986201586973718609920 : Int) = (-736178928908036246056775330110316495784416188605661271048328167574185112028441414110789841602454368065567982914716220869530768779530595446853037948872514431875531 : Int) * 3884106784778850575874919399182498557212007860582442924045740647919296550960704480353134909344441160275354157357819111690230710920268942385 * 1956862159566561345254216920964611201378409721862395518394269020271224536425468082517673962655443885650668208385291283153608560394254343521836351689685691531264 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G019082E0LogY * q11EdgeS001G019082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G019082E0LogY) * q11EdgeS001G019082E0LogP6) / ((1 : Rat) - (q11EdgeS001G019082E0LogY ^ 2))))) = N3.frac (-736178928908036246056775330110316495784416188605661271048328167574185112028441414110789841602454368065567982914716220869530768779530595446853037948872514431875531) (2260175794299378353768620543714125937592063228751066823745380718413264339571415635307913426867037687926521780685011432042417887255363766767720986201586973718609920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2260175794299378353768620543714125937592063228751066823745380718413264339571415635307913426867037687926521780685011432042417887255363766767720986201586973718609920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (793857387513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2260175794299378353768620543714125937592063228751066823745380718413264339571415635307913426867037687926521780685011432042417887255363766767720986201586973718609920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-736178928908036246056775330110316495784416188605661271048328167574185112028441414110789841602454368065567982914716220869530768779530595446853037948872514431875531 : Int) * 793857387513 + (1 : Int) * 2260175794299378353768620543714125937592063228751066823745380718413264339571415635307913426867037687926521780685011432042417887255363766767720986201586973718609920) * (2260175794299378353768620543714125937592063228751066823745380718413264339571415635307913426867037687926521780685011432042417887255363766767720986201586973718609920 : Int) = (-736178928905189165674516663645744157368437555997440640230246628182942348407592564338638063789251187015249425119255281697576512420346670167092417546343561558751691 : Int) * 2260175794299378353768620543714125937592063228751066823745380718413264339571415635307913426867037687926521780685011432042417887255363766767720986201586973718609920 * 793857387513 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G019082E0LogY * q11EdgeS001G019082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G019082E0LogY) * q11EdgeS001G019082E0LogP6) / ((1 : Rat) - (q11EdgeS001G019082E0LogY ^ 2))))) + ((q11EdgeS001G019082E0LogUp - q11EdgeS001G019082E0LogDown) / q11EdgeS001G019082E0LogDown)) = N3.frac (-736178928905189165674516663645744157368437555997440640230246628182942348407592564338638063789251187015249425119255281697576512420346670167092417546343561558751691) (2260175794299378353768620543714125937592063228751066823745380718413264339571415635307913426867037687926521780685011432042417887255363766767720986201586973718609920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G019082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2260175794299378353768620543714125937592063228751066823745380718413264339571415635307913426867037687926521780685011432042417887255363766767720986201586973718609920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (215547160558641276718961767550861924895483324885470087408578941193891939122335017710486738859847801964428117817402976230851925588165642430088137264403054592000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-736178928905189165674516663645744157368437555997440640230246628182942348407592564338638063789251187015249425119255281697576512420346670167092417546343561558751691 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 2260175794299378353768620543714125937592063228751066823745380718413264339571415635307913426867037687926521780685011432042417887255363766767720986201586973718609920) * (215547160558641276718961767550861924895483324885470087408578941193891939122335017710486738859847801964428117817402976230851925588165642430088137264403054592000000000000000000000 : Int) = (378010226179137981678284305756460217689424440895201839431177625633215659557176036470065408232129757550981219376104147860419222956378004551006855180711340482199976660594234195493 : Int) * 2260175794299378353768620543714125937592063228751066823745380718413264339571415635307913426867037687926521780685011432042417887255363766767720986201586973718609920 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G019082E0LogY * q11EdgeS001G019082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G019082E0LogY) * q11EdgeS001G019082E0LogP6) / ((1 : Rat) - (q11EdgeS001G019082E0LogY ^ 2))))) + ((q11EdgeS001G019082E0LogUp - q11EdgeS001G019082E0LogDown) / q11EdgeS001G019082E0LogDown)) + ((q11EdgeS001G019082E0LogK : Rat) * L2.hi)) = N3.frac (378010226179137981678284305756460217689424440895201839431177625633215659557176036470065408232129757550981219376104147860419222956378004551006855180711340482199976660594234195493) (215547160558641276718961767550861924895483324885470087408578941193891939122335017710486738859847801964428117817402976230851925588165642430088137264403054592000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (215547160558641276718961767550861924895483324885470087408578941193891939122335017710486738859847801964428117817402976230851925588165642430088137264403054592000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1928239917313 : Int) * 215547160558641276718961767550861924895483324885470087408578941193891939122335017710486738859847801964428117817402976230851925588165642430088137264403054592000000000000000000000 ≤ (378010226134094349859841700391027231723875529160936632930879405060172851107167957252263903170527747882262411275926496135647380975689748819683626238670220279459409171103271125467 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25543957759394849139722675114747086625636206766680338321820554856620158312128524058261827348007752011381928855804160460503558346244412999938172342195643742980536960480698171392 rfl
  have hInt115 : (378010226134094349859841700391027231723875529160936632930879405060172851107167957252263903170527747882262411275926496135647380975689748819683626238670220279459409171103271125467 : Int) * 1099511627776 < ((1928239917313 : Int)+1) * 215547160558641276718961767550861924895483324885470087408578941193891939122335017710486738859847801964428117817402976230851925588165642430088137264403054592000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 190003202799246427579239092436114838269847118118789749086758386337271780810206493652224911511840049953046188961598815770348367241921229430149964922207410849019463039519301828607 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G019082E0LogY * q11EdgeS001G019082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G019082E0LogY) * q11EdgeS001G019082E0LogP6) / ((1 : Rat) - (q11EdgeS001G019082E0LogY ^ 2))))) + ((q11EdgeS001G019082E0LogK : Rat) * L2.lo))) = N3.frac (1928239917313) 1099511627776 := root129_rdn_cert (1928239917313 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (215547160558641276718961767550861924895483324885470087408578941193891939122335017710486738859847801964428117817402976230851925588165642430088137264403054592000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1928239917543 : Int)-1) * 215547160558641276718961767550861924895483324885470087408578941193891939122335017710486738859847801964428117817402976230851925588165642430088137264403054592000000000000000000000 < (378010226179137981678284305756460217689424440895201839431177625633215659557176036470065408232129757550981219376104147860419222956378004551006855180711340482199976660594234195493 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 191241131469198403075091627992213283847239162417703053459832845654316800413499134701527433568768304810246871351624521991808614609677060973701172835656638775175115726670232813567 rfl
  have hInt119 : (378010226179137981678284305756460217689424440895201839431177625633215659557176036470065408232129757550981219376104147860419222956378004551006855180711340482199976660594234195493 : Int) * 1099511627776 ≤ (1928239917543 : Int) * 215547160558641276718961767550861924895483324885470087408578941193891939122335017710486738859847801964428117817402976230851925588165642430088137264403054592000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24306029089442873643870139558648641048244162467767033948746095539575138708835883008959305291079497154181246465778454239043310978488581456386964428746415816824884273329767186432 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G019082E0LogY * q11EdgeS001G019082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G019082E0LogY) * q11EdgeS001G019082E0LogP6) / ((1 : Rat) - (q11EdgeS001G019082E0LogY ^ 2))))) + ((q11EdgeS001G019082E0LogUp - q11EdgeS001G019082E0LogDown) / q11EdgeS001G019082E0LogDown)) + ((q11EdgeS001G019082E0LogK : Rat) * L2.hi))) = N3.frac (1928239917543) 1099511627776 := root129_rup_cert (1928239917543 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G019082E0LogPositive.lo = N3.frac (1928239917313) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G019082E0LogPositive.hi = N3.frac (1928239917543) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1928239917313 : Int) * 1099511627776 = (1928239917313 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G019082E0LogY * q11EdgeS001G019082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G019082E0LogY) * q11EdgeS001G019082E0LogP6) / ((1 : Rat) - (q11EdgeS001G019082E0LogY ^ 2))))) + ((q11EdgeS001G019082E0LogK : Rat) * L2.lo))) = q11EdgeS001G019082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1928239917543 : Int) * 1099511627776 = (1928239917543 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G019082E0LogY * q11EdgeS001G019082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G019082E0LogY) * q11EdgeS001G019082E0LogP6) / ((1 : Rat) - (q11EdgeS001G019082E0LogY ^ 2))))) + ((q11EdgeS001G019082E0LogUp - q11EdgeS001G019082E0LogDown) / q11EdgeS001G019082E0LogDown)) + ((q11EdgeS001G019082E0LogK : Rat) * L2.hi))) = q11EdgeS001G019082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G019082E0LogValue : QI := ⟨((1928239917313 : Rat) / 1099511627776), ((1928239917543 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G019082E0LogValue_exact : logI q11EdgeS001G019082E0LogArgument = q11EdgeS001G019082E0LogValue := by
  refine q11LogI082_exact q11EdgeS001G019082E0LogArgument q11EdgeS001G019082E0LogK q11EdgeS001G019082E0LogPositive q11EdgeS001G019082E0LogValue q11EdgeS001G019082E0LogK_exact q11EdgeS001G019082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082E0LogArgument = N3.frac (566424824823707979656465920319237728150961) (98064005410494004120506671053674025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98064005410494004120506671053674025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98064005410494004120506671053674024999999 rfl
  have hInt7 : (0 : Int) * 98064005410494004120506671053674025000000 < (566424824823707979656465920319237728150961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 566424824823707979656465920319237728150960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G019082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G019082E0LogPositive.lo = N3.frac (1928239917313) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G019082E0LogPositive.hi = N3.frac (1928239917543) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G019082E0LogValue.lo = N3.frac (1928239917313) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G019082E0LogValue.hi = N3.frac (1928239917543) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1928239917313 : Int) * 1099511627776 = (1928239917313 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G019082E0LogPositive.lo = q11EdgeS001G019082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1928239917543 : Int) * 1099511627776 = (1928239917543 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G019082E0LogPositive.hi = q11EdgeS001G019082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G019082E0AtanMagnitude : Rat := ((751902110295853174969 : Rat) / 32680902012500000000)
def q11EdgeS001G019082E0AtanReduced : Rat := ((32680902012500000000 : Rat) / 751902110295853174969)
def q11EdgeS001G019082E0AtanRatio : Rat := ((32680902012500000000 : Rat) / 751902110295853174969)
def q11EdgeS001G019082E0AtanDown : Rat := ((47789507805 : Rat) / 1099511627776)
def q11EdgeS001G019082E0AtanUp : Rat := ((23894753903 : Rat) / 549755813888)
def q11EdgeS001G019082E0AtanIndex : Nat := 0
theorem q11EdgeS001G019082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G019082E0AtanArgument = q11EdgeS001G019082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS001G019082E0AtanArgument = N3.frac (751902110295853174969) (32680902012500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (32680902012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32680902012499999999 rfl
  have hInt5 : (0 : Int) * 32680902012500000000 ≤ (751902110295853174969 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 751902110295853174969 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G019082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G019082E0AtanMagnitude = N3.frac (751902110295853174969) (32680902012500000000) := rfl
  have hInt8 : (32680902012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32680902012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (751902110295853174969 : Int) * 32680902012500000000 = (751902110295853174969 : Int) * 32680902012500000000 := rfl
  have hBridge11 : q11EdgeS001G019082E0AtanArgument = q11EdgeS001G019082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G019082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS001G019082E0AtanMagnitude = q11EdgeS001G019082E0AtanReduced := by
  have hBridge1 : q11EdgeS001G019082E0AtanMagnitude = N3.frac (751902110295853174969) (32680902012500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (32680902012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32680902012499999999 rfl
  have hInt5 : (1 : Int) * 32680902012500000000 < (751902110295853174969 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 719221208283353174968 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G019082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (32680902012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (751902110295853174969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (751902110295853174969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 32680902012500000000 * (751902110295853174969 : Int) = (32680902012500000000 : Int) * 1 * (751902110295853174969 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G019082E0AtanMagnitude) = N3.frac (32680902012500000000) (751902110295853174969) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G019082E0AtanReduced = N3.frac (32680902012500000000) (751902110295853174969) := rfl
  have hInt14 : (751902110295853174969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (751902110295853174969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (32680902012500000000 : Int) * 751902110295853174969 = (32680902012500000000 : Int) * 751902110295853174969 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G019082E0AtanMagnitude) = q11EdgeS001G019082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G019082E0AtanIndex_exact : atIdx q11EdgeS001G019082E0AtanReduced = q11EdgeS001G019082E0AtanIndex := by
  have hBridge1 : q11EdgeS001G019082E0AtanReduced = N3.frac (32680902012500000000) (751902110295853174969) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (751902110295853174969 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 751902110295853174968 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (32680902012500000000 : Int) * 8 < (1 : Int) * 751902110295853174969 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 490454894195853174968 rfl
  have hBridge13 : q11EdgeS001G019082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G019082E0AtanIndex]
theorem q11EdgeS001G019082E0AtanRatio_exact : (q11EdgeS001G019082E0AtanReduced - (q11EdgeS001G019082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS001G019082E0AtanReduced * ((q11EdgeS001G019082E0AtanIndex : Rat) / 4)) = q11EdgeS001G019082E0AtanRatio := by
  have hBridge1 : q11EdgeS001G019082E0AtanReduced = N3.frac (32680902012500000000) (751902110295853174969) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G019082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G019082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G019082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G019082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (751902110295853174969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (751902110295853174969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((32680902012500000000 : Int) * 1 - (0 : Int) * 751902110295853174969) * (751902110295853174969 : Int) = (32680902012500000000 : Int) * 751902110295853174969 * 1 := rfl
  have hBridge16 : (q11EdgeS001G019082E0AtanReduced - ((q11EdgeS001G019082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (32680902012500000000) (751902110295853174969) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (751902110295853174969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (32680902012500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 751902110295853174969 * 1 := rfl
  have hBridge22 : (q11EdgeS001G019082E0AtanReduced * ((q11EdgeS001G019082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G019082E0AtanReduced * ((q11EdgeS001G019082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (751902110295853174969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (751902110295853174969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (32680902012500000000 : Int) * 1 * (751902110295853174969 : Int) = (32680902012500000000 : Int) * 751902110295853174969 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G019082E0AtanReduced - ((q11EdgeS001G019082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G019082E0AtanReduced * ((q11EdgeS001G019082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (32680902012500000000) (751902110295853174969) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G019082E0AtanRatio = N3.frac (32680902012500000000) (751902110295853174969) := rfl
  have hInt35 : (751902110295853174969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (751902110295853174969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (32680902012500000000 : Int) * 751902110295853174969 = (32680902012500000000 : Int) * 751902110295853174969 := rfl
  have hBridge38 : ((q11EdgeS001G019082E0AtanReduced - ((q11EdgeS001G019082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G019082E0AtanReduced * ((q11EdgeS001G019082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G019082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G019082E0AtanDown_exact : rdn q11EdgeS001G019082E0AtanRatio = q11EdgeS001G019082E0AtanDown := by
  have hBridge1 : q11EdgeS001G019082E0AtanRatio = N3.frac (32680902012500000000) (751902110295853174969) := rfl
  have hInt2 : 0 < (751902110295853174969 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (47789507805 : Int) * 751902110295853174969 ≤ (32680902012500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 372183134884943866955 rfl
  have hInt4 : (32680902012500000000 : Int) * 1099511627776 < ((47789507805 : Int)+1) * 751902110295853174969 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 379718975410909308013 rfl
  have hBridge5 : (rdn q11EdgeS001G019082E0AtanRatio) = N3.frac (47789507805) 1099511627776 := root129_rdn_cert (47789507805 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G019082E0AtanDown = N3.frac (47789507805) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (47789507805 : Int) * 1099511627776 = (47789507805 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G019082E0AtanRatio) = q11EdgeS001G019082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G019082E0AtanUp_exact : rup q11EdgeS001G019082E0AtanRatio = q11EdgeS001G019082E0AtanUp := by
  have hBridge1 : q11EdgeS001G019082E0AtanRatio = N3.frac (32680902012500000000) (751902110295853174969) := rfl
  have hInt2 : 0 < (751902110295853174969 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((47789507806 : Int)-1) * 751902110295853174969 < (32680902012500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 372183134884943866954 rfl
  have hInt4 : (32680902012500000000 : Int) * 1099511627776 ≤ (47789507806 : Int) * 751902110295853174969 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 379718975410909308014 rfl
  have hBridge5 : (rup q11EdgeS001G019082E0AtanRatio) = N3.frac (47789507806) 1099511627776 := root129_rup_cert (47789507806 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G019082E0AtanUp = N3.frac (23894753903) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (47789507806 : Int) * 549755813888 = (23894753903 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G019082E0AtanRatio) = q11EdgeS001G019082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G019082E0AtanH0 : Rat := ((198708174020689327375581414901628953500541592650665205986814926009832997609096975177828818938502021968664095964679062002977 : Rat) / (77 * 2 ^ 400))
def q11EdgeS001G019082E0AtanH1 : Rat := ((164284827143023189034551142301935099587384405580502966138253558773978957580547418918623896895756597 : Rat) / (231 * 2 ^ 320))
def q11EdgeS001G019082E0AtanH2 : Rat := ((135863912574873382213844142865504662112874128813975988700844792338973993877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS001G019082E0AtanH3 : Rat := ((16052932722238312910604284686103684221591049929911 : Rat) / (77 * 2 ^ 160))
def q11EdgeS001G019082E0AtanH4 : Rat := ((13277629482254723518505711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G019082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G019082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G019082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G019082E0AtanP1 : Rat := ((2283837056244155918025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G019082E0AtanP2 : Rat := ((5215911699473971802113998781106630519900625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G019082E0AtanP3 : Rat := ((11912292421356088218489455047568262476754413212560820128646265625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G019082E0AtanP4 : Rat := ((27205734856709456736509687617290820209867066675248539643936005050050527584159875390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G019082E0AtanP5 : Rat := ((62133465408106348689954291923554664838433718778700649676015285767714331506400604680397989824367652353515625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G019082E0AtanP6 : Rat := ((141902710731897695213765453682482209039559512261578580172886442997046829637135011664794386787959459140617688925486659258056640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G019082E0AtanH6_exact : hsum (-q11EdgeS001G019082E0AtanDown ^ 2) 6 0 = q11EdgeS001G019082E0AtanH6 := by
  have hBridge1 : q11EdgeS001G019082E0AtanDown = N3.frac (47789507805) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47789507805 : Int) * (47789507805 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2283837056244155918025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G019082E0AtanDown * q11EdgeS001G019082E0AtanDown) = N3.frac (2283837056244155918025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082E0AtanDown ^ 2) = (q11EdgeS001G019082E0AtanDown * q11EdgeS001G019082E0AtanDown) := pow_two q11EdgeS001G019082E0AtanDown
  have hBridge8 : (q11EdgeS001G019082E0AtanDown ^ 2) = N3.frac (2283837056244155918025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082E0AtanDown ^ 2)) = N3.frac (-2283837056244155918025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2283837056244155918025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G019082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G019082E0AtanH5_exact : hsum (-q11EdgeS001G019082E0AtanDown ^ 2) 5 1 = q11EdgeS001G019082E0AtanH5 := by
  have hBridge1 : q11EdgeS001G019082E0AtanDown = N3.frac (47789507805) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47789507805 : Int) * (47789507805 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2283837056244155918025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G019082E0AtanDown * q11EdgeS001G019082E0AtanDown) = N3.frac (2283837056244155918025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082E0AtanDown ^ 2) = (q11EdgeS001G019082E0AtanDown * q11EdgeS001G019082E0AtanDown) := pow_two q11EdgeS001G019082E0AtanDown
  have hBridge8 : (q11EdgeS001G019082E0AtanDown ^ 2) = N3.frac (2283837056244155918025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082E0AtanDown ^ 2)) = N3.frac (-2283837056244155918025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2283837056244155918025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2283837056244155918025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G019082E0AtanDown ^ 2)) * q11EdgeS001G019082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G019082E0AtanDown ^ 2)) * q11EdgeS001G019082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G019082E0AtanDown ^ 2)) * q11EdgeS001G019082E0AtanH6)) = q11EdgeS001G019082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082E0AtanDown ^ 2) 5 0 q11EdgeS001G019082E0AtanH6 q11EdgeS001G019082E0AtanH5 q11EdgeS001G019082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b8dce482a9500626 : q11EdgeS001G019082E0AtanH4 = N3.frac (13277629482254723518505711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G019082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082E0AtanH4_exact : hsum (-q11EdgeS001G019082E0AtanDown ^ 2) 4 2 = q11EdgeS001G019082E0AtanH4 := by
  have hBridge1 : q11EdgeS001G019082E0AtanDown = N3.frac (47789507805) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47789507805 : Int) * (47789507805 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2283837056244155918025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G019082E0AtanDown * q11EdgeS001G019082E0AtanDown) = N3.frac (2283837056244155918025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082E0AtanDown ^ 2) = (q11EdgeS001G019082E0AtanDown * q11EdgeS001G019082E0AtanDown) := pow_two q11EdgeS001G019082E0AtanDown
  have hBridge8 : (q11EdgeS001G019082E0AtanDown ^ 2) = N3.frac (2283837056244155918025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082E0AtanDown ^ 2)) = N3.frac (-2283837056244155918025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2283837056244155918025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082E0AtanH4 = N3.frac (13277629482254723518505711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b8dce482a9500626
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2283837056244155918025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2283837056244155918025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G019082E0AtanDown ^ 2)) * q11EdgeS001G019082E0AtanH5) = N3.frac (-2283837056244155918025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2283837056244155918025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13277629482254723518505711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G019082E0AtanDown ^ 2)) * q11EdgeS001G019082E0AtanH5)) = N3.frac (13277629482254723518505711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13277629482254723518505711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13277629482254723518505711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G019082E0AtanDown ^ 2)) * q11EdgeS001G019082E0AtanH5)) = q11EdgeS001G019082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082E0AtanDown ^ 2) 4 1 q11EdgeS001G019082E0AtanH5 q11EdgeS001G019082E0AtanH4 q11EdgeS001G019082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_58247deab6ce2b0f : q11EdgeS001G019082E0AtanH3 = N3.frac (16052932722238312910604284686103684221591049929911) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G019082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082E0AtanH3_exact : hsum (-q11EdgeS001G019082E0AtanDown ^ 2) 3 3 = q11EdgeS001G019082E0AtanH3 := by
  have hBridge1 : q11EdgeS001G019082E0AtanDown = N3.frac (47789507805) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47789507805 : Int) * (47789507805 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2283837056244155918025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G019082E0AtanDown * q11EdgeS001G019082E0AtanDown) = N3.frac (2283837056244155918025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082E0AtanDown ^ 2) = (q11EdgeS001G019082E0AtanDown * q11EdgeS001G019082E0AtanDown) := pow_two q11EdgeS001G019082E0AtanDown
  have hBridge8 : (q11EdgeS001G019082E0AtanDown ^ 2) = N3.frac (2283837056244155918025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082E0AtanDown ^ 2)) = N3.frac (-2283837056244155918025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2283837056244155918025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082E0AtanH3 = N3.frac (16052932722238312910604284686103684221591049929911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_58247deab6ce2b0f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082E0AtanH4 = N3.frac (13277629482254723518505711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b8dce482a9500626
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2283837056244155918025 : Int) * (13277629482254723518505711 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-3369326914517027090892639110775570660601148975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G019082E0AtanDown ^ 2)) * q11EdgeS001G019082E0AtanH4) = N3.frac (-3369326914517027090892639110775570660601148975) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-3369326914517027090892639110775570660601148975 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16052932722238312910604284686103684221591049929911 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G019082E0AtanDown ^ 2)) * q11EdgeS001G019082E0AtanH4)) = N3.frac (16052932722238312910604284686103684221591049929911) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16052932722238312910604284686103684221591049929911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16052932722238312910604284686103684221591049929911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G019082E0AtanDown ^ 2)) * q11EdgeS001G019082E0AtanH4)) = q11EdgeS001G019082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082E0AtanDown ^ 2) 3 2 q11EdgeS001G019082E0AtanH4 q11EdgeS001G019082E0AtanH3 q11EdgeS001G019082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0898b5c6d52f1f44 : q11EdgeS001G019082E0AtanH2 = N3.frac (135863912574873382213844142865504662112874128813975988700844792338973993877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G019082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082E0AtanH2_exact : hsum (-q11EdgeS001G019082E0AtanDown ^ 2) 2 4 = q11EdgeS001G019082E0AtanH2 := by
  have hBridge1 : q11EdgeS001G019082E0AtanDown = N3.frac (47789507805) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47789507805 : Int) * (47789507805 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2283837056244155918025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G019082E0AtanDown * q11EdgeS001G019082E0AtanDown) = N3.frac (2283837056244155918025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082E0AtanDown ^ 2) = (q11EdgeS001G019082E0AtanDown * q11EdgeS001G019082E0AtanDown) := pow_two q11EdgeS001G019082E0AtanDown
  have hBridge8 : (q11EdgeS001G019082E0AtanDown ^ 2) = N3.frac (2283837056244155918025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082E0AtanDown ^ 2)) = N3.frac (-2283837056244155918025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2283837056244155918025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082E0AtanH2 = N3.frac (135863912574873382213844142865504662112874128813975988700844792338973993877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0898b5c6d52f1f44
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082E0AtanH3 = N3.frac (16052932722238312910604284686103684221591049929911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_58247deab6ce2b0f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2283837056244155918025 : Int) * (16052932722238312910604284686103684221591049929911 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-36662282612442232813952938340012721168426249089334214903777032111545775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G019082E0AtanDown ^ 2)) * q11EdgeS001G019082E0AtanH3) = N3.frac (-36662282612442232813952938340012721168426249089334214903777032111545775) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-36662282612442232813952938340012721168426249089334214903777032111545775 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135863912574873382213844142865504662112874128813975988700844792338973993877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G019082E0AtanDown ^ 2)) * q11EdgeS001G019082E0AtanH3)) = N3.frac (135863912574873382213844142865504662112874128813975988700844792338973993877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135863912574873382213844142865504662112874128813975988700844792338973993877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135863912574873382213844142865504662112874128813975988700844792338973993877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G019082E0AtanDown ^ 2)) * q11EdgeS001G019082E0AtanH3)) = q11EdgeS001G019082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082E0AtanDown ^ 2) 2 3 q11EdgeS001G019082E0AtanH3 q11EdgeS001G019082E0AtanH2 q11EdgeS001G019082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d5083d4699f33f02 : q11EdgeS001G019082E0AtanH1 = N3.frac (164284827143023189034551142301935099587384405580502966138253558773978957580547418918623896895756597) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G019082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082E0AtanH1_exact : hsum (-q11EdgeS001G019082E0AtanDown ^ 2) 1 5 = q11EdgeS001G019082E0AtanH1 := by
  have hBridge1 : q11EdgeS001G019082E0AtanDown = N3.frac (47789507805) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47789507805 : Int) * (47789507805 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2283837056244155918025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G019082E0AtanDown * q11EdgeS001G019082E0AtanDown) = N3.frac (2283837056244155918025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082E0AtanDown ^ 2) = (q11EdgeS001G019082E0AtanDown * q11EdgeS001G019082E0AtanDown) := pow_two q11EdgeS001G019082E0AtanDown
  have hBridge8 : (q11EdgeS001G019082E0AtanDown ^ 2) = N3.frac (2283837056244155918025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082E0AtanDown ^ 2)) = N3.frac (-2283837056244155918025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2283837056244155918025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082E0AtanH1 = N3.frac (164284827143023189034551142301935099587384405580502966138253558773978957580547418918623896895756597) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d5083d4699f33f02
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082E0AtanH2 = N3.frac (135863912574873382213844142865504662112874128813975988700844792338973993877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0898b5c6d52f1f44
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2283837056244155918025 : Int) * (135863912574873382213844142865504662112874128813975988700844792338973993877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-62058207628962436621843024373471079007947546986432382556215009443987101520634477714727932786585 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G019082E0AtanDown ^ 2)) * q11EdgeS001G019082E0AtanH2) = N3.frac (-62058207628962436621843024373471079007947546986432382556215009443987101520634477714727932786585) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-62058207628962436621843024373471079007947546986432382556215009443987101520634477714727932786585 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (164284827143023189034551142301935099587384405580502966138253558773978957580547418918623896895756597 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G019082E0AtanDown ^ 2)) * q11EdgeS001G019082E0AtanH2)) = N3.frac (164284827143023189034551142301935099587384405580502966138253558773978957580547418918623896895756597) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (164284827143023189034551142301935099587384405580502966138253558773978957580547418918623896895756597 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (164284827143023189034551142301935099587384405580502966138253558773978957580547418918623896895756597 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G019082E0AtanDown ^ 2)) * q11EdgeS001G019082E0AtanH2)) = q11EdgeS001G019082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082E0AtanDown ^ 2) 1 4 q11EdgeS001G019082E0AtanH2 q11EdgeS001G019082E0AtanH1 q11EdgeS001G019082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7f3359a305abbaf3 : q11EdgeS001G019082E0AtanH0 = N3.frac (198708174020689327375581414901628953500541592650665205986814926009832997609096975177828818938502021968664095964679062002977) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G019082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082E0AtanH0_exact : hsum (-q11EdgeS001G019082E0AtanDown ^ 2) 0 6 = q11EdgeS001G019082E0AtanH0 := by
  have hBridge1 : q11EdgeS001G019082E0AtanDown = N3.frac (47789507805) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47789507805 : Int) * (47789507805 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2283837056244155918025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G019082E0AtanDown * q11EdgeS001G019082E0AtanDown) = N3.frac (2283837056244155918025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082E0AtanDown ^ 2) = (q11EdgeS001G019082E0AtanDown * q11EdgeS001G019082E0AtanDown) := pow_two q11EdgeS001G019082E0AtanDown
  have hBridge8 : (q11EdgeS001G019082E0AtanDown ^ 2) = N3.frac (2283837056244155918025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082E0AtanDown ^ 2)) = N3.frac (-2283837056244155918025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2283837056244155918025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082E0AtanH0 = N3.frac (198708174020689327375581414901628953500541592650665205986814926009832997609096975177828818938502021968664095964679062002977) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7f3359a305abbaf3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082E0AtanH1 = N3.frac (164284827143023189034551142301935099587384405580502966138253558773978957580547418918623896895756597) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d5083d4699f33f02
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2283837056244155918025 : Int) * (164284827143023189034551142301935099587384405580502966138253558773978957580547418918623896895756597 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-125066592002634027924361342602960822845753397185004501145844443796869286199796808653873264068591051900448277222494986975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G019082E0AtanDown ^ 2)) * q11EdgeS001G019082E0AtanH1) = N3.frac (-125066592002634027924361342602960822845753397185004501145844443796869286199796808653873264068591051900448277222494986975) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-125066592002634027924361342602960822845753397185004501145844443796869286199796808653873264068591051900448277222494986975 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (198708174020689327375581414901628953500541592650665205986814926009832997609096975177828818938502021968664095964679062002977 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G019082E0AtanDown ^ 2)) * q11EdgeS001G019082E0AtanH1)) = N3.frac (198708174020689327375581414901628953500541592650665205986814926009832997609096975177828818938502021968664095964679062002977) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (198708174020689327375581414901628953500541592650665205986814926009832997609096975177828818938502021968664095964679062002977 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (198708174020689327375581414901628953500541592650665205986814926009832997609096975177828818938502021968664095964679062002977 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G019082E0AtanDown ^ 2)) * q11EdgeS001G019082E0AtanH1)) = q11EdgeS001G019082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082E0AtanDown ^ 2) 0 5 q11EdgeS001G019082E0AtanH1 q11EdgeS001G019082E0AtanH0 q11EdgeS001G019082E0AtanH1_exact hBridge33
theorem q11EdgeS001G019082E0AtanP0_exact : (q11EdgeS001G019082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G019082E0AtanP0 := by
  have hBridge1 : q11EdgeS001G019082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G019082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_be192745ede37453 : q11EdgeS001G019082E0AtanP1 = N3.frac (2283837056244155918025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G019082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082E0AtanP1_exact : (q11EdgeS001G019082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G019082E0AtanP1 := by
  have hBridge1 : q11EdgeS001G019082E0AtanP1 = N3.frac (2283837056244155918025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_be192745ede37453
  have hBridge2 : q11EdgeS001G019082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G019082E0AtanDown = N3.frac (47789507805) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47789507805 : Int) * (47789507805 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2283837056244155918025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G019082E0AtanDown * q11EdgeS001G019082E0AtanDown) = N3.frac (2283837056244155918025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082E0AtanDown ^ 2) = (q11EdgeS001G019082E0AtanDown * q11EdgeS001G019082E0AtanDown) := pow_two q11EdgeS001G019082E0AtanDown
  have hBridge10 : (q11EdgeS001G019082E0AtanDown ^ 2) = N3.frac (2283837056244155918025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2283837056244155918025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2283837056244155918025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082E0AtanP0 * (q11EdgeS001G019082E0AtanDown ^ 2)) = N3.frac (2283837056244155918025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2283837056244155918025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2283837056244155918025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082E0AtanP0 * (q11EdgeS001G019082E0AtanDown ^ 2)) = q11EdgeS001G019082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082E0AtanDown ^ 2) 0 q11EdgeS001G019082E0AtanP0 q11EdgeS001G019082E0AtanP1 q11EdgeS001G019082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a60647031815d42a : q11EdgeS001G019082E0AtanP2 = N3.frac (5215911699473971802113998781106630519900625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G019082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082E0AtanP2_exact : (q11EdgeS001G019082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G019082E0AtanP2 := by
  have hBridge1 : q11EdgeS001G019082E0AtanP2 = N3.frac (5215911699473971802113998781106630519900625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a60647031815d42a
  have hBridge2 : q11EdgeS001G019082E0AtanP1 = N3.frac (2283837056244155918025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_be192745ede37453
  have hBridge3 : q11EdgeS001G019082E0AtanDown = N3.frac (47789507805) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47789507805 : Int) * (47789507805 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2283837056244155918025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G019082E0AtanDown * q11EdgeS001G019082E0AtanDown) = N3.frac (2283837056244155918025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082E0AtanDown ^ 2) = (q11EdgeS001G019082E0AtanDown * q11EdgeS001G019082E0AtanDown) := pow_two q11EdgeS001G019082E0AtanDown
  have hBridge10 : (q11EdgeS001G019082E0AtanDown ^ 2) = N3.frac (2283837056244155918025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2283837056244155918025 : Int) * (2283837056244155918025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (5215911699473971802113998781106630519900625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082E0AtanP1 * (q11EdgeS001G019082E0AtanDown ^ 2)) = N3.frac (5215911699473971802113998781106630519900625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5215911699473971802113998781106630519900625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (5215911699473971802113998781106630519900625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082E0AtanP1 * (q11EdgeS001G019082E0AtanDown ^ 2)) = q11EdgeS001G019082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082E0AtanDown ^ 2) 1 q11EdgeS001G019082E0AtanP1 q11EdgeS001G019082E0AtanP2 q11EdgeS001G019082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_30cd45f47ae3a8d3 : q11EdgeS001G019082E0AtanP3 = N3.frac (11912292421356088218489455047568262476754413212560820128646265625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G019082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082E0AtanP3_exact : (q11EdgeS001G019082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G019082E0AtanP3 := by
  have hBridge1 : q11EdgeS001G019082E0AtanP3 = N3.frac (11912292421356088218489455047568262476754413212560820128646265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_30cd45f47ae3a8d3
  have hBridge2 : q11EdgeS001G019082E0AtanP2 = N3.frac (5215911699473971802113998781106630519900625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a60647031815d42a
  have hBridge3 : q11EdgeS001G019082E0AtanDown = N3.frac (47789507805) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47789507805 : Int) * (47789507805 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2283837056244155918025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G019082E0AtanDown * q11EdgeS001G019082E0AtanDown) = N3.frac (2283837056244155918025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082E0AtanDown ^ 2) = (q11EdgeS001G019082E0AtanDown * q11EdgeS001G019082E0AtanDown) := pow_two q11EdgeS001G019082E0AtanDown
  have hBridge10 : (q11EdgeS001G019082E0AtanDown ^ 2) = N3.frac (2283837056244155918025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5215911699473971802113998781106630519900625 : Int) * (2283837056244155918025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (11912292421356088218489455047568262476754413212560820128646265625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082E0AtanP2 * (q11EdgeS001G019082E0AtanDown ^ 2)) = N3.frac (11912292421356088218489455047568262476754413212560820128646265625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11912292421356088218489455047568262476754413212560820128646265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (11912292421356088218489455047568262476754413212560820128646265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082E0AtanP2 * (q11EdgeS001G019082E0AtanDown ^ 2)) = q11EdgeS001G019082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082E0AtanDown ^ 2) 2 q11EdgeS001G019082E0AtanP2 q11EdgeS001G019082E0AtanP3 q11EdgeS001G019082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a40f94dfa863cc20 : q11EdgeS001G019082E0AtanP4 = N3.frac (27205734856709456736509687617290820209867066675248539643936005050050527584159875390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G019082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082E0AtanP4_exact : (q11EdgeS001G019082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G019082E0AtanP4 := by
  have hBridge1 : q11EdgeS001G019082E0AtanP4 = N3.frac (27205734856709456736509687617290820209867066675248539643936005050050527584159875390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a40f94dfa863cc20
  have hBridge2 : q11EdgeS001G019082E0AtanP3 = N3.frac (11912292421356088218489455047568262476754413212560820128646265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_30cd45f47ae3a8d3
  have hBridge3 : q11EdgeS001G019082E0AtanDown = N3.frac (47789507805) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47789507805 : Int) * (47789507805 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2283837056244155918025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G019082E0AtanDown * q11EdgeS001G019082E0AtanDown) = N3.frac (2283837056244155918025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082E0AtanDown ^ 2) = (q11EdgeS001G019082E0AtanDown * q11EdgeS001G019082E0AtanDown) := pow_two q11EdgeS001G019082E0AtanDown
  have hBridge10 : (q11EdgeS001G019082E0AtanDown ^ 2) = N3.frac (2283837056244155918025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11912292421356088218489455047568262476754413212560820128646265625 : Int) * (2283837056244155918025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (27205734856709456736509687617290820209867066675248539643936005050050527584159875390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082E0AtanP3 * (q11EdgeS001G019082E0AtanDown ^ 2)) = N3.frac (27205734856709456736509687617290820209867066675248539643936005050050527584159875390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27205734856709456736509687617290820209867066675248539643936005050050527584159875390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (27205734856709456736509687617290820209867066675248539643936005050050527584159875390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082E0AtanP3 * (q11EdgeS001G019082E0AtanDown ^ 2)) = q11EdgeS001G019082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082E0AtanDown ^ 2) 3 q11EdgeS001G019082E0AtanP3 q11EdgeS001G019082E0AtanP4 q11EdgeS001G019082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5e10919a2c103d8f : q11EdgeS001G019082E0AtanP5 = N3.frac (62133465408106348689954291923554664838433718778700649676015285767714331506400604680397989824367652353515625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G019082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082E0AtanP5_exact : (q11EdgeS001G019082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G019082E0AtanP5 := by
  have hBridge1 : q11EdgeS001G019082E0AtanP5 = N3.frac (62133465408106348689954291923554664838433718778700649676015285767714331506400604680397989824367652353515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5e10919a2c103d8f
  have hBridge2 : q11EdgeS001G019082E0AtanP4 = N3.frac (27205734856709456736509687617290820209867066675248539643936005050050527584159875390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a40f94dfa863cc20
  have hBridge3 : q11EdgeS001G019082E0AtanDown = N3.frac (47789507805) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47789507805 : Int) * (47789507805 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2283837056244155918025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G019082E0AtanDown * q11EdgeS001G019082E0AtanDown) = N3.frac (2283837056244155918025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082E0AtanDown ^ 2) = (q11EdgeS001G019082E0AtanDown * q11EdgeS001G019082E0AtanDown) := pow_two q11EdgeS001G019082E0AtanDown
  have hBridge10 : (q11EdgeS001G019082E0AtanDown ^ 2) = N3.frac (2283837056244155918025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (27205734856709456736509687617290820209867066675248539643936005050050527584159875390625 : Int) * (2283837056244155918025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (62133465408106348689954291923554664838433718778700649676015285767714331506400604680397989824367652353515625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082E0AtanP4 * (q11EdgeS001G019082E0AtanDown ^ 2)) = N3.frac (62133465408106348689954291923554664838433718778700649676015285767714331506400604680397989824367652353515625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (62133465408106348689954291923554664838433718778700649676015285767714331506400604680397989824367652353515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (62133465408106348689954291923554664838433718778700649676015285767714331506400604680397989824367652353515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082E0AtanP4 * (q11EdgeS001G019082E0AtanDown ^ 2)) = q11EdgeS001G019082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082E0AtanDown ^ 2) 4 q11EdgeS001G019082E0AtanP4 q11EdgeS001G019082E0AtanP5 q11EdgeS001G019082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_bb6f759e7f9de8c1 : q11EdgeS001G019082E0AtanP6 = N3.frac (141902710731897695213765453682482209039559512261578580172886442997046829637135011664794386787959459140617688925486659258056640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G019082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082E0AtanP6_exact : (q11EdgeS001G019082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G019082E0AtanP6 := by
  have hBridge1 : q11EdgeS001G019082E0AtanP6 = N3.frac (141902710731897695213765453682482209039559512261578580172886442997046829637135011664794386787959459140617688925486659258056640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_bb6f759e7f9de8c1
  have hBridge2 : q11EdgeS001G019082E0AtanP5 = N3.frac (62133465408106348689954291923554664838433718778700649676015285767714331506400604680397989824367652353515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5e10919a2c103d8f
  have hBridge3 : q11EdgeS001G019082E0AtanDown = N3.frac (47789507805) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47789507805 : Int) * (47789507805 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2283837056244155918025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G019082E0AtanDown * q11EdgeS001G019082E0AtanDown) = N3.frac (2283837056244155918025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082E0AtanDown ^ 2) = (q11EdgeS001G019082E0AtanDown * q11EdgeS001G019082E0AtanDown) := pow_two q11EdgeS001G019082E0AtanDown
  have hBridge10 : (q11EdgeS001G019082E0AtanDown ^ 2) = N3.frac (2283837056244155918025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (62133465408106348689954291923554664838433718778700649676015285767714331506400604680397989824367652353515625 : Int) * (2283837056244155918025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (141902710731897695213765453682482209039559512261578580172886442997046829637135011664794386787959459140617688925486659258056640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082E0AtanP5 * (q11EdgeS001G019082E0AtanDown ^ 2)) = N3.frac (141902710731897695213765453682482209039559512261578580172886442997046829637135011664794386787959459140617688925486659258056640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (141902710731897695213765453682482209039559512261578580172886442997046829637135011664794386787959459140617688925486659258056640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (141902710731897695213765453682482209039559512261578580172886442997046829637135011664794386787959459140617688925486659258056640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082E0AtanP5 * (q11EdgeS001G019082E0AtanDown ^ 2)) = q11EdgeS001G019082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082E0AtanDown ^ 2) 5 q11EdgeS001G019082E0AtanP5 q11EdgeS001G019082E0AtanP6 q11EdgeS001G019082E0AtanP5_exact hBridge19
def q11EdgeS001G019082E0AtanSeries : QI := ⟨((11480160063193290345120783728788960228344558936957069505339469259500437492036347506954473358836324433134412971655263112284960263129848198495445732252853277235 : Rat) / (77 * 2 ^ 520)), ((11480160063433665063829341909004808896075733896234005884103849977189840643628896301293809677872727964623566332896118070913282124134600921052450452313722777037 : Rat) / (77 * 2 ^ 520))⟩
def q11EdgeS001G019082E0AtanShifted : QI := ⟨((11480160063193290345120783728788960228344558936957069505339469259500437492036347506954473358836324433134412971655263112284960263129848198495445732252853277235 : Rat) / (77 * 2 ^ 520)), ((11480160063433665063829341909004808896075733896234005884103849977189840643628896301293809677872727964623566332896118070913282124134600921052450452313722777037 : Rat) / (77 * 2 ^ 520))⟩
def q11EdgeS001G019082E0AtanPositive : QI := ⟨((38497257181397991706341668561390618759469589020446703133450473911427979636256042360582977236331715532518068964091083981727328676350960181785699067312868821255829547316485571 : Rat) / (7343292236328125 * 2 ^ 520)), ((38497257181420915626022266985328510818592169631017620699090803941198543662411607909501944805858431032541219035432425473470554861286302282666240935785045845499748967601332797 : Rat) / (7343292236328125 * 2 ^ 520))⟩
def q11EdgeS001G019082E0AtanValue : QI := ⟨((1679349378089 : Rat) / 1099511627776), ((1679349378091 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_50b860eecb213936 : q11EdgeS001G019082E0AtanSeries.lo = N3.frac (11480160063193290345120783728788960228344558936957069505339469259500437492036347506954473358836324433134412971655263112284960263129848198495445732252853277235) (((77 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G019082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d9b4f4e21b0d375d : q11EdgeS001G019082E0AtanSeries.hi = N3.frac (11480160063433665063829341909004808896075733896234005884103849977189840643628896301293809677872727964623566332896118070913282124134600921052450452313722777037) (((77 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G019082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082E0AtanSeries_exact : atser q11EdgeS001G019082E0AtanRatio = q11EdgeS001G019082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G019082E0AtanRatio q11EdgeS001G019082E0AtanDown q11EdgeS001G019082E0AtanUp q11EdgeS001G019082E0AtanH0 q11EdgeS001G019082E0AtanP6 q11EdgeS001G019082E0AtanSeries
    q11EdgeS001G019082E0AtanDown_exact q11EdgeS001G019082E0AtanUp_exact q11EdgeS001G019082E0AtanH0_exact q11EdgeS001G019082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082E0AtanDown = N3.frac (47789507805) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G019082E0AtanUp = N3.frac (23894753903) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G019082E0AtanH0 = N3.frac (198708174020689327375581414901628953500541592650665205986814926009832997609096975177828818938502021968664095964679062002977) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7f3359a305abbaf3
  have hBridge7 : q11EdgeS001G019082E0AtanP6 = N3.frac (141902710731897695213765453682482209039559512261578580172886442997046829637135011664794386787959459140617688925486659258056640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_bb6f759e7f9de8c1
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (47789507805 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47789507805 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G019082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (47789507805 : Int) * (198708174020689327375581414901628953500541592650665205986814926009832997609096975177828818938502021968664095964679062002977 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (9496165833279030842095548193854340180528114513706095499948824633637411545986486234262741605615474193879754279527299037911348274735485 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G019082E0AtanDown * q11EdgeS001G019082E0AtanH0) = N3.frac (9496165833279030842095548193854340180528114513706095499948824633637411545986486234262741605615474193879754279527299037911348274735485) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (47789507805 : Int) * (141902710731897695213765453682482209039559512261578580172886442997046829637135011664794386787959459140617688925486659258056640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (6781460702072682167879755292198349520669670864986702758792974916986057056894368957793457391123377452624127637425606766036273336280517578125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G019082E0AtanDown * q11EdgeS001G019082E0AtanP6) = N3.frac (6781460702072682167879755292198349520669670864986702758792974916986057056894368957793457391123377452624127637425606766036273336280517578125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (6781460702072682167879755292198349520669670864986702758792974916986057056894368957793457391123377452624127637425606766036273336280517578125 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (521650823236360166759981176322949963128436220383592519907151916691235158222643765984112107009490573278779049032738982002790256636962890625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G019082E0AtanDown * q11EdgeS001G019082E0AtanP6) / (13 : Rat)) = N3.frac (521650823236360166759981176322949963128436220383592519907151916691235158222643765984112107009490573278779049032738982002790256636962890625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : ((9496165833279030842095548193854340180528114513706095499948824633637411545986486234262741605615474193879754279527299037911348274735485 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (521650823236360166759981176322949963128436220383592519907151916691235158222643765984112107009490573278779049032738982002790256636962890625 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((77 * 2 ^ 520 : Nat) : Int) : Int) = (11480160063193290345120783728788960228344558936957069505339469259500437492036347506954473358836324433134412971655263112284960263129848198495445732252853277235 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G019082E0AtanDown * q11EdgeS001G019082E0AtanH0) - ((q11EdgeS001G019082E0AtanDown * q11EdgeS001G019082E0AtanP6) / (13 : Rat))) = N3.frac (11480160063193290345120783728788960228344558936957069505339469259500437492036347506954473358836324433134412971655263112284960263129848198495445732252853277235) (((77 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt37 : ((9496165833279030842095548193854340180528114513706095499948824633637411545986486234262741605615474193879754279527299037911348274735485 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (521650823236360166759981176322949963128436220383592519907151916691235158222643765984112107009490573278779049032738982002790256636962890625 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((77 * 2 ^ 520 : Nat) : Int) : Int) = (11480160063193290425455010507188425909381660090691363827118647198573685557737742677404687725123464394687677451116811397216933814171651426925145254345138433485 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G019082E0AtanDown * q11EdgeS001G019082E0AtanH0) + ((q11EdgeS001G019082E0AtanDown * q11EdgeS001G019082E0AtanP6) / (13 : Rat))) = N3.frac (11480160063193290425455010507188425909381660090691363827118647198573685557737742677404687725123464394687677451116811397216933814171651426925145254345138433485) (((77 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((23894753903 : Int) * 1099511627776 - (47789507805 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G019082E0AtanUp - q11EdgeS001G019082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt47 : ((11480160063193290425455010507188425909381660090691363827118647198573685557737742677404687725123464394687677451116811397216933814171651426925145254345138433485 : Int) * 1099511627776 + (1 : Int) * ((77 * 2 ^ 520 : Nat) : Int)) * (((77 * 2 ^ 520 : Nat) : Int) : Int) = (11480160063433665063829341909004808896075733896234005884103849977189840643628896301293809677872727964623566332896118070913282124134600921052450452313722777037 : Int) * ((77 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G019082E0AtanDown * q11EdgeS001G019082E0AtanH0) + ((q11EdgeS001G019082E0AtanDown * q11EdgeS001G019082E0AtanP6) / (13 : Rat))) + (q11EdgeS001G019082E0AtanUp - q11EdgeS001G019082E0AtanDown)) = N3.frac (11480160063433665063829341909004808896075733896234005884103849977189840643628896301293809677872727964623566332896118070913282124134600921052450452313722777037) (((77 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G019082E0AtanSeries.lo = N3.frac (11480160063193290345120783728788960228344558936957069505339469259500437492036347506954473358836324433134412971655263112284960263129848198495445732252853277235) (((77 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_50b860eecb213936
  have hBridge52 : q11EdgeS001G019082E0AtanSeries.hi = N3.frac (11480160063433665063829341909004808896075733896234005884103849977189840643628896301293809677872727964623566332896118070913282124134600921052450452313722777037) (((77 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d9b4f4e21b0d375d
  have hInt53 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt54 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt55 : (11480160063193290345120783728788960228344558936957069505339469259500437492036347506954473358836324433134412971655263112284960263129848198495445732252853277235 : Int) * ((77 * 2 ^ 520 : Nat) : Int) = (11480160063193290345120783728788960228344558936957069505339469259500437492036347506954473358836324433134412971655263112284960263129848198495445732252853277235 : Int) * ((77 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G019082E0AtanDown * q11EdgeS001G019082E0AtanH0) - ((q11EdgeS001G019082E0AtanDown * q11EdgeS001G019082E0AtanP6) / (13 : Rat))) = q11EdgeS001G019082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt58 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt59 : (11480160063433665063829341909004808896075733896234005884103849977189840643628896301293809677872727964623566332896118070913282124134600921052450452313722777037 : Int) * ((77 * 2 ^ 520 : Nat) : Int) = (11480160063433665063829341909004808896075733896234005884103849977189840643628896301293809677872727964623566332896118070913282124134600921052450452313722777037 : Int) * ((77 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G019082E0AtanDown * q11EdgeS001G019082E0AtanH0) + ((q11EdgeS001G019082E0AtanDown * q11EdgeS001G019082E0AtanP6) / (13 : Rat))) + (q11EdgeS001G019082E0AtanUp - q11EdgeS001G019082E0AtanDown)) = q11EdgeS001G019082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_cd86a3ad7e50bd52 : q11EdgeS001G019082E0AtanShifted.lo = N3.frac (11480160063193290345120783728788960228344558936957069505339469259500437492036347506954473358836324433134412971655263112284960263129848198495445732252853277235) (((77 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G019082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1028c68d90b1063a : q11EdgeS001G019082E0AtanShifted.hi = N3.frac (11480160063433665063829341909004808896075733896234005884103849977189840643628896301293809677872727964623566332896118070913282124134600921052450452313722777037) (((77 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G019082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082E0AtanShifted_exact : atanS q11EdgeS001G019082E0AtanReduced = q11EdgeS001G019082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G019082E0AtanReduced q11EdgeS001G019082E0AtanRatio q11EdgeS001G019082E0AtanIndex q11EdgeS001G019082E0AtanSeries q11EdgeS001G019082E0AtanShifted
    q11EdgeS001G019082E0AtanIndex_exact q11EdgeS001G019082E0AtanRatio_exact q11EdgeS001G019082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082E0AtanSeries.lo = N3.frac (11480160063193290345120783728788960228344558936957069505339469259500437492036347506954473358836324433134412971655263112284960263129848198495445732252853277235) (((77 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_50b860eecb213936
  have hBridge5 : q11EdgeS001G019082E0AtanSeries.hi = N3.frac (11480160063433665063829341909004808896075733896234005884103849977189840643628896301293809677872727964623566332896118070913282124134600921052450452313722777037) (((77 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d9b4f4e21b0d375d
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt8 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt9 : ((0 : Int) * ((77 * 2 ^ 520 : Nat) : Int) + (11480160063193290345120783728788960228344558936957069505339469259500437492036347506954473358836324433134412971655263112284960263129848198495445732252853277235 : Int) * 1) * (((77 * 2 ^ 520 : Nat) : Int) : Int) = (11480160063193290345120783728788960228344558936957069505339469259500437492036347506954473358836324433134412971655263112284960263129848198495445732252853277235 : Int) * 1 * ((77 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G019082E0AtanSeries.lo) = N3.frac (11480160063193290345120783728788960228344558936957069505339469259500437492036347506954473358836324433134412971655263112284960263129848198495445732252853277235) (((77 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt13 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : ((0 : Int) * ((77 * 2 ^ 520 : Nat) : Int) + (11480160063433665063829341909004808896075733896234005884103849977189840643628896301293809677872727964623566332896118070913282124134600921052450452313722777037 : Int) * 1) * (((77 * 2 ^ 520 : Nat) : Int) : Int) = (11480160063433665063829341909004808896075733896234005884103849977189840643628896301293809677872727964623566332896118070913282124134600921052450452313722777037 : Int) * 1 * ((77 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G019082E0AtanSeries.hi) = N3.frac (11480160063433665063829341909004808896075733896234005884103849977189840643628896301293809677872727964623566332896118070913282124134600921052450452313722777037) (((77 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G019082E0AtanShifted.lo = N3.frac (11480160063193290345120783728788960228344558936957069505339469259500437492036347506954473358836324433134412971655263112284960263129848198495445732252853277235) (((77 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cd86a3ad7e50bd52
  have hBridge17 : q11EdgeS001G019082E0AtanShifted.hi = N3.frac (11480160063433665063829341909004808896075733896234005884103849977189840643628896301293809677872727964623566332896118070913282124134600921052450452313722777037) (((77 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1028c68d90b1063a
  have hInt18 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt19 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt20 : (11480160063193290345120783728788960228344558936957069505339469259500437492036347506954473358836324433134412971655263112284960263129848198495445732252853277235 : Int) * ((77 * 2 ^ 520 : Nat) : Int) = (11480160063193290345120783728788960228344558936957069505339469259500437492036347506954473358836324433134412971655263112284960263129848198495445732252853277235 : Int) * ((77 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G019082E0AtanSeries.lo) = q11EdgeS001G019082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt24 : (11480160063433665063829341909004808896075733896234005884103849977189840643628896301293809677872727964623566332896118070913282124134600921052450452313722777037 : Int) * ((77 * 2 ^ 520 : Nat) : Int) = (11480160063433665063829341909004808896075733896234005884103849977189840643628896301293809677872727964623566332896118070913282124134600921052450452313722777037 : Int) * ((77 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G019082E0AtanSeries.hi) = q11EdgeS001G019082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G019082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_84b9ad2f4c26544f : q11EdgeS001G019082E0AtanPositive.lo = N3.frac (38497257181397991706341668561390618759469589020446703133450473911427979636256042360582977236331715532518068964091083981727328676350960181785699067312868821255829547316485571) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G019082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a4aec08f2ad805ad : q11EdgeS001G019082E0AtanPositive.hi = N3.frac (38497257181420915626022266985328510818592169631017620699090803941198543662411607909501944805858431032541219035432425473470554861286302282666240935785045845499748967601332797) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G019082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082E0AtanPositive_exact : atanP q11EdgeS001G019082E0AtanMagnitude = q11EdgeS001G019082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G019082E0AtanMagnitude q11EdgeS001G019082E0AtanReduced q11EdgeS001G019082E0AtanShifted q11EdgeS001G019082E0AtanPositive
    q11EdgeS001G019082E0AtanReduced_exact q11EdgeS001G019082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082E0AtanMagnitude = N3.frac (751902110295853174969) (32680902012500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (32680902012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32680902012499999999 rfl
  have hInt7 : (1 : Int) * 32680902012500000000 < (751902110295853174969 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 719221208283353174968 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G019082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hInt9 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := rfl
  have hBridge14 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt9 hInt12 hInt10 hInt11 hInt13)
  have hInt15 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt16 : 0 < (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt17 : (0 : Int) * 2 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge18 : (0 : Rat) ≤ ((1 : Rat) / (2 : Rat)) := by simpa only [hBridge1, hBridge14] using N3.le hInt15 hInt16 hInt17
  have hInt19 : (10 : Nat) ^ 20 = 100000000000000000000 := rfl
  have hBridge20 : (10 : Rat) ^ 20 = 100000000000000000000 := by exact_mod_cast hInt19
  have hBridge21 : PI.lo = N3.frac (314159265358979323846) (100000000000000000000) := by simp only [PI, hBridge20, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : PI.hi = N3.frac (314159265358979323847) (100000000000000000000) := by simp only [PI, hBridge20, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge23 : q11EdgeS001G019082E0AtanShifted.lo = N3.frac (11480160063193290345120783728788960228344558936957069505339469259500437492036347506954473358836324433134412971655263112284960263129848198495445732252853277235) (((77 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cd86a3ad7e50bd52
  have hBridge24 : q11EdgeS001G019082E0AtanShifted.hi = N3.frac (11480160063433665063829341909004808896075733896234005884103849977189840643628896301293809677872727964623566332896118070913282124134600921052450452313722777037) (((77 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1028c68d90b1063a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt33 : ((157079632679489661923 : Int) * ((77 * 2 ^ 520 : Nat) : Int) - (11480160063433665063829341909004808896075733896234005884103849977189840643628896301293809677872727964623566332896118070913282124134600921052450452313722777037 : Int) * 100000000000000000000) * (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) = (38497257181397991706341668561390618759469589020446703133450473911427979636256042360582977236331715532518068964091083981727328676350960181785699067312868821255829547316485571 : Int) * 100000000000000000000 * ((77 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G019082E0AtanShifted.hi) = N3.frac (38497257181397991706341668561390618759469589020446703133450473911427979636256042360582977236331715532518068964091083981727328676350960181785699067312868821255829547316485571) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt42 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt43 : ((314159265358979323847 : Int) * ((77 * 2 ^ 520 : Nat) : Int) - (11480160063193290345120783728788960228344558936957069505339469259500437492036347506954473358836324433134412971655263112284960263129848198495445732252853277235 : Int) * 200000000000000000000) * (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) = (38497257181420915626022266985328510818592169631017620699090803941198543662411607909501944805858431032541219035432425473470554861286302282666240935785045845499748967601332797 : Int) * 200000000000000000000 * ((77 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G019082E0AtanShifted.lo) = N3.frac (38497257181420915626022266985328510818592169631017620699090803941198543662411607909501944805858431032541219035432425473470554861286302282666240935785045845499748967601332797) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G019082E0AtanPositive.lo = N3.frac (38497257181397991706341668561390618759469589020446703133450473911427979636256042360582977236331715532518068964091083981727328676350960181785699067312868821255829547316485571) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_84b9ad2f4c26544f
  have hBridge46 : q11EdgeS001G019082E0AtanPositive.hi = N3.frac (38497257181420915626022266985328510818592169631017620699090803941198543662411607909501944805858431032541219035432425473470554861286302282666240935785045845499748967601332797) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a4aec08f2ad805ad
  have hInt47 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt48 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt49 : (38497257181397991706341668561390618759469589020446703133450473911427979636256042360582977236331715532518068964091083981727328676350960181785699067312868821255829547316485571 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) = (38497257181397991706341668561390618759469589020446703133450473911427979636256042360582977236331715532518068964091083981727328676350960181785699067312868821255829547316485571 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G019082E0AtanShifted.hi) = q11EdgeS001G019082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt52 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt53 : (38497257181420915626022266985328510818592169631017620699090803941198543662411607909501944805858431032541219035432425473470554861286302282666240935785045845499748967601332797 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) = (38497257181420915626022266985328510818592169631017620699090803941198543662411607909501944805858431032541219035432425473470554861286302282666240935785045845499748967601332797 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G019082E0AtanShifted.lo) = q11EdgeS001G019082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G019082E0AtanValue_exact : atanI q11EdgeS001G019082E0AtanArgument = q11EdgeS001G019082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G019082E0AtanArgument q11EdgeS001G019082E0AtanMagnitude q11EdgeS001G019082E0AtanPositive q11EdgeS001G019082E0AtanValue
    q11EdgeS001G019082E0AtanMagnitude_exact q11EdgeS001G019082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082E0AtanArgument = N3.frac (751902110295853174969) (32680902012500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (32680902012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32680902012499999999 rfl
  have hInt7 : (0 : Int) * 32680902012500000000 ≤ (751902110295853174969 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 751902110295853174969 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G019082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G019082E0AtanPositive.lo = N3.frac (38497257181397991706341668561390618759469589020446703133450473911427979636256042360582977236331715532518068964091083981727328676350960181785699067312868821255829547316485571) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_84b9ad2f4c26544f
  have hBridge10 : q11EdgeS001G019082E0AtanPositive.hi = N3.frac (38497257181420915626022266985328510818592169631017620699090803941198543662411607909501944805858431032541219035432425473470554861286302282666240935785045845499748967601332797) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a4aec08f2ad805ad
  have hInt11 : 0 < ((7343292236328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt12 : (1679349378089 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) ≤ (38497257181397991706341668561390618759469589020446703133450473911427979636256042360582977236331715532518068964091083981727328676350960181785699067312868821255829547316485571 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11963402096516095871978005950038351439801855929467512481312682877920886249597379391908557070622848381137516561088469692758332142735154035878279411770561299146262809826820096 rfl
  have hInt13 : (38497257181397991706341668561390618759469589020446703133450473911427979636256042360582977236331715532518068964091083981727328676350960181785699067312868821255829547316485571 : Int) * 1099511627776 < ((1679349378089 : Int)+1) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13241705584284196527123554715534162032266287825064086397708660656419343982718614680692622640286613628924310906693742854012640732668163490632350250667633900853737190173179903 rfl
  have hBridge14 : (rdn q11EdgeS001G019082E0AtanPositive.lo) = N3.frac (1679349378089) 1099511627776 := root129_rdn_cert (1679349378089 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((7343292236328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt16 : ((1679349378091 : Int)-1) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) < (38497257181420915626022266985328510818592169631017620699090803941198543662411607909501944805858431032541219035432425473470554861286302282666240935785045845499748967601332797 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11963410658736858582608267136518875414339237458046512389178731551514772111042374810980790709016886994724600403388943565991761917920029238131503842192023566716909856564969471 rfl
  have hInt17 : (38497257181420915626022266985328510818592169631017620699090803941198543662411607909501944805858431032541219035432425473470554861286302282666240935785045845499748967601332797 : Int) * 1099511627776 ≤ (1679349378091 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13241697022063433816493293529053638057728906296485086489842611982825458121273619261620389001892575015337227064393268980779210957483288288379125820246171633283090143435030528 rfl
  have hBridge18 : (rup q11EdgeS001G019082E0AtanPositive.hi) = N3.frac (1679349378091) 1099511627776 := root129_rup_cert (1679349378091 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G019082E0AtanValue.lo = N3.frac (1679349378089) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G019082E0AtanValue.hi = N3.frac (1679349378091) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1679349378089 : Int) * 1099511627776 = (1679349378089 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G019082E0AtanPositive.lo) = q11EdgeS001G019082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1679349378091 : Int) * 1099511627776 = (1679349378091 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G019082E0AtanPositive.hi) = q11EdgeS001G019082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G019082E0 : EV := ⟨⟨((-74913572087 : Rat) / 549755813888), ((-149827143897 : Rat) / 1099511627776)⟩, ⟨((1928239917313 : Rat) / 2199023255552), ((1928239917543 : Rat) / 2199023255552)⟩, ⟨((1679349378089 : Rat) / 1099511627776), ((1679349378091 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G019082E0AtU_exact : edge q11EdgeS001G019082E0U q11EdgeS001G019082Y = q11EdgeS001G019082E0 := by
  refine q11Edge082_exact q11EdgeS001G019082E0U q11EdgeS001G019082Y q11EdgeS001G019082E0LogArgument q11EdgeS001G019082E0AtanArgument q11EdgeS001G019082E0LogValue q11EdgeS001G019082E0AtanValue q11EdgeS001G019082E0
    q11EdgeS001G019082E0LogArgument_exact q11EdgeS001G019082E0AtanArgument_exact q11EdgeS001G019082E0LogValue_exact q11EdgeS001G019082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082E0U = N3.frac (751902110295853174969) (313151729055571405000) := rfl
  have hBridge5 : q11EdgeS001G019082Y = N3.frac (6536180402500000) (62630345811114281) := rfl
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := rfl
  have hBridge11 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt13 : 0 < (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt14 : (0 : Int) * 2 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge15 : (0 : Rat) ≤ ((1 : Rat) / (2 : Rat)) := by simpa only [hBridge1, hBridge11] using N3.le hInt12 hInt13 hInt14
  have hInt16 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt17 : 0 < (313151729055571405000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 313151729055571404999 rfl
  have hInt18 : (0 : Int) * 313151729055571405000 ≤ (751902110295853174969 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 751902110295853174969 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G019082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62630345811114281 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62630345811114280 rfl
  have hInt22 : (0 : Int) * 62630345811114281 ≤ (6536180402500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6536180402500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G019082E0LogValue.lo = N3.frac (1928239917313) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G019082E0LogValue.hi = N3.frac (1928239917543) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1928239917313 : Int) * (2199023255552 : Int) = (1928239917313 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082E0LogValue.lo) = N3.frac (1928239917313) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1928239917543 : Int) * (2199023255552 : Int) = (1928239917543 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082E0LogValue.hi) = N3.frac (1928239917543) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G019082E0AtanValue.lo = N3.frac (1679349378089) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G019082E0AtanValue.hi = N3.frac (1679349378091) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1928239917313 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-270783338239 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082E0LogValue.lo) - (1 : Rat)) = N3.frac (-270783338239) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (688627934709520461346698690560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (751902110295853174969 : Int) * (-270783338239 : Int) * (688627934709520461346698690560000 : Int) = (-203602563454859894636712775339591 : Int) * 313151729055571405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G019082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082E0LogValue.lo) - (1 : Rat))) = N3.frac (-203602563454859894636712775339591) (688627934709520461346698690560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62630345811114281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2151962295967251441708433408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6536180402500000 : Int) * (1679349378089 : Int) * (2151962295967251441708433408 : Int) = (343016577937996396900703125 : Int) * 62630345811114281 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G019082Y * q11EdgeS001G019082E0AtanValue.lo) = N3.frac (343016577937996396900703125) (2151962295967251441708433408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (688627934709520461346698690560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2151962295967251441708433408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (688627934709520461346698690560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-203602563454859894636712775339591 : Int) * 2151962295967251441708433408 + (343016577937996396900703125 : Int) * 688627934709520461346698690560000) * (688627934709520461346698690560000 : Int) = (-93837258514701047628487775339591 : Int) * 688627934709520461346698690560000 * 2151962295967251441708433408 := rfl
  have hBridge57 : ((q11EdgeS001G019082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082E0AtanValue.lo)) = N3.frac (-93837258514701047628487775339591) (688627934709520461346698690560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1928239917543 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-270783338009 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082E0LogValue.hi) - (1 : Rat)) = N3.frac (-270783338009) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (688627934709520461346698690560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (751902110295853174969 : Int) * (-270783338009 : Int) * (688627934709520461346698690560000 : Int) = (-203602563281922409268666545096721 : Int) * 313151729055571405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G019082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082E0LogValue.hi) - (1 : Rat))) = N3.frac (-203602563281922409268666545096721) (688627934709520461346698690560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62630345811114281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2151962295967251441708433408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6536180402500000 : Int) * (1679349378091 : Int) * (2151962295967251441708433408 : Int) = (343016577938404908175859375 : Int) * 62630345811114281 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G019082Y * q11EdgeS001G019082E0AtanValue.hi) = N3.frac (343016577938404908175859375) (2151962295967251441708433408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (688627934709520461346698690560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2151962295967251441708433408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (688627934709520461346698690560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-203602563281922409268666545096721 : Int) * 2151962295967251441708433408 + (343016577938404908175859375 : Int) * 688627934709520461346698690560000) * (688627934709520461346698690560000 : Int) = (-93837258341632838652391545096721 : Int) * 688627934709520461346698690560000 * 2151962295967251441708433408 := rfl
  have hBridge77 : ((q11EdgeS001G019082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082E0AtanValue.hi)) = N3.frac (-93837258341632838652391545096721) (688627934709520461346698690560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (688627934709520461346698690560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-149827144174 : Int) * 688627934709520461346698690560000 ≤ (-93837258514701047628487775339591 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 430916068583720536519441209360384 rfl
  have hInt80 : (-93837258514701047628487775339591 : Int) * 1099511627776 < ((-149827144174 : Int)+1) * 688627934709520461346698690560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 257711866125799924827257481199615 rfl
  have hBridge81 : (rdn ((q11EdgeS001G019082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082E0AtanValue.lo))) = N3.frac (-149827144174) 1099511627776 := root129_rdn_cert (-149827144174 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (688627934709520461346698690560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-149827143897 : Int)-1) * 688627934709520461346698690560000 < (-93837258341632838652391545096721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 660114256340573593185876132757503 rfl
  have hInt84 : (-93837258341632838652391545096721 : Int) * 1099511627776 ≤ (-149827143897 : Int) * 688627934709520461346698690560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28513678368946868160822557802496 rfl
  have hBridge85 : (rup ((q11EdgeS001G019082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082E0AtanValue.hi))) = N3.frac (-149827143897) 1099511627776 := root129_rup_cert (-149827143897 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G019082E0.g.lo = N3.frac (-74913572087) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-149827144174 : Int) * 549755813888 = (-74913572087 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G019082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082E0AtanValue.lo))) = q11EdgeS001G019082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G019082E0.g.hi = N3.frac (-149827143897) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-149827143897 : Int) * 1099511627776 = (-149827143897 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G019082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082E0AtanValue.hi))) = q11EdgeS001G019082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G019082E0.l.lo = N3.frac (1928239917313) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1928239917313 : Int) * 2199023255552 = (1928239917313 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082E0LogValue.lo) = q11EdgeS001G019082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G019082E0.l.hi = N3.frac (1928239917543) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1928239917543 : Int) * 2199023255552 = (1928239917543 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082E0LogValue.hi) = q11EdgeS001G019082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G019082E0.a.lo = N3.frac (1679349378089) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1679349378089 : Int) * 1099511627776 = (1679349378089 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G019082E0AtanValue.lo = q11EdgeS001G019082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G019082E0.a.hi = N3.frac (1679349378091) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1679349378091 : Int) * 1099511627776 = (1679349378091 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G019082E0AtanValue.hi = q11EdgeS001G019082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G019082E0_exact : edge (q11EdgeS001G019082X) q11EdgeS001G019082Y = q11EdgeS001G019082E0 := by
  rw [q11EdgeS001G019082E0U_exact]
  exact q11EdgeS001G019082E0AtU_exact

end Li2Lean.P0.Q11Data
end
