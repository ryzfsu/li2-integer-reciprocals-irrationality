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
def q11EdgeS001G019082E2U : Rat := ((125598652184710364969 : Rat) / 313151729055571405000)
def q11EdgeS001G019082E2LogArgument : Rat := ((16843062786966476285343012502981182370961 : Rat) / 98064005410494004120506671053674025000000)
def q11EdgeS001G019082E2AtanArgument : Rat := ((125598652184710364969 : Rat) / 32680902012500000000)
theorem q11EdgeS001G019082E2U_exact : q11EdgeS001G019082X - 2 = q11EdgeS001G019082E2U := by
  have hBridge1 : q11EdgeS001G019082X = N3.frac (751902110295853174969) (313151729055571405000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751902110295853174969 : Int) * 1 - (2 : Int) * 313151729055571405000) * (313151729055571405000 : Int) = (125598652184710364969 : Int) * 313151729055571405000 * 1 := rfl
  have hBridge7 : (q11EdgeS001G019082X - (2 : Rat)) = N3.frac (125598652184710364969) (313151729055571405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G019082E2U = N3.frac (125598652184710364969) (313151729055571405000) := rfl
  have hInt9 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (125598652184710364969 : Int) * 313151729055571405000 = (125598652184710364969 : Int) * 313151729055571405000 := rfl
  have hBridge12 : (q11EdgeS001G019082X - (2 : Rat)) = q11EdgeS001G019082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G019082E2LogArgument_exact : q11EdgeS001G019082E2U ^ 2 + q11EdgeS001G019082Y ^ 2 = q11EdgeS001G019082E2LogArgument := by
  have hBridge1 : q11EdgeS001G019082E2U = N3.frac (125598652184710364969) (313151729055571405000) := rfl
  have hInt2 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (98064005410494004120506671053674025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (125598652184710364969 : Int) * (125598652184710364969 : Int) * (98064005410494004120506671053674025000000 : Int) = (15775021430615849735186762502981182370961 : Int) * 313151729055571405000 * 313151729055571405000 := rfl
  have hBridge6 : (q11EdgeS001G019082E2U * q11EdgeS001G019082E2U) = N3.frac (15775021430615849735186762502981182370961) (98064005410494004120506671053674025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082E2U ^ 2) = (q11EdgeS001G019082E2U * q11EdgeS001G019082E2U) := pow_two q11EdgeS001G019082E2U
  have hBridge8 : (q11EdgeS001G019082E2U ^ 2) = N3.frac (15775021430615849735186762502981182370961) (98064005410494004120506671053674025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((15775021430615849735186762502981182370961 : Int) * 3922560216419760164820266842146961 + (42721654254025062006250000000000 : Int) * 98064005410494004120506671053674025000000) * (98064005410494004120506671053674025000000 : Int) = (16843062786966476285343012502981182370961 : Int) * 98064005410494004120506671053674025000000 * 3922560216419760164820266842146961 := rfl
  have hBridge21 : ((q11EdgeS001G019082E2U ^ 2) + (q11EdgeS001G019082Y ^ 2)) = N3.frac (16843062786966476285343012502981182370961) (98064005410494004120506671053674025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G019082E2LogArgument = N3.frac (16843062786966476285343012502981182370961) (98064005410494004120506671053674025000000) := rfl
  have hInt23 : (98064005410494004120506671053674025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (98064005410494004120506671053674025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16843062786966476285343012502981182370961 : Int) * 98064005410494004120506671053674025000000 = (16843062786966476285343012502981182370961 : Int) * 98064005410494004120506671053674025000000 := rfl
  have hBridge26 : ((q11EdgeS001G019082E2U ^ 2) + (q11EdgeS001G019082Y ^ 2)) = q11EdgeS001G019082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G019082E2AtanArgument_exact : q11EdgeS001G019082E2U / q11EdgeS001G019082Y = q11EdgeS001G019082E2AtanArgument := by
  have hBridge1 : q11EdgeS001G019082E2U = N3.frac (125598652184710364969) (313151729055571405000) := rfl
  have hBridge2 : q11EdgeS001G019082Y = N3.frac (6536180402500000) (62630345811114281) := rfl
  have hInt3 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62630345811114281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32680902012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6536180402500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (125598652184710364969 : Int) * 62630345811114281 * (32680902012500000000 : Int) = (125598652184710364969 : Int) * 313151729055571405000 * (6536180402500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G019082E2U / q11EdgeS001G019082Y) = N3.frac (125598652184710364969) (32680902012500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G019082E2AtanArgument = N3.frac (125598652184710364969) (32680902012500000000) := rfl
  have hInt10 : (32680902012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (32680902012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (125598652184710364969 : Int) * 32680902012500000000 = (125598652184710364969 : Int) * 32680902012500000000 := rfl
  have hBridge13 : (q11EdgeS001G019082E2U / q11EdgeS001G019082Y) = q11EdgeS001G019082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G019082E2LogK : Int := -2
def q11EdgeS001G019082E2LogDown : Rat := ((755390045679 : Rat) / 1099511627776)
def q11EdgeS001G019082E2LogUp : Rat := ((47211877855 : Rat) / 68719476736)
def q11EdgeS001G019082E2LogY : Rat := ((-344121582097 : Rat) / 1854901673455)
theorem q11EdgeS001G019082E2LogK_exact : logRed q11EdgeS001G019082E2LogArgument = q11EdgeS001G019082E2LogK := by
  have hBridge1 : q11EdgeS001G019082E2LogArgument = N3.frac (16843062786966476285343012502981182370961) (98064005410494004120506671053674025000000) := rfl
  have hInt2 : (98064005410494004120506671053674025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2840928867397551983772388612817451825359 : Int) * 16843062786966476285343012502981182370961 + (487946041838527830420690533588180859317 : Int) * 98064005410494004120506671053674025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G019082E2LogArgument.num = (16843062786966476285343012502981182370961 : Int) ∧ q11EdgeS001G019082E2LogArgument.den = (98064005410494004120506671053674025000000 : Nat) := N3.canonical hInt2 (-2840928867397551983772388612817451825359) (487946041838527830420690533588180859317) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 16843062786966476285343012502981182370961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (16843062786966476285343012502981182370961 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 16843062786966476285343012502981182370961 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 98064005410494004120506671053674025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (98064005410494004120506671053674025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 98064005410494004120506671053674025000000 = 136 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (98064005410494004120506671053674025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12258000676311750515063333881709253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16843062786966476285343012502981182370961 : Int) * 8 * (12258000676311750515063333881709253125000 : Int) = (16843062786966476285343012502981182370961 : Int) * 98064005410494004120506671053674025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS001G019082E2LogArgument / pow2z (-3 : Int)) = N3.frac (16843062786966476285343012502981182370961) (12258000676311750515063333881709253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : 0 < (12258000676311750515063333881709253125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12258000676311750515063333881709253124999 rfl
  have hInt42 : (4 : Int) * 12258000676311750515063333881709253125000 < (16843062786966476285343012502981182370961 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1497185655652426795775701982106534612882 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G019082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (133 : Int) - 136 = -3 := rfl
  have he : (Nat.log2 q11EdgeS001G019082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G019082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 16843062786966476285343012502981182370961 : Int) - (Nat.log2 98064005410494004120506671053674025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS001G019082E2LogArgument (-3) he hBridge43
theorem q11EdgeS001G019082E2LogDown_exact : rdn (q11EdgeS001G019082E2LogArgument / pow2z q11EdgeS001G019082E2LogK) = q11EdgeS001G019082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS001G019082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS001G019082E2LogK]
  have hBridge9 : pow2z q11EdgeS001G019082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS001G019082E2LogArgument = N3.frac (16843062786966476285343012502981182370961) (98064005410494004120506671053674025000000) := rfl
  have hInt11 : (98064005410494004120506671053674025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24516001352623501030126667763418506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (16843062786966476285343012502981182370961 : Int) * 4 * (24516001352623501030126667763418506250000 : Int) = (16843062786966476285343012502981182370961 : Int) * 98064005410494004120506671053674025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS001G019082E2LogArgument / pow2z q11EdgeS001G019082E2LogK) = N3.frac (16843062786966476285343012502981182370961) (24516001352623501030126667763418506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (24516001352623501030126667763418506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (755390045679 : Int) * 24516001352623501030126667763418506250000 ≤ (16843062786966476285343012502981182370961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6189228004110410695597680010997189662736 rfl
  have hInt19 : (16843062786966476285343012502981182370961 : Int) * 1099511627776 < ((755390045679 : Int)+1) * 24516001352623501030126667763418506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18326773348513090334528987752421316587263 rfl
  have hBridge20 : (rdn (q11EdgeS001G019082E2LogArgument / pow2z q11EdgeS001G019082E2LogK)) = N3.frac (755390045679) 1099511627776 := root129_rdn_cert (755390045679 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS001G019082E2LogDown = N3.frac (755390045679) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (755390045679 : Int) * 1099511627776 = (755390045679 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS001G019082E2LogArgument / pow2z q11EdgeS001G019082E2LogK)) = q11EdgeS001G019082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS001G019082E2LogUp_exact : rup (q11EdgeS001G019082E2LogArgument / pow2z q11EdgeS001G019082E2LogK) = q11EdgeS001G019082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt10 : (-(-2 : Int)).toNat = 2 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 2 = 4 := rfl
  have hBridge12 : (2 : Rat) ^ 2 = 4 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-2 : Int) = ((1 : Rat) / (4 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS001G019082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS001G019082E2LogK]
  have hBridge16 : pow2z q11EdgeS001G019082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS001G019082E2LogArgument = N3.frac (16843062786966476285343012502981182370961) (98064005410494004120506671053674025000000) := rfl
  have hInt18 : (98064005410494004120506671053674025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24516001352623501030126667763418506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16843062786966476285343012502981182370961 : Int) * 4 * (24516001352623501030126667763418506250000 : Int) = (16843062786966476285343012502981182370961 : Int) * 98064005410494004120506671053674025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS001G019082E2LogArgument / pow2z q11EdgeS001G019082E2LogK) = N3.frac (16843062786966476285343012502981182370961) (24516001352623501030126667763418506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (24516001352623501030126667763418506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((755390045680 : Int)-1) * 24516001352623501030126667763418506250000 < (16843062786966476285343012502981182370961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6189228004110410695597680010997189662735 rfl
  have hInt26 : (16843062786966476285343012502981182370961 : Int) * 1099511627776 ≤ (755390045680 : Int) * 24516001352623501030126667763418506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18326773348513090334528987752421316587264 rfl
  have hBridge27 : (rup (q11EdgeS001G019082E2LogArgument / pow2z q11EdgeS001G019082E2LogK)) = N3.frac (755390045680) 1099511627776 := root129_rup_cert (755390045680 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS001G019082E2LogUp = N3.frac (47211877855) (68719476736) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (755390045680 : Int) * 68719476736 = (47211877855 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS001G019082E2LogArgument / pow2z q11EdgeS001G019082E2LogK)) = q11EdgeS001G019082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS001G019082E2LogY_exact : logCoordinate q11EdgeS001G019082E2LogDown = q11EdgeS001G019082E2LogY := by
  have hBridge1 : q11EdgeS001G019082E2LogDown = N3.frac (755390045679) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((755390045679 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-344121582097 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G019082E2LogDown - (1 : Rat)) = N3.frac (-344121582097) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((755390045679 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1854901673455 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G019082E2LogDown + (1 : Rat)) = N3.frac (1854901673455) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1854901673455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1854901673455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-344121582097 : Int) * 1099511627776 * (1854901673455 : Int) = (-344121582097 : Int) * 1099511627776 * (1854901673455 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G019082E2LogDown - (1 : Rat)) / (q11EdgeS001G019082E2LogDown + (1 : Rat))) = N3.frac (-344121582097) (1854901673455) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G019082E2LogDown = ((q11EdgeS001G019082E2LogDown - (1 : Rat)) / (q11EdgeS001G019082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G019082E2LogDown = N3.frac (-344121582097) (1854901673455) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G019082E2LogY = N3.frac (-344121582097) (1854901673455) := rfl
  have hInt23 : (1854901673455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1854901673455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-344121582097 : Int) * 1854901673455 = (-344121582097 : Int) * 1854901673455 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G019082E2LogDown = q11EdgeS001G019082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G019082E2LogH0 : Rat := ((338065269508275549425089241736374283146963729745913336586745363535527563996523733652573351573881658322789274675587484302710012 : Rat) / 334150538168616188191701039965142472122620514174405710781103612398531538518932490190615373567127571853969550659325399345703125)
def q11EdgeS001G019082E2LogH1 : Rat := ((33058119164727455332331280070174612203680096547915439668562941043116884282447141913745541418682908743 : Rat) / 97118145059023880504409664267036111749309965670742916368937737240912921091314610013477759616583203125)
def q11EdgeS001G019082E2LogH2 : Rat := ((5787925131313388704888828332799786219016646055899058495149582577792763689952 : Rat) / 28226601553297940865624564122992791652678922897138383543976947110093612703125)
def q11EdgeS001G019082E2LogH3 : Rat := ((1204232614095079464154975319175615060604715401481903 : Rat) / 8203832916747119441516774905826451610016979139483125)
def q11EdgeS001G019082E2LogH4 : Rat := ((38913039369432234766263956 : Rat) / 340625361600429785712065475)
def q11EdgeS001G019082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G019082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G019082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G019082E2LogP1 : Rat := ((118419663264942310917409 : Rat) / 3440660218186159451637025)
def q11EdgeS001G019082E2LogP2 : Rat := ((14023216647782327416756017340591020191219273281 : Rat) / 11838142737008830362939069128176697849952350850625)
def q11EdgeS001G019082E2LogP3 : Rat := ((1660624593321716335206839491291953985565344668173467525195701391448929 : Rat) / 40731026772435701104797350826829425184240869981440668894627629307494390625)
def q11EdgeS001G019082E2LogP4 : Rat := ((196650605150639416317727014403001469570041564299998136150698221343698251433883714113760504961 : Rat) / 140141623461794921362784508321841431095685376148258176578553733392370737505504487753936161062890625)
def q11EdgeS001G019082E2LogP5 : Rat := ((23287298442785849686779273928512825644953179778123304222031101236577639072056399429094695298578583395524711005766049 : Rat) / 482179708757021916582541183210883798156739558693226133883266395957476967559787143132201116258481344666622728224134775390625)
def q11EdgeS001G019082E2LogP6 : Rat := ((2757674039944915765532120202424975774094563006587934612791527576440402548740618281831120410828579349713316905986846789676496940722015247041 : Rat) / 1659016541936873846712371583777252938201057370507225924647206816346240770229416467433722844987872152767651770716845652853471325839956515840087890625)
theorem q11EdgeS001G019082E2LogH6_exact : hsum (q11EdgeS001G019082E2LogY ^ 2) 6 0 = q11EdgeS001G019082E2LogH6 := by
  have hBridge1 : q11EdgeS001G019082E2LogY = N3.frac (-344121582097) (1854901673455) := rfl
  have hInt2 : (1854901673455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1854901673455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3440660218186159451637025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-344121582097 : Int) * (-344121582097 : Int) * (3440660218186159451637025 : Int) = (118419663264942310917409 : Int) * 1854901673455 * 1854901673455 := rfl
  have hBridge6 : (q11EdgeS001G019082E2LogY * q11EdgeS001G019082E2LogY) = N3.frac (118419663264942310917409) (3440660218186159451637025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082E2LogY ^ 2) = (q11EdgeS001G019082E2LogY * q11EdgeS001G019082E2LogY) := pow_two q11EdgeS001G019082E2LogY
  have hBridge8 : (q11EdgeS001G019082E2LogY ^ 2) = N3.frac (118419663264942310917409) (3440660218186159451637025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G019082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G019082E2LogH5_exact : hsum (q11EdgeS001G019082E2LogY ^ 2) 5 1 = q11EdgeS001G019082E2LogH5 := by
  have hBridge1 : q11EdgeS001G019082E2LogY = N3.frac (-344121582097) (1854901673455) := rfl
  have hInt2 : (1854901673455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1854901673455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3440660218186159451637025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-344121582097 : Int) * (-344121582097 : Int) * (3440660218186159451637025 : Int) = (118419663264942310917409 : Int) * 1854901673455 * 1854901673455 := rfl
  have hBridge6 : (q11EdgeS001G019082E2LogY * q11EdgeS001G019082E2LogY) = N3.frac (118419663264942310917409) (3440660218186159451637025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082E2LogY ^ 2) = (q11EdgeS001G019082E2LogY * q11EdgeS001G019082E2LogY) := pow_two q11EdgeS001G019082E2LogY
  have hBridge8 : (q11EdgeS001G019082E2LogY ^ 2) = N3.frac (118419663264942310917409) (3440660218186159451637025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3440660218186159451637025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (118419663264942310917409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3440660218186159451637025 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G019082E2LogY ^ 2) * q11EdgeS001G019082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G019082E2LogY ^ 2) * q11EdgeS001G019082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G019082E2LogY ^ 2) * q11EdgeS001G019082E2LogH6)) = q11EdgeS001G019082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082E2LogY ^ 2) 5 0 q11EdgeS001G019082E2LogH6 q11EdgeS001G019082E2LogH5 q11EdgeS001G019082E2LogH6_exact hBridge32
theorem q11EdgeS001G019082E2LogH4_exact : hsum (q11EdgeS001G019082E2LogY ^ 2) 4 2 = q11EdgeS001G019082E2LogH4 := by
  have hBridge1 : q11EdgeS001G019082E2LogY = N3.frac (-344121582097) (1854901673455) := rfl
  have hInt2 : (1854901673455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1854901673455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3440660218186159451637025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-344121582097 : Int) * (-344121582097 : Int) * (3440660218186159451637025 : Int) = (118419663264942310917409 : Int) * 1854901673455 * 1854901673455 := rfl
  have hBridge6 : (q11EdgeS001G019082E2LogY * q11EdgeS001G019082E2LogY) = N3.frac (118419663264942310917409) (3440660218186159451637025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082E2LogY ^ 2) = (q11EdgeS001G019082E2LogY * q11EdgeS001G019082E2LogY) := pow_two q11EdgeS001G019082E2LogY
  have hBridge8 : (q11EdgeS001G019082E2LogY ^ 2) = N3.frac (118419663264942310917409) (3440660218186159451637025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082E2LogH4 = N3.frac (38913039369432234766263956) (340625361600429785712065475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3440660218186159451637025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37847262400047753968007275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (118419663264942310917409 : Int) * (1 : Int) * (37847262400047753968007275 : Int) = (118419663264942310917409 : Int) * 3440660218186159451637025 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G019082E2LogY ^ 2) * q11EdgeS001G019082E2LogH5) = N3.frac (118419663264942310917409) (37847262400047753968007275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37847262400047753968007275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (340625361600429785712065475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37847262400047753968007275 + (118419663264942310917409 : Int) * 9) * (340625361600429785712065475 : Int) = (38913039369432234766263956 : Int) * 9 * 37847262400047753968007275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G019082E2LogY ^ 2) * q11EdgeS001G019082E2LogH5)) = N3.frac (38913039369432234766263956) (340625361600429785712065475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (340625361600429785712065475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (340625361600429785712065475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38913039369432234766263956 : Int) * 340625361600429785712065475 = (38913039369432234766263956 : Int) * 340625361600429785712065475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G019082E2LogY ^ 2) * q11EdgeS001G019082E2LogH5)) = q11EdgeS001G019082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082E2LogY ^ 2) 4 1 q11EdgeS001G019082E2LogH5 q11EdgeS001G019082E2LogH4 q11EdgeS001G019082E2LogH5_exact hBridge32
theorem q11EdgeS001G019082E2LogH3_exact : hsum (q11EdgeS001G019082E2LogY ^ 2) 3 3 = q11EdgeS001G019082E2LogH3 := by
  have hBridge1 : q11EdgeS001G019082E2LogY = N3.frac (-344121582097) (1854901673455) := rfl
  have hInt2 : (1854901673455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1854901673455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3440660218186159451637025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-344121582097 : Int) * (-344121582097 : Int) * (3440660218186159451637025 : Int) = (118419663264942310917409 : Int) * 1854901673455 * 1854901673455 := rfl
  have hBridge6 : (q11EdgeS001G019082E2LogY * q11EdgeS001G019082E2LogY) = N3.frac (118419663264942310917409) (3440660218186159451637025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082E2LogY ^ 2) = (q11EdgeS001G019082E2LogY * q11EdgeS001G019082E2LogY) := pow_two q11EdgeS001G019082E2LogY
  have hBridge8 : (q11EdgeS001G019082E2LogY ^ 2) = N3.frac (118419663264942310917409) (3440660218186159451637025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082E2LogH3 = N3.frac (1204232614095079464154975319175615060604715401481903) (8203832916747119441516774905826451610016979139483125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082E2LogH4 = N3.frac (38913039369432234766263956) (340625361600429785712065475) := rfl
  have hInt19 : (3440660218186159451637025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (340625361600429785712065475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1171976130963874205930967843689493087145282734211875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (118419663264942310917409 : Int) * (38913039369432234766263956 : Int) * (1171976130963874205930967843689493087145282734211875 : Int) = (4608069018743608317715353640874567637061809610004 : Int) * 3440660218186159451637025 * 340625361600429785712065475 := rfl
  have hBridge23 : ((q11EdgeS001G019082E2LogY ^ 2) * q11EdgeS001G019082E2LogH4) = N3.frac (4608069018743608317715353640874567637061809610004) (1171976130963874205930967843689493087145282734211875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1171976130963874205930967843689493087145282734211875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8203832916747119441516774905826451610016979139483125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1171976130963874205930967843689493087145282734211875 + (4608069018743608317715353640874567637061809610004 : Int) * 7) * (8203832916747119441516774905826451610016979139483125 : Int) = (1204232614095079464154975319175615060604715401481903 : Int) * 7 * 1171976130963874205930967843689493087145282734211875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G019082E2LogY ^ 2) * q11EdgeS001G019082E2LogH4)) = N3.frac (1204232614095079464154975319175615060604715401481903) (8203832916747119441516774905826451610016979139483125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8203832916747119441516774905826451610016979139483125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8203832916747119441516774905826451610016979139483125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1204232614095079464154975319175615060604715401481903 : Int) * 8203832916747119441516774905826451610016979139483125 = (1204232614095079464154975319175615060604715401481903 : Int) * 8203832916747119441516774905826451610016979139483125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G019082E2LogY ^ 2) * q11EdgeS001G019082E2LogH4)) = q11EdgeS001G019082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082E2LogY ^ 2) 3 2 q11EdgeS001G019082E2LogH4 q11EdgeS001G019082E2LogH3 q11EdgeS001G019082E2LogH4_exact hBridge32
theorem q11EdgeS001G019082E2LogH2_exact : hsum (q11EdgeS001G019082E2LogY ^ 2) 2 4 = q11EdgeS001G019082E2LogH2 := by
  have hBridge1 : q11EdgeS001G019082E2LogY = N3.frac (-344121582097) (1854901673455) := rfl
  have hInt2 : (1854901673455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1854901673455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3440660218186159451637025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-344121582097 : Int) * (-344121582097 : Int) * (3440660218186159451637025 : Int) = (118419663264942310917409 : Int) * 1854901673455 * 1854901673455 := rfl
  have hBridge6 : (q11EdgeS001G019082E2LogY * q11EdgeS001G019082E2LogY) = N3.frac (118419663264942310917409) (3440660218186159451637025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082E2LogY ^ 2) = (q11EdgeS001G019082E2LogY * q11EdgeS001G019082E2LogY) := pow_two q11EdgeS001G019082E2LogY
  have hBridge8 : (q11EdgeS001G019082E2LogY ^ 2) = N3.frac (118419663264942310917409) (3440660218186159451637025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082E2LogH2 = N3.frac (5787925131313388704888828332799786219016646055899058495149582577792763689952) (28226601553297940865624564122992791652678922897138383543976947110093612703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082E2LogH3 = N3.frac (1204232614095079464154975319175615060604715401481903) (8203832916747119441516774905826451610016979139483125) := rfl
  have hInt19 : (3440660218186159451637025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8203832916747119441516774905826451610016979139483125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (28226601553297940865624564122992791652678922897138383543976947110093612703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (118419663264942310917409 : Int) * (1204232614095079464154975319175615060604715401481903 : Int) * (28226601553297940865624564122992791652678922897138383543976947110093612703125 : Int) = (142604820653800531763915508201227888480861476471381786354193155774041149327 : Int) * 3440660218186159451637025 * 8203832916747119441516774905826451610016979139483125 := rfl
  have hBridge23 : ((q11EdgeS001G019082E2LogY ^ 2) * q11EdgeS001G019082E2LogH3) = N3.frac (142604820653800531763915508201227888480861476471381786354193155774041149327) (28226601553297940865624564122992791652678922897138383543976947110093612703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (28226601553297940865624564122992791652678922897138383543976947110093612703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (28226601553297940865624564122992791652678922897138383543976947110093612703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 28226601553297940865624564122992791652678922897138383543976947110093612703125 + (142604820653800531763915508201227888480861476471381786354193155774041149327 : Int) * 5) * (28226601553297940865624564122992791652678922897138383543976947110093612703125 : Int) = (5787925131313388704888828332799786219016646055899058495149582577792763689952 : Int) * 5 * 28226601553297940865624564122992791652678922897138383543976947110093612703125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G019082E2LogY ^ 2) * q11EdgeS001G019082E2LogH3)) = N3.frac (5787925131313388704888828332799786219016646055899058495149582577792763689952) (28226601553297940865624564122992791652678922897138383543976947110093612703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (28226601553297940865624564122992791652678922897138383543976947110093612703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (28226601553297940865624564122992791652678922897138383543976947110093612703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5787925131313388704888828332799786219016646055899058495149582577792763689952 : Int) * 28226601553297940865624564122992791652678922897138383543976947110093612703125 = (5787925131313388704888828332799786219016646055899058495149582577792763689952 : Int) * 28226601553297940865624564122992791652678922897138383543976947110093612703125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G019082E2LogY ^ 2) * q11EdgeS001G019082E2LogH3)) = q11EdgeS001G019082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082E2LogY ^ 2) 2 3 q11EdgeS001G019082E2LogH3 q11EdgeS001G019082E2LogH2 q11EdgeS001G019082E2LogH3_exact hBridge32
theorem q11EdgeS001G019082E2LogH1_exact : hsum (q11EdgeS001G019082E2LogY ^ 2) 1 5 = q11EdgeS001G019082E2LogH1 := by
  have hBridge1 : q11EdgeS001G019082E2LogY = N3.frac (-344121582097) (1854901673455) := rfl
  have hInt2 : (1854901673455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1854901673455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3440660218186159451637025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-344121582097 : Int) * (-344121582097 : Int) * (3440660218186159451637025 : Int) = (118419663264942310917409 : Int) * 1854901673455 * 1854901673455 := rfl
  have hBridge6 : (q11EdgeS001G019082E2LogY * q11EdgeS001G019082E2LogY) = N3.frac (118419663264942310917409) (3440660218186159451637025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082E2LogY ^ 2) = (q11EdgeS001G019082E2LogY * q11EdgeS001G019082E2LogY) := pow_two q11EdgeS001G019082E2LogY
  have hBridge8 : (q11EdgeS001G019082E2LogY ^ 2) = N3.frac (118419663264942310917409) (3440660218186159451637025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082E2LogH1 = N3.frac (33058119164727455332331280070174612203680096547915439668562941043116884282447141913745541418682908743) (97118145059023880504409664267036111749309965670742916368937737240912921091314610013477759616583203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082E2LogH2 = N3.frac (5787925131313388704888828332799786219016646055899058495149582577792763689952) (28226601553297940865624564122992791652678922897138383543976947110093612703125) := rfl
  have hInt19 : (3440660218186159451637025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (28226601553297940865624564122992791652678922897138383543976947110093612703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (97118145059023880504409664267036111749309965670742916368937737240912921091314610013477759616583203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (118419663264942310917409 : Int) * (5787925131313388704888828332799786219016646055899058495149582577792763689952 : Int) * (97118145059023880504409664267036111749309965670742916368937737240912921091314610013477759616583203125 : Int) = (685404145052828497528058647829241620576774657667800878917028629479243918675605242586288213155174368 : Int) * 3440660218186159451637025 * 28226601553297940865624564122992791652678922897138383543976947110093612703125 := rfl
  have hBridge23 : ((q11EdgeS001G019082E2LogY ^ 2) * q11EdgeS001G019082E2LogH2) = N3.frac (685404145052828497528058647829241620576774657667800878917028629479243918675605242586288213155174368) (97118145059023880504409664267036111749309965670742916368937737240912921091314610013477759616583203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (97118145059023880504409664267036111749309965670742916368937737240912921091314610013477759616583203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (97118145059023880504409664267036111749309965670742916368937737240912921091314610013477759616583203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 97118145059023880504409664267036111749309965670742916368937737240912921091314610013477759616583203125 + (685404145052828497528058647829241620576774657667800878917028629479243918675605242586288213155174368 : Int) * 3) * (97118145059023880504409664267036111749309965670742916368937737240912921091314610013477759616583203125 : Int) = (33058119164727455332331280070174612203680096547915439668562941043116884282447141913745541418682908743 : Int) * 3 * 97118145059023880504409664267036111749309965670742916368937737240912921091314610013477759616583203125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G019082E2LogY ^ 2) * q11EdgeS001G019082E2LogH2)) = N3.frac (33058119164727455332331280070174612203680096547915439668562941043116884282447141913745541418682908743) (97118145059023880504409664267036111749309965670742916368937737240912921091314610013477759616583203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (97118145059023880504409664267036111749309965670742916368937737240912921091314610013477759616583203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (97118145059023880504409664267036111749309965670742916368937737240912921091314610013477759616583203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (33058119164727455332331280070174612203680096547915439668562941043116884282447141913745541418682908743 : Int) * 97118145059023880504409664267036111749309965670742916368937737240912921091314610013477759616583203125 = (33058119164727455332331280070174612203680096547915439668562941043116884282447141913745541418682908743 : Int) * 97118145059023880504409664267036111749309965670742916368937737240912921091314610013477759616583203125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G019082E2LogY ^ 2) * q11EdgeS001G019082E2LogH2)) = q11EdgeS001G019082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082E2LogY ^ 2) 1 4 q11EdgeS001G019082E2LogH2 q11EdgeS001G019082E2LogH1 q11EdgeS001G019082E2LogH2_exact hBridge32
theorem q11EdgeS001G019082E2LogH0_exact : hsum (q11EdgeS001G019082E2LogY ^ 2) 0 6 = q11EdgeS001G019082E2LogH0 := by
  have hBridge1 : q11EdgeS001G019082E2LogY = N3.frac (-344121582097) (1854901673455) := rfl
  have hInt2 : (1854901673455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1854901673455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3440660218186159451637025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-344121582097 : Int) * (-344121582097 : Int) * (3440660218186159451637025 : Int) = (118419663264942310917409 : Int) * 1854901673455 * 1854901673455 := rfl
  have hBridge6 : (q11EdgeS001G019082E2LogY * q11EdgeS001G019082E2LogY) = N3.frac (118419663264942310917409) (3440660218186159451637025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082E2LogY ^ 2) = (q11EdgeS001G019082E2LogY * q11EdgeS001G019082E2LogY) := pow_two q11EdgeS001G019082E2LogY
  have hBridge8 : (q11EdgeS001G019082E2LogY ^ 2) = N3.frac (118419663264942310917409) (3440660218186159451637025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082E2LogH0 = N3.frac (338065269508275549425089241736374283146963729745913336586745363535527563996523733652573351573881658322789274675587484302710012) (334150538168616188191701039965142472122620514174405710781103612398531538518932490190615373567127571853969550659325399345703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082E2LogH1 = N3.frac (33058119164727455332331280070174612203680096547915439668562941043116884282447141913745541418682908743) (97118145059023880504409664267036111749309965670742916368937737240912921091314610013477759616583203125) := rfl
  have hInt19 : (3440660218186159451637025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (97118145059023880504409664267036111749309965670742916368937737240912921091314610013477759616583203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (334150538168616188191701039965142472122620514174405710781103612398531538518932490190615373567127571853969550659325399345703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (118419663264942310917409 : Int) * (33058119164727455332331280070174612203680096547915439668562941043116884282447141913745541418682908743 : Int) * (334150538168616188191701039965142472122620514174405710781103612398531538518932490190615373567127571853969550659325399345703125 : Int) = (3914731339659361233388201771231811024343215571507625805641751136996025477591243461957978006754086468819724016262084957006887 : Int) * 3440660218186159451637025 * 97118145059023880504409664267036111749309965670742916368937737240912921091314610013477759616583203125 := rfl
  have hBridge23 : ((q11EdgeS001G019082E2LogY ^ 2) * q11EdgeS001G019082E2LogH1) = N3.frac (3914731339659361233388201771231811024343215571507625805641751136996025477591243461957978006754086468819724016262084957006887) (334150538168616188191701039965142472122620514174405710781103612398531538518932490190615373567127571853969550659325399345703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (334150538168616188191701039965142472122620514174405710781103612398531538518932490190615373567127571853969550659325399345703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (334150538168616188191701039965142472122620514174405710781103612398531538518932490190615373567127571853969550659325399345703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 334150538168616188191701039965142472122620514174405710781103612398531538518932490190615373567127571853969550659325399345703125 + (3914731339659361233388201771231811024343215571507625805641751136996025477591243461957978006754086468819724016262084957006887 : Int) * 1) * (334150538168616188191701039965142472122620514174405710781103612398531538518932490190615373567127571853969550659325399345703125 : Int) = (338065269508275549425089241736374283146963729745913336586745363535527563996523733652573351573881658322789274675587484302710012 : Int) * 1 * 334150538168616188191701039965142472122620514174405710781103612398531538518932490190615373567127571853969550659325399345703125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G019082E2LogY ^ 2) * q11EdgeS001G019082E2LogH1)) = N3.frac (338065269508275549425089241736374283146963729745913336586745363535527563996523733652573351573881658322789274675587484302710012) (334150538168616188191701039965142472122620514174405710781103612398531538518932490190615373567127571853969550659325399345703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (334150538168616188191701039965142472122620514174405710781103612398531538518932490190615373567127571853969550659325399345703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (334150538168616188191701039965142472122620514174405710781103612398531538518932490190615373567127571853969550659325399345703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (338065269508275549425089241736374283146963729745913336586745363535527563996523733652573351573881658322789274675587484302710012 : Int) * 334150538168616188191701039965142472122620514174405710781103612398531538518932490190615373567127571853969550659325399345703125 = (338065269508275549425089241736374283146963729745913336586745363535527563996523733652573351573881658322789274675587484302710012 : Int) * 334150538168616188191701039965142472122620514174405710781103612398531538518932490190615373567127571853969550659325399345703125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G019082E2LogY ^ 2) * q11EdgeS001G019082E2LogH1)) = q11EdgeS001G019082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082E2LogY ^ 2) 0 5 q11EdgeS001G019082E2LogH1 q11EdgeS001G019082E2LogH0 q11EdgeS001G019082E2LogH1_exact hBridge32
theorem q11EdgeS001G019082E2LogP0_exact : (q11EdgeS001G019082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G019082E2LogP0 := by
  have hBridge1 : q11EdgeS001G019082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G019082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G019082E2LogP1_exact : (q11EdgeS001G019082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G019082E2LogP1 := by
  have hBridge1 : q11EdgeS001G019082E2LogP1 = N3.frac (118419663264942310917409) (3440660218186159451637025) := rfl
  have hBridge2 : q11EdgeS001G019082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G019082E2LogY = N3.frac (-344121582097) (1854901673455) := rfl
  have hInt4 : (1854901673455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1854901673455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3440660218186159451637025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-344121582097 : Int) * (-344121582097 : Int) * (3440660218186159451637025 : Int) = (118419663264942310917409 : Int) * 1854901673455 * 1854901673455 := rfl
  have hBridge8 : (q11EdgeS001G019082E2LogY * q11EdgeS001G019082E2LogY) = N3.frac (118419663264942310917409) (3440660218186159451637025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082E2LogY ^ 2) = (q11EdgeS001G019082E2LogY * q11EdgeS001G019082E2LogY) := pow_two q11EdgeS001G019082E2LogY
  have hBridge10 : (q11EdgeS001G019082E2LogY ^ 2) = N3.frac (118419663264942310917409) (3440660218186159451637025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3440660218186159451637025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3440660218186159451637025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (118419663264942310917409 : Int) * (3440660218186159451637025 : Int) = (118419663264942310917409 : Int) * 1 * 3440660218186159451637025 := rfl
  have hBridge15 : (q11EdgeS001G019082E2LogP0 * (q11EdgeS001G019082E2LogY ^ 2)) = N3.frac (118419663264942310917409) (3440660218186159451637025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3440660218186159451637025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3440660218186159451637025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (118419663264942310917409 : Int) * 3440660218186159451637025 = (118419663264942310917409 : Int) * 3440660218186159451637025 := rfl
  have hBridge19 : (q11EdgeS001G019082E2LogP0 * (q11EdgeS001G019082E2LogY ^ 2)) = q11EdgeS001G019082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082E2LogY ^ 2) 0 q11EdgeS001G019082E2LogP0 q11EdgeS001G019082E2LogP1 q11EdgeS001G019082E2LogP0_exact hBridge19
theorem q11EdgeS001G019082E2LogP2_exact : (q11EdgeS001G019082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G019082E2LogP2 := by
  have hBridge1 : q11EdgeS001G019082E2LogP2 = N3.frac (14023216647782327416756017340591020191219273281) (11838142737008830362939069128176697849952350850625) := rfl
  have hBridge2 : q11EdgeS001G019082E2LogP1 = N3.frac (118419663264942310917409) (3440660218186159451637025) := rfl
  have hBridge3 : q11EdgeS001G019082E2LogY = N3.frac (-344121582097) (1854901673455) := rfl
  have hInt4 : (1854901673455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1854901673455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3440660218186159451637025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-344121582097 : Int) * (-344121582097 : Int) * (3440660218186159451637025 : Int) = (118419663264942310917409 : Int) * 1854901673455 * 1854901673455 := rfl
  have hBridge8 : (q11EdgeS001G019082E2LogY * q11EdgeS001G019082E2LogY) = N3.frac (118419663264942310917409) (3440660218186159451637025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082E2LogY ^ 2) = (q11EdgeS001G019082E2LogY * q11EdgeS001G019082E2LogY) := pow_two q11EdgeS001G019082E2LogY
  have hBridge10 : (q11EdgeS001G019082E2LogY ^ 2) = N3.frac (118419663264942310917409) (3440660218186159451637025) := hBridge9.trans hBridge8
  have hInt11 : (3440660218186159451637025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3440660218186159451637025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11838142737008830362939069128176697849952350850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (118419663264942310917409 : Int) * (118419663264942310917409 : Int) * (11838142737008830362939069128176697849952350850625 : Int) = (14023216647782327416756017340591020191219273281 : Int) * 3440660218186159451637025 * 3440660218186159451637025 := rfl
  have hBridge15 : (q11EdgeS001G019082E2LogP1 * (q11EdgeS001G019082E2LogY ^ 2)) = N3.frac (14023216647782327416756017340591020191219273281) (11838142737008830362939069128176697849952350850625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11838142737008830362939069128176697849952350850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11838142737008830362939069128176697849952350850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14023216647782327416756017340591020191219273281 : Int) * 11838142737008830362939069128176697849952350850625 = (14023216647782327416756017340591020191219273281 : Int) * 11838142737008830362939069128176697849952350850625 := rfl
  have hBridge19 : (q11EdgeS001G019082E2LogP1 * (q11EdgeS001G019082E2LogY ^ 2)) = q11EdgeS001G019082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082E2LogY ^ 2) 1 q11EdgeS001G019082E2LogP1 q11EdgeS001G019082E2LogP2 q11EdgeS001G019082E2LogP1_exact hBridge19
theorem q11EdgeS001G019082E2LogP3_exact : (q11EdgeS001G019082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G019082E2LogP3 := by
  have hBridge1 : q11EdgeS001G019082E2LogP3 = N3.frac (1660624593321716335206839491291953985565344668173467525195701391448929) (40731026772435701104797350826829425184240869981440668894627629307494390625) := rfl
  have hBridge2 : q11EdgeS001G019082E2LogP2 = N3.frac (14023216647782327416756017340591020191219273281) (11838142737008830362939069128176697849952350850625) := rfl
  have hBridge3 : q11EdgeS001G019082E2LogY = N3.frac (-344121582097) (1854901673455) := rfl
  have hInt4 : (1854901673455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1854901673455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3440660218186159451637025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-344121582097 : Int) * (-344121582097 : Int) * (3440660218186159451637025 : Int) = (118419663264942310917409 : Int) * 1854901673455 * 1854901673455 := rfl
  have hBridge8 : (q11EdgeS001G019082E2LogY * q11EdgeS001G019082E2LogY) = N3.frac (118419663264942310917409) (3440660218186159451637025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082E2LogY ^ 2) = (q11EdgeS001G019082E2LogY * q11EdgeS001G019082E2LogY) := pow_two q11EdgeS001G019082E2LogY
  have hBridge10 : (q11EdgeS001G019082E2LogY ^ 2) = N3.frac (118419663264942310917409) (3440660218186159451637025) := hBridge9.trans hBridge8
  have hInt11 : (11838142737008830362939069128176697849952350850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3440660218186159451637025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40731026772435701104797350826829425184240869981440668894627629307494390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14023216647782327416756017340591020191219273281 : Int) * (118419663264942310917409 : Int) * (40731026772435701104797350826829425184240869981440668894627629307494390625 : Int) = (1660624593321716335206839491291953985565344668173467525195701391448929 : Int) * 11838142737008830362939069128176697849952350850625 * 3440660218186159451637025 := rfl
  have hBridge15 : (q11EdgeS001G019082E2LogP2 * (q11EdgeS001G019082E2LogY ^ 2)) = N3.frac (1660624593321716335206839491291953985565344668173467525195701391448929) (40731026772435701104797350826829425184240869981440668894627629307494390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40731026772435701104797350826829425184240869981440668894627629307494390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (40731026772435701104797350826829425184240869981440668894627629307494390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1660624593321716335206839491291953985565344668173467525195701391448929 : Int) * 40731026772435701104797350826829425184240869981440668894627629307494390625 = (1660624593321716335206839491291953985565344668173467525195701391448929 : Int) * 40731026772435701104797350826829425184240869981440668894627629307494390625 := rfl
  have hBridge19 : (q11EdgeS001G019082E2LogP2 * (q11EdgeS001G019082E2LogY ^ 2)) = q11EdgeS001G019082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082E2LogY ^ 2) 2 q11EdgeS001G019082E2LogP2 q11EdgeS001G019082E2LogP3 q11EdgeS001G019082E2LogP2_exact hBridge19
theorem q11EdgeS001G019082E2LogP4_exact : (q11EdgeS001G019082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G019082E2LogP4 := by
  have hBridge1 : q11EdgeS001G019082E2LogP4 = N3.frac (196650605150639416317727014403001469570041564299998136150698221343698251433883714113760504961) (140141623461794921362784508321841431095685376148258176578553733392370737505504487753936161062890625) := rfl
  have hBridge2 : q11EdgeS001G019082E2LogP3 = N3.frac (1660624593321716335206839491291953985565344668173467525195701391448929) (40731026772435701104797350826829425184240869981440668894627629307494390625) := rfl
  have hBridge3 : q11EdgeS001G019082E2LogY = N3.frac (-344121582097) (1854901673455) := rfl
  have hInt4 : (1854901673455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1854901673455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3440660218186159451637025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-344121582097 : Int) * (-344121582097 : Int) * (3440660218186159451637025 : Int) = (118419663264942310917409 : Int) * 1854901673455 * 1854901673455 := rfl
  have hBridge8 : (q11EdgeS001G019082E2LogY * q11EdgeS001G019082E2LogY) = N3.frac (118419663264942310917409) (3440660218186159451637025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082E2LogY ^ 2) = (q11EdgeS001G019082E2LogY * q11EdgeS001G019082E2LogY) := pow_two q11EdgeS001G019082E2LogY
  have hBridge10 : (q11EdgeS001G019082E2LogY ^ 2) = N3.frac (118419663264942310917409) (3440660218186159451637025) := hBridge9.trans hBridge8
  have hInt11 : (40731026772435701104797350826829425184240869981440668894627629307494390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3440660218186159451637025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (140141623461794921362784508321841431095685376148258176578553733392370737505504487753936161062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1660624593321716335206839491291953985565344668173467525195701391448929 : Int) * (118419663264942310917409 : Int) * (140141623461794921362784508321841431095685376148258176578553733392370737505504487753936161062890625 : Int) = (196650605150639416317727014403001469570041564299998136150698221343698251433883714113760504961 : Int) * 40731026772435701104797350826829425184240869981440668894627629307494390625 * 3440660218186159451637025 := rfl
  have hBridge15 : (q11EdgeS001G019082E2LogP3 * (q11EdgeS001G019082E2LogY ^ 2)) = N3.frac (196650605150639416317727014403001469570041564299998136150698221343698251433883714113760504961) (140141623461794921362784508321841431095685376148258176578553733392370737505504487753936161062890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (140141623461794921362784508321841431095685376148258176578553733392370737505504487753936161062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (140141623461794921362784508321841431095685376148258176578553733392370737505504487753936161062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (196650605150639416317727014403001469570041564299998136150698221343698251433883714113760504961 : Int) * 140141623461794921362784508321841431095685376148258176578553733392370737505504487753936161062890625 = (196650605150639416317727014403001469570041564299998136150698221343698251433883714113760504961 : Int) * 140141623461794921362784508321841431095685376148258176578553733392370737505504487753936161062890625 := rfl
  have hBridge19 : (q11EdgeS001G019082E2LogP3 * (q11EdgeS001G019082E2LogY ^ 2)) = q11EdgeS001G019082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082E2LogY ^ 2) 3 q11EdgeS001G019082E2LogP3 q11EdgeS001G019082E2LogP4 q11EdgeS001G019082E2LogP3_exact hBridge19
theorem q11EdgeS001G019082E2LogP5_exact : (q11EdgeS001G019082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G019082E2LogP5 := by
  have hBridge1 : q11EdgeS001G019082E2LogP5 = N3.frac (23287298442785849686779273928512825644953179778123304222031101236577639072056399429094695298578583395524711005766049) (482179708757021916582541183210883798156739558693226133883266395957476967559787143132201116258481344666622728224134775390625) := rfl
  have hBridge2 : q11EdgeS001G019082E2LogP4 = N3.frac (196650605150639416317727014403001469570041564299998136150698221343698251433883714113760504961) (140141623461794921362784508321841431095685376148258176578553733392370737505504487753936161062890625) := rfl
  have hBridge3 : q11EdgeS001G019082E2LogY = N3.frac (-344121582097) (1854901673455) := rfl
  have hInt4 : (1854901673455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1854901673455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3440660218186159451637025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-344121582097 : Int) * (-344121582097 : Int) * (3440660218186159451637025 : Int) = (118419663264942310917409 : Int) * 1854901673455 * 1854901673455 := rfl
  have hBridge8 : (q11EdgeS001G019082E2LogY * q11EdgeS001G019082E2LogY) = N3.frac (118419663264942310917409) (3440660218186159451637025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082E2LogY ^ 2) = (q11EdgeS001G019082E2LogY * q11EdgeS001G019082E2LogY) := pow_two q11EdgeS001G019082E2LogY
  have hBridge10 : (q11EdgeS001G019082E2LogY ^ 2) = N3.frac (118419663264942310917409) (3440660218186159451637025) := hBridge9.trans hBridge8
  have hInt11 : (140141623461794921362784508321841431095685376148258176578553733392370737505504487753936161062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3440660218186159451637025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (482179708757021916582541183210883798156739558693226133883266395957476967559787143132201116258481344666622728224134775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (196650605150639416317727014403001469570041564299998136150698221343698251433883714113760504961 : Int) * (118419663264942310917409 : Int) * (482179708757021916582541183210883798156739558693226133883266395957476967559787143132201116258481344666622728224134775390625 : Int) = (23287298442785849686779273928512825644953179778123304222031101236577639072056399429094695298578583395524711005766049 : Int) * 140141623461794921362784508321841431095685376148258176578553733392370737505504487753936161062890625 * 3440660218186159451637025 := rfl
  have hBridge15 : (q11EdgeS001G019082E2LogP4 * (q11EdgeS001G019082E2LogY ^ 2)) = N3.frac (23287298442785849686779273928512825644953179778123304222031101236577639072056399429094695298578583395524711005766049) (482179708757021916582541183210883798156739558693226133883266395957476967559787143132201116258481344666622728224134775390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (482179708757021916582541183210883798156739558693226133883266395957476967559787143132201116258481344666622728224134775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (482179708757021916582541183210883798156739558693226133883266395957476967559787143132201116258481344666622728224134775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23287298442785849686779273928512825644953179778123304222031101236577639072056399429094695298578583395524711005766049 : Int) * 482179708757021916582541183210883798156739558693226133883266395957476967559787143132201116258481344666622728224134775390625 = (23287298442785849686779273928512825644953179778123304222031101236577639072056399429094695298578583395524711005766049 : Int) * 482179708757021916582541183210883798156739558693226133883266395957476967559787143132201116258481344666622728224134775390625 := rfl
  have hBridge19 : (q11EdgeS001G019082E2LogP4 * (q11EdgeS001G019082E2LogY ^ 2)) = q11EdgeS001G019082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082E2LogY ^ 2) 4 q11EdgeS001G019082E2LogP4 q11EdgeS001G019082E2LogP5 q11EdgeS001G019082E2LogP4_exact hBridge19
theorem q11EdgeS001G019082E2LogP6_exact : (q11EdgeS001G019082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G019082E2LogP6 := by
  have hBridge1 : q11EdgeS001G019082E2LogP6 = N3.frac (2757674039944915765532120202424975774094563006587934612791527576440402548740618281831120410828579349713316905986846789676496940722015247041) (1659016541936873846712371583777252938201057370507225924647206816346240770229416467433722844987872152767651770716845652853471325839956515840087890625) := rfl
  have hBridge2 : q11EdgeS001G019082E2LogP5 = N3.frac (23287298442785849686779273928512825644953179778123304222031101236577639072056399429094695298578583395524711005766049) (482179708757021916582541183210883798156739558693226133883266395957476967559787143132201116258481344666622728224134775390625) := rfl
  have hBridge3 : q11EdgeS001G019082E2LogY = N3.frac (-344121582097) (1854901673455) := rfl
  have hInt4 : (1854901673455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1854901673455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3440660218186159451637025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-344121582097 : Int) * (-344121582097 : Int) * (3440660218186159451637025 : Int) = (118419663264942310917409 : Int) * 1854901673455 * 1854901673455 := rfl
  have hBridge8 : (q11EdgeS001G019082E2LogY * q11EdgeS001G019082E2LogY) = N3.frac (118419663264942310917409) (3440660218186159451637025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082E2LogY ^ 2) = (q11EdgeS001G019082E2LogY * q11EdgeS001G019082E2LogY) := pow_two q11EdgeS001G019082E2LogY
  have hBridge10 : (q11EdgeS001G019082E2LogY ^ 2) = N3.frac (118419663264942310917409) (3440660218186159451637025) := hBridge9.trans hBridge8
  have hInt11 : (482179708757021916582541183210883798156739558693226133883266395957476967559787143132201116258481344666622728224134775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3440660218186159451637025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1659016541936873846712371583777252938201057370507225924647206816346240770229416467433722844987872152767651770716845652853471325839956515840087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23287298442785849686779273928512825644953179778123304222031101236577639072056399429094695298578583395524711005766049 : Int) * (118419663264942310917409 : Int) * (1659016541936873846712371583777252938201057370507225924647206816346240770229416467433722844987872152767651770716845652853471325839956515840087890625 : Int) = (2757674039944915765532120202424975774094563006587934612791527576440402548740618281831120410828579349713316905986846789676496940722015247041 : Int) * 482179708757021916582541183210883798156739558693226133883266395957476967559787143132201116258481344666622728224134775390625 * 3440660218186159451637025 := rfl
  have hBridge15 : (q11EdgeS001G019082E2LogP5 * (q11EdgeS001G019082E2LogY ^ 2)) = N3.frac (2757674039944915765532120202424975774094563006587934612791527576440402548740618281831120410828579349713316905986846789676496940722015247041) (1659016541936873846712371583777252938201057370507225924647206816346240770229416467433722844987872152767651770716845652853471325839956515840087890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1659016541936873846712371583777252938201057370507225924647206816346240770229416467433722844987872152767651770716845652853471325839956515840087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1659016541936873846712371583777252938201057370507225924647206816346240770229416467433722844987872152767651770716845652853471325839956515840087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2757674039944915765532120202424975774094563006587934612791527576440402548740618281831120410828579349713316905986846789676496940722015247041 : Int) * 1659016541936873846712371583777252938201057370507225924647206816346240770229416467433722844987872152767651770716845652853471325839956515840087890625 = (2757674039944915765532120202424975774094563006587934612791527576440402548740618281831120410828579349713316905986846789676496940722015247041 : Int) * 1659016541936873846712371583777252938201057370507225924647206816346240770229416467433722844987872152767651770716845652853471325839956515840087890625 := rfl
  have hBridge19 : (q11EdgeS001G019082E2LogP5 * (q11EdgeS001G019082E2LogY ^ 2)) = q11EdgeS001G019082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082E2LogY ^ 2) 5 q11EdgeS001G019082E2LogP5 q11EdgeS001G019082E2LogP6 q11EdgeS001G019082E2LogP5_exact hBridge19
def q11EdgeS001G019082E2LogPositive : QI := ⟨((-484247327413 : Rat) / 274877906944), ((-1936989308245 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G019082E2LogPositive_exact : logPos q11EdgeS001G019082E2LogArgument q11EdgeS001G019082E2LogK = q11EdgeS001G019082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G019082E2LogArgument q11EdgeS001G019082E2LogK q11EdgeS001G019082E2LogDown q11EdgeS001G019082E2LogUp q11EdgeS001G019082E2LogY q11EdgeS001G019082E2LogH0 q11EdgeS001G019082E2LogP6 q11EdgeS001G019082E2LogPositive
    q11EdgeS001G019082E2LogDown_exact q11EdgeS001G019082E2LogUp_exact q11EdgeS001G019082E2LogY_exact q11EdgeS001G019082E2LogH0_exact q11EdgeS001G019082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082E2LogDown = N3.frac (755390045679) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G019082E2LogUp = N3.frac (47211877855) (68719476736) := rfl
  have hBridge6 : q11EdgeS001G019082E2LogY = N3.frac (-344121582097) (1854901673455) := rfl
  have hBridge7 : q11EdgeS001G019082E2LogH0 = N3.frac (338065269508275549425089241736374283146963729745913336586745363535527563996523733652573351573881658322789274675587484302710012) (334150538168616188191701039965142472122620514174405710781103612398531538518932490190615373567127571853969550659325399345703125) := rfl
  have hBridge8 : q11EdgeS001G019082E2LogP6 = N3.frac (2757674039944915765532120202424975774094563006587934612791527576440402548740618281831120410828579349713316905986846789676496940722015247041) (1659016541936873846712371583777252938201057370507225924647206816346240770229416467433722844987872152767651770716845652853471325839956515840087890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (755390045679 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 755390045678 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G019082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1854901673455 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1854901673454 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-344121582097 : Int) * 1 < (0 : Int) * 1854901673455 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 344121582096 rfl
  have hBridge16 : q11EdgeS001G019082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G019082E2LogY) = N3.frac (344121582097) (1854901673455) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-344121582097) (1854901673455))
  have hInt18 : (1854901673455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (334150538168616188191701039965142472122620514174405710781103612398531538518932490190615373567127571853969550659325399345703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (619816392434855018438389469374406606407744477702017700657977825829781837183363668254742828365914905809398876402597081847730888626123046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-344121582097 : Int) * (338065269508275549425089241736374283146963729745913336586745363535527563996523733652573351573881658322789274675587484302710012 : Int) * (619816392434855018438389469374406606407744477702017700657977825829781837183363668254742828365914905809398876402597081847730888626123046875 : Int) = (-116335555395236475302383628651735201709077402642039637206482888379925158790036163432732982278945961245488232711306261521180722194041855164 : Int) * 1854901673455 * 334150538168616188191701039965142472122620514174405710781103612398531538518932490190615373567127571853969550659325399345703125 := rfl
  have hBridge22 : (q11EdgeS001G019082E2LogY * q11EdgeS001G019082E2LogH0) = N3.frac (-116335555395236475302383628651735201709077402642039637206482888379925158790036163432732982278945961245488232711306261521180722194041855164) (619816392434855018438389469374406606407744477702017700657977825829781837183363668254742828365914905809398876402597081847730888626123046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (619816392434855018438389469374406606407744477702017700657977825829781837183363668254742828365914905809398876402597081847730888626123046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (619816392434855018438389469374406606407744477702017700657977825829781837183363668254742828365914905809398876402597081847730888626123046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-116335555395236475302383628651735201709077402642039637206482888379925158790036163432732982278945961245488232711306261521180722194041855164 : Int) * (619816392434855018438389469374406606407744477702017700657977825829781837183363668254742828365914905809398876402597081847730888626123046875 : Int) = (-232671110790472950604767257303470403418154805284079274412965776759850317580072326865465964557891922490976465422612523042361444388083710328 : Int) * 1 * 619816392434855018438389469374406606407744477702017700657977825829781837183363668254742828365914905809398876402597081847730888626123046875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G019082E2LogY * q11EdgeS001G019082E2LogH0)) = N3.frac (-232671110790472950604767257303470403418154805284079274412965776759850317580072326865465964557891922490976465422612523042361444388083710328) (619816392434855018438389469374406606407744477702017700657977825829781837183363668254742828365914905809398876402597081847730888626123046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1854901673455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1659016541936873846712371583777252938201057370507225924647206816346240770229416467433722844987872152767651770716845652853471325839956515840087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3077312559928234485238001200800215205031957013804315329797863654132124853396892749710947014468667615348310679293370966436845958206392924736210243494593505859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (344121582097 : Int) * (2757674039944915765532120202424975774094563006587934612791527576440402548740618281831120410828579349713316905986846789676496940722015247041 : Int) * (3077312559928234485238001200800215205031957013804315329797863654132124853396892749710947014468667615348310679293370966436845958206392924736210243494593505859375 : Int) = (948975153533669987966311105129258559328318289512889092705407563242075428704172718029686985944439336486250057077730728335821534058040312289905217824977 : Int) * 1854901673455 * 1659016541936873846712371583777252938201057370507225924647206816346240770229416467433722844987872152767651770716845652853471325839956515840087890625 := rfl
  have hBridge32 : ((-q11EdgeS001G019082E2LogY) * q11EdgeS001G019082E2LogP6) = N3.frac (948975153533669987966311105129258559328318289512889092705407563242075428704172718029686985944439336486250057077730728335821534058040312289905217824977) (3077312559928234485238001200800215205031957013804315329797863654132124853396892749710947014468667615348310679293370966436845958206392924736210243494593505859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1854901673455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1854901673455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3440660218186159451637025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-344121582097 : Int) * (-344121582097 : Int) * (3440660218186159451637025 : Int) = (118419663264942310917409 : Int) * 1854901673455 * 1854901673455 := rfl
  have hBridge37 : (q11EdgeS001G019082E2LogY * q11EdgeS001G019082E2LogY) = N3.frac (118419663264942310917409) (3440660218186159451637025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G019082E2LogY ^ 2) = (q11EdgeS001G019082E2LogY * q11EdgeS001G019082E2LogY) := pow_two q11EdgeS001G019082E2LogY
  have hBridge39 : (q11EdgeS001G019082E2LogY ^ 2) = N3.frac (118419663264942310917409) (3440660218186159451637025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3440660218186159451637025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3440660218186159451637025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3440660218186159451637025 - (118419663264942310917409 : Int) * 1) * (3440660218186159451637025 : Int) = (3322240554921217140719616 : Int) * 1 * 3440660218186159451637025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G019082E2LogY ^ 2)) = N3.frac (3322240554921217140719616) (3440660218186159451637025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3077312559928234485238001200800215205031957013804315329797863654132124853396892749710947014468667615348310679293370966436845958206392924736210243494593505859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3440660218186159451637025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2971398492860086046430620223753327099026108922130696910285610945310221559933935115140602089226537461285193592694389170468021883442434626959480927027200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3322240554921217140719616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (948975153533669987966311105129258559328318289512889092705407563242075428704172718029686985944439336486250057077730728335821534058040312289905217824977 : Int) * 3440660218186159451637025 * (2971398492860086046430620223753327099026108922130696910285610945310221559933935115140602089226537461285193592694389170468021883442434626959480927027200000000000 : Int) = (948975153533669987966311105129258559328318289512889092705407563242075428704172718029686985944439336486250057077730728335821534058040312289905217824977 : Int) * 3077312559928234485238001200800215205031957013804315329797863654132124853396892749710947014468667615348310679293370966436845958206392924736210243494593505859375 * (3322240554921217140719616 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G019082E2LogY) * q11EdgeS001G019082E2LogP6) / ((1 : Rat) - (q11EdgeS001G019082E2LogY ^ 2))) = N3.frac (948975153533669987966311105129258559328318289512889092705407563242075428704172718029686985944439336486250057077730728335821534058040312289905217824977) (2971398492860086046430620223753327099026108922130696910285610945310221559933935115140602089226537461285193592694389170468021883442434626959480927027200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2971398492860086046430620223753327099026108922130696910285610945310221559933935115140602089226537461285193592694389170468021883442434626959480927027200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1485699246430043023215310111876663549513054461065348455142805472655110779966967557570301044613268730642596796347194585234010941721217313479740463513600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (948975153533669987966311105129258559328318289512889092705407563242075428704172718029686985944439336486250057077730728335821534058040312289905217824977 : Int) * (1485699246430043023215310111876663549513054461065348455142805472655110779966967557570301044613268730642596796347194585234010941721217313479740463513600000000000 : Int) = (948975153533669987966311105129258559328318289512889092705407563242075428704172718029686985944439336486250057077730728335821534058040312289905217824977 : Int) * 1 * 2971398492860086046430620223753327099026108922130696910285610945310221559933935115140602089226537461285193592694389170468021883442434626959480927027200000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G019082E2LogY) * q11EdgeS001G019082E2LogP6) / ((1 : Rat) - (q11EdgeS001G019082E2LogY ^ 2)))) = N3.frac (948975153533669987966311105129258559328318289512889092705407563242075428704172718029686985944439336486250057077730728335821534058040312289905217824977) (1485699246430043023215310111876663549513054461065348455142805472655110779966967557570301044613268730642596796347194585234010941721217313479740463513600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS001G019082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS001G019082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS001G019082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS001G019082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((47211877855 : Int) * 1099511627776 - (755390045679 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G019082E2LogUp - q11EdgeS001G019082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (755390045679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (755390045679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (755390045679 : Int) = (1 : Int) * 1099511627776 * (755390045679 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G019082E2LogUp - q11EdgeS001G019082E2LogDown) / q11EdgeS001G019082E2LogDown) = N3.frac (1) (755390045679) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (619816392434855018438389469374406606407744477702017700657977825829781837183363668254742828365914905809398876402597081847730888626123046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1485699246430043023215310111876663549513054461065348455142805472655110779966967557570301044613268730642596796347194585234010941721217313479740463513600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (68639305185067987672547327168701855987503116101219098627597612836666118034473901159747908261133015355687971991240389837811305507520239882764009414328320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-232671110790472950604767257303470403418154805284079274412965776759850317580072326865465964557891922490976465422612523042361444388083710328 : Int) * 1485699246430043023215310111876663549513054461065348455142805472655110779966967557570301044613268730642596796347194585234010941721217313479740463513600000000000 - (948975153533669987966311105129258559328318289512889092705407563242075428704172718029686985944439336486250057077730728335821534058040312289905217824977 : Int) * 619816392434855018438389469374406606407744477702017700657977825829781837183363668254742828365914905809398876402597081847730888626123046875) * (68639305185067987672547327168701855987503116101219098627597612836666118034473901159747908261133015355687971991240389837811305507520239882764009414328320000000000 : Int) = (-25766313384731880384910656537744373228161126297900125229924300484089194320278684251586683761131747879150711655801854025617398663079436834334187113984416703893739 : Int) * 619816392434855018438389469374406606407744477702017700657977825829781837183363668254742828365914905809398876402597081847730888626123046875 * 1485699246430043023215310111876663549513054461065348455142805472655110779966967557570301044613268730642596796347194585234010941721217313479740463513600000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G019082E2LogY * q11EdgeS001G019082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G019082E2LogY) * q11EdgeS001G019082E2LogP6) / ((1 : Rat) - (q11EdgeS001G019082E2LogY ^ 2))))) = N3.frac (-25766313384731880384910656537744373228161126297900125229924300484089194320278684251586683761131747879150711655801854025617398663079436834334187113984416703893739) (68639305185067987672547327168701855987503116101219098627597612836666118034473901159747908261133015355687971991240389837811305507520239882764009414328320000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G019082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (68639305185067987672547327168701855987503116101219098627597612836666118034473901159747908261133015355687971991240389837811305507520239882764009414328320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (3351528573489647835573599959409270311889800590879838800175664689290337794652045955065815833063135515414451757384784660049380151734386713025586397184000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-25766313384731880384910656537744373228161126297900125229924300484089194320278684251586683761131747879150711655801854025617398663079436834334187113984416703893739 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 68639305185067987672547327168701855987503116101219098627597612836666118034473901159747908261133015355687971991240389837811305507520239882764009414328320000000000) * (3351528573489647835573599959409270311889800590879838800175664689290337794652045955065815833063135515414451757384784660049380151734386713025586397184000000000000000000000 : Int) = (-5904325933299751067973212658502576672686728706253514030992149584233664253037817153968919197110304558244685078139085423230886795854300369446820853035079321353984922367199 : Int) * 68639305185067987672547327168701855987503116101219098627597612836666118034473901159747908261133015355687971991240389837811305507520239882764009414328320000000000 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G019082E2LogY * q11EdgeS001G019082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G019082E2LogY) * q11EdgeS001G019082E2LogP6) / ((1 : Rat) - (q11EdgeS001G019082E2LogY ^ 2))))) + ((q11EdgeS001G019082E2LogK : Rat) * L2.hi)) = N3.frac (-5904325933299751067973212658502576672686728706253514030992149584233664253037817153968919197110304558244685078139085423230886795854300369446820853035079321353984922367199) (3351528573489647835573599959409270311889800590879838800175664689290337794652045955065815833063135515414451757384784660049380151734386713025586397184000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (619816392434855018438389469374406606407744477702017700657977825829781837183363668254742828365914905809398876402597081847730888626123046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1485699246430043023215310111876663549513054461065348455142805472655110779966967557570301044613268730642596796347194585234010941721217313479740463513600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (343196525925339938362736635843509279937515580506095493137988064183330590172369505798739541305665076778439859956201949189056527537601199413820047071641600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-232671110790472950604767257303470403418154805284079274412965776759850317580072326865465964557891922490976465422612523042361444388083710328 : Int) * 1485699246430043023215310111876663549513054461065348455142805472655110779966967557570301044613268730642596796347194585234010941721217313479740463513600000000000 + (948975153533669987966311105129258559328318289512889092705407563242075428704172718029686985944439336486250057077730728335821534058040312289905217824977 : Int) * 619816392434855018438389469374406606407744477702017700657977825829781837183363668254742828365914905809398876402597081847730888626123046875) * (343196525925339938362736635843509279937515580506095493137988064183330590172369505798739541305665076778439859956201949189056527537601199413820047071641600000000000 : Int) = (-128831566485232880991997748248286135571088177079817576394666741590547677383554573196605623075943351889422584822361743758175396824247635436856311291985872884329321 : Int) * 619816392434855018438389469374406606407744477702017700657977825829781837183363668254742828365914905809398876402597081847730888626123046875 * 1485699246430043023215310111876663549513054461065348455142805472655110779966967557570301044613268730642596796347194585234010941721217313479740463513600000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G019082E2LogY * q11EdgeS001G019082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G019082E2LogY) * q11EdgeS001G019082E2LogP6) / ((1 : Rat) - (q11EdgeS001G019082E2LogY ^ 2))))) = N3.frac (-128831566485232880991997748248286135571088177079817576394666741590547677383554573196605623075943351889422584822361743758175396824247635436856311291985872884329321) (343196525925339938362736635843509279937515580506095493137988064183330590172369505798739541305665076778439859956201949189056527537601199413820047071641600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (343196525925339938362736635843509279937515580506095493137988064183330590172369505798739541305665076778439859956201949189056527537601199413820047071641600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (755390045679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (343196525925339938362736635843509279937515580506095493137988064183330590172369505798739541305665076778439859956201949189056527537601199413820047071641600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-128831566485232880991997748248286135571088177079817576394666741590547677383554573196605623075943351889422584822361743758175396824247635436856311291985872884329321 : Int) * 755390045679 + (1 : Int) * 343196525925339938362736635843509279937515580506095493137988064183330590172369505798739541305665076778439859956201949189056527537601199413820047071641600000000000) * (343196525925339938362736635843509279937515580506095493137988064183330590172369505798739541305665076778439859956201949189056527537601199413820047071641600000000000 : Int) = (-128831566484778550771618884612711631505061703274347264872899527978594332113208828632805329749363518059923338632867081173246406855863458042772775614955472884329321 : Int) * 343196525925339938362736635843509279937515580506095493137988064183330590172369505798739541305665076778439859956201949189056527537601199413820047071641600000000000 * 755390045679 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G019082E2LogY * q11EdgeS001G019082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G019082E2LogY) * q11EdgeS001G019082E2LogP6) / ((1 : Rat) - (q11EdgeS001G019082E2LogY ^ 2))))) + ((q11EdgeS001G019082E2LogUp - q11EdgeS001G019082E2LogDown) / q11EdgeS001G019082E2LogDown)) = N3.frac (-128831566484778550771618884612711631505061703274347264872899527978594332113208828632805329749363518059923338632867081173246406855863458042772775614955472884329321) (343196525925339938362736635843509279937515580506095493137988064183330590172369505798739541305665076778439859956201949189056527537601199413820047071641600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G019082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (343196525925339938362736635843509279937515580506095493137988064183330590172369505798739541305665076778439859956201949189056527537601199413820047071641600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (3351528573489647835573599959409270311889800590879838800175664689290337794652045955065815833063135515414451757384784660049380151734386713025586397184000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-128831566484778550771618884612711631505061703274347264872899527978594332113208828632805329749363518059923338632867081173246406855863458042772775614955472884329321 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 343196525925339938362736635843509279937515580506095493137988064183330590172369505798739541305665076778439859956201949189056527537601199413820047071641600000000000) * (3351528573489647835573599959409270311889800590879838800175664689290337794652045955065815833063135515414451757384784660049380151734386713025586397184000000000000000000000 : Int) = (-5904325929013805255926134620144559929400894707358588446650381951393197158560663162235572026830617445476836457741101838187942790195646755899200999421389740944150800354081 : Int) * 343196525925339938362736635843509279937515580506095493137988064183330590172369505798739541305665076778439859956201949189056527537601199413820047071641600000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G019082E2LogY * q11EdgeS001G019082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G019082E2LogY) * q11EdgeS001G019082E2LogP6) / ((1 : Rat) - (q11EdgeS001G019082E2LogY ^ 2))))) + ((q11EdgeS001G019082E2LogUp - q11EdgeS001G019082E2LogDown) / q11EdgeS001G019082E2LogDown)) + ((q11EdgeS001G019082E2LogK : Rat) * L2.lo)) = N3.frac (-5904325929013805255926134620144559929400894707358588446650381951393197158560663162235572026830617445476836457741101838187942790195646755899200999421389740944150800354081) (3351528573489647835573599959409270311889800590879838800175664689290337794652045955065815833063135515414451757384784660049380151734386713025586397184000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (3351528573489647835573599959409270311889800590879838800175664689290337794652045955065815833063135515414451757384784660049380151734386713025586397184000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1936989309652 : Int) * 3351528573489647835573599959409270311889800590879838800175664689290337794652045955065815833063135515414451757384784660049380151734386713025586397184000000000000000000000 ≤ (-5904325933299751067973212658502576672686728706253514030992149584233664253037817153968919197110304558244685078139085423230886795854300369446820853035079321353984922367199 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 205609913481921498201239080452534902972882101071021200686674262277140206091657382968178274435822635608664973222138348753921992919858905057102168770641703880036320280576 rfl
  have hInt115 : (-5904325933299751067973212658502576672686728706253514030992149584233664253037817153968919197110304558244685078139085423230886795854300369446820853035079321353984922367199 : Int) * 1099511627776 < ((-1936989309652 : Int)+1) * 3351528573489647835573599959409270311889800590879838800175664689290337794652045955065815833063135515414451757384784660049380151734386713025586397184000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3145918660007726337372360878956735408916918489808817599488990427013197588560388572097637558627312879805786784162646311295458158814527807968484228413358296119963679719423 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G019082E2LogY * q11EdgeS001G019082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G019082E2LogY) * q11EdgeS001G019082E2LogP6) / ((1 : Rat) - (q11EdgeS001G019082E2LogY ^ 2))))) + ((q11EdgeS001G019082E2LogK : Rat) * L2.hi))) = N3.frac (-1936989309652) 1099511627776 := root129_rdn_cert (-1936989309652 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (3351528573489647835573599959409270311889800590879838800175664689290337794652045955065815833063135515414451757384784660049380151734386713025586397184000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1936989308245 : Int)-1) * 3351528573489647835573599959409270311889800590879838800175664689290337794652045955065815833063135515414451757384784660049380151734386713025586397184000000000000000000000 < (-5904325929013805255926134620144559929400894707358588446650381951393197158560663162235572026830617445476836457741101838187942790195646755899200999421389740944150800354081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 403691950649989381243651820288135352596265750022575643274410692802966019863639495573343535014197374232342628910396844293418306660091728325294161653798396671202525446143 rfl
  have hInt119 : (-5904325929013805255926134620144559929400894707358588446650381951393197158560663162235572026830617445476836457741101838187942790195646755899200999421389740944150800354081 : Int) * 1099511627776 ≤ (-1936989308245 : Int) * 3351528573489647835573599959409270311889800590879838800175664689290337794652045955065815833063135515414451757384784660049380151734386713025586397184000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2947836622839658454329948139121134959293534840857263156901253996487371774788406459492472298048938141182109128474387815755961845074294984700292235530201603328797474553856 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G019082E2LogY * q11EdgeS001G019082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G019082E2LogY) * q11EdgeS001G019082E2LogP6) / ((1 : Rat) - (q11EdgeS001G019082E2LogY ^ 2))))) + ((q11EdgeS001G019082E2LogUp - q11EdgeS001G019082E2LogDown) / q11EdgeS001G019082E2LogDown)) + ((q11EdgeS001G019082E2LogK : Rat) * L2.lo))) = N3.frac (-1936989308245) 1099511627776 := root129_rup_cert (-1936989308245 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G019082E2LogPositive.lo = N3.frac (-484247327413) (274877906944) := rfl
  have hBridge122 : q11EdgeS001G019082E2LogPositive.hi = N3.frac (-1936989308245) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1936989309652 : Int) * 274877906944 = (-484247327413 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G019082E2LogY * q11EdgeS001G019082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G019082E2LogY) * q11EdgeS001G019082E2LogP6) / ((1 : Rat) - (q11EdgeS001G019082E2LogY ^ 2))))) + ((q11EdgeS001G019082E2LogK : Rat) * L2.hi))) = q11EdgeS001G019082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1936989308245 : Int) * 1099511627776 = (-1936989308245 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G019082E2LogY * q11EdgeS001G019082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G019082E2LogY) * q11EdgeS001G019082E2LogP6) / ((1 : Rat) - (q11EdgeS001G019082E2LogY ^ 2))))) + ((q11EdgeS001G019082E2LogUp - q11EdgeS001G019082E2LogDown) / q11EdgeS001G019082E2LogDown)) + ((q11EdgeS001G019082E2LogK : Rat) * L2.lo))) = q11EdgeS001G019082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G019082E2LogValue : QI := ⟨((-484247327413 : Rat) / 274877906944), ((-1936989308245 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G019082E2LogValue_exact : logI q11EdgeS001G019082E2LogArgument = q11EdgeS001G019082E2LogValue := by
  refine q11LogI082_exact q11EdgeS001G019082E2LogArgument q11EdgeS001G019082E2LogK q11EdgeS001G019082E2LogPositive q11EdgeS001G019082E2LogValue q11EdgeS001G019082E2LogK_exact q11EdgeS001G019082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082E2LogArgument = N3.frac (16843062786966476285343012502981182370961) (98064005410494004120506671053674025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98064005410494004120506671053674025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98064005410494004120506671053674024999999 rfl
  have hInt7 : (0 : Int) * 98064005410494004120506671053674025000000 < (16843062786966476285343012502981182370961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16843062786966476285343012502981182370960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G019082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G019082E2LogPositive.lo = N3.frac (-484247327413) (274877906944) := rfl
  have hBridge10 : q11EdgeS001G019082E2LogPositive.hi = N3.frac (-1936989308245) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G019082E2LogValue.lo = N3.frac (-484247327413) (274877906944) := rfl
  have hBridge12 : q11EdgeS001G019082E2LogValue.hi = N3.frac (-1936989308245) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-484247327413 : Int) * 274877906944 = (-484247327413 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS001G019082E2LogPositive.lo = q11EdgeS001G019082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-1936989308245 : Int) * 1099511627776 = (-1936989308245 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G019082E2LogPositive.hi = q11EdgeS001G019082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G019082E2AtanMagnitude : Rat := ((125598652184710364969 : Rat) / 32680902012500000000)
def q11EdgeS001G019082E2AtanReduced : Rat := ((32680902012500000000 : Rat) / 125598652184710364969)
def q11EdgeS001G019082E2AtanRatio : Rat := ((5124955865289635031 : Rat) / 535075510751341459876)
def q11EdgeS001G019082E2AtanDown : Rat := ((10531127761 : Rat) / 1099511627776)
def q11EdgeS001G019082E2AtanUp : Rat := ((5265563881 : Rat) / 549755813888)
def q11EdgeS001G019082E2AtanIndex : Nat := 1
theorem q11EdgeS001G019082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G019082E2AtanArgument = q11EdgeS001G019082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS001G019082E2AtanArgument = N3.frac (125598652184710364969) (32680902012500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (32680902012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32680902012499999999 rfl
  have hInt5 : (0 : Int) * 32680902012500000000 ≤ (125598652184710364969 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 125598652184710364969 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G019082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G019082E2AtanMagnitude = N3.frac (125598652184710364969) (32680902012500000000) := rfl
  have hInt8 : (32680902012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32680902012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (125598652184710364969 : Int) * 32680902012500000000 = (125598652184710364969 : Int) * 32680902012500000000 := rfl
  have hBridge11 : q11EdgeS001G019082E2AtanArgument = q11EdgeS001G019082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G019082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS001G019082E2AtanMagnitude = q11EdgeS001G019082E2AtanReduced := by
  have hBridge1 : q11EdgeS001G019082E2AtanMagnitude = N3.frac (125598652184710364969) (32680902012500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (32680902012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32680902012499999999 rfl
  have hInt5 : (1 : Int) * 32680902012500000000 < (125598652184710364969 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92917750172210364968 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G019082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (32680902012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (125598652184710364969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (125598652184710364969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 32680902012500000000 * (125598652184710364969 : Int) = (32680902012500000000 : Int) * 1 * (125598652184710364969 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G019082E2AtanMagnitude) = N3.frac (32680902012500000000) (125598652184710364969) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G019082E2AtanReduced = N3.frac (32680902012500000000) (125598652184710364969) := rfl
  have hInt14 : (125598652184710364969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (125598652184710364969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (32680902012500000000 : Int) * 125598652184710364969 = (32680902012500000000 : Int) * 125598652184710364969 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G019082E2AtanMagnitude) = q11EdgeS001G019082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G019082E2AtanIndex_exact : atIdx q11EdgeS001G019082E2AtanReduced = q11EdgeS001G019082E2AtanIndex := by
  have hBridge1 : q11EdgeS001G019082E2AtanReduced = N3.frac (32680902012500000000) (125598652184710364969) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (125598652184710364969 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125598652184710364968 rfl
  have hInt12 : (1 : Int) * 125598652184710364969 ≤ (32680902012500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 135848563915289635031 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS001G019082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (125598652184710364969 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125598652184710364968 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (32680902012500000000 : Int) * 8 < (3 : Int) * 125598652184710364969 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 115348740454131094906 rfl
  have hBridge25 : q11EdgeS001G019082E2AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS001G019082E2AtanIndex]
theorem q11EdgeS001G019082E2AtanRatio_exact : (q11EdgeS001G019082E2AtanReduced - (q11EdgeS001G019082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS001G019082E2AtanReduced * ((q11EdgeS001G019082E2AtanIndex : Rat) / 4)) = q11EdgeS001G019082E2AtanRatio := by
  have hBridge1 : q11EdgeS001G019082E2AtanReduced = N3.frac (32680902012500000000) (125598652184710364969) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS001G019082E2AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS001G019082E2AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS001G019082E2AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G019082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (125598652184710364969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (502394608738841459876 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((32680902012500000000 : Int) * 4 - (1 : Int) * 125598652184710364969) * (502394608738841459876 : Int) = (5124955865289635031 : Int) * 125598652184710364969 * 4 := rfl
  have hBridge16 : (q11EdgeS001G019082E2AtanReduced - ((q11EdgeS001G019082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (5124955865289635031) (502394608738841459876) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (125598652184710364969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (125598652184710364969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (32680902012500000000 : Int) * (1 : Int) * (125598652184710364969 : Int) = (8170225503125000000 : Int) * 125598652184710364969 * 4 := rfl
  have hBridge22 : (q11EdgeS001G019082E2AtanReduced * ((q11EdgeS001G019082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (8170225503125000000) (125598652184710364969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (125598652184710364969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (125598652184710364969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 125598652184710364969 + (8170225503125000000 : Int) * 1) * (125598652184710364969 : Int) = (133768877687835364969 : Int) * 1 * 125598652184710364969 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G019082E2AtanReduced * ((q11EdgeS001G019082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (133768877687835364969) (125598652184710364969) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (502394608738841459876 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (125598652184710364969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (535075510751341459876 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (133768877687835364969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5124955865289635031 : Int) * 125598652184710364969 * (535075510751341459876 : Int) = (5124955865289635031 : Int) * 502394608738841459876 * (133768877687835364969 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G019082E2AtanReduced - ((q11EdgeS001G019082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G019082E2AtanReduced * ((q11EdgeS001G019082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (5124955865289635031) (535075510751341459876) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G019082E2AtanRatio = N3.frac (5124955865289635031) (535075510751341459876) := rfl
  have hInt35 : (535075510751341459876 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (535075510751341459876 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (5124955865289635031 : Int) * 535075510751341459876 = (5124955865289635031 : Int) * 535075510751341459876 := rfl
  have hBridge38 : ((q11EdgeS001G019082E2AtanReduced - ((q11EdgeS001G019082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G019082E2AtanReduced * ((q11EdgeS001G019082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G019082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G019082E2AtanDown_exact : rdn q11EdgeS001G019082E2AtanRatio = q11EdgeS001G019082E2AtanDown := by
  have hBridge1 : q11EdgeS001G019082E2AtanRatio = N3.frac (5124955865289635031) (535075510751341459876) := rfl
  have hInt2 : 0 < (535075510751341459876 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (10531127761 : Int) * 535075510751341459876 ≤ (5124955865289635031 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 220059174545351003420 rfl
  have hInt4 : (5124955865289635031 : Int) * 1099511627776 < ((10531127761 : Int)+1) * 535075510751341459876 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 315016336205990456455 rfl
  have hBridge5 : (rdn q11EdgeS001G019082E2AtanRatio) = N3.frac (10531127761) 1099511627776 := root129_rdn_cert (10531127761 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G019082E2AtanDown = N3.frac (10531127761) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10531127761 : Int) * 1099511627776 = (10531127761 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G019082E2AtanRatio) = q11EdgeS001G019082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G019082E2AtanUp_exact : rup q11EdgeS001G019082E2AtanRatio = q11EdgeS001G019082E2AtanUp := by
  have hBridge1 : q11EdgeS001G019082E2AtanRatio = N3.frac (5124955865289635031) (535075510751341459876) := rfl
  have hInt2 : 0 < (535075510751341459876 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((10531127762 : Int)-1) * 535075510751341459876 < (5124955865289635031 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 220059174545351003419 rfl
  have hInt4 : (5124955865289635031 : Int) * 1099511627776 ≤ (10531127762 : Int) * 535075510751341459876 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 315016336205990456456 rfl
  have hBridge5 : (rup q11EdgeS001G019082E2AtanRatio) = N3.frac (10531127762) 1099511627776 := root129_rup_cert (10531127762 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G019082E2AtanUp = N3.frac (5265563881) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10531127762 : Int) * 549755813888 = (5265563881 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G019082E2AtanRatio) = q11EdgeS001G019082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G019082E2AtanH0 : Rat := ((116197691346004707131573389721294033554987402129294741464790838950219704708025509409190472702327646215642643885733654384249 : Rat) / (45 * 2 ^ 400))
def q11EdgeS001G019082E2AtanH1 : Rat := ((32038042090338530146417119958551598788105604304331449033035639277380754215642546564815863065568551 : Rat) / (45 * 2 ^ 320))
def q11EdgeS001G019082E2AtanH2 : Rat := ((15900581667366932711150868106301135045241713379491087597207536548834782009 : Rat) / (45 * 2 ^ 240))
def q11EdgeS001G019082E2AtanH3 : Rat := ((13152576277942137277431613830130056945046358281565 : Rat) / (63 * 2 ^ 160))
def q11EdgeS001G019082E2AtanH4 : Rat := ((1208835079444877670719077 : Rat) / (9 * 2 ^ 80))
def q11EdgeS001G019082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G019082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G019082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G019082E2AtanP1 : Rat := ((110904651918504873121 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G019082E2AtanP2 : Rat := ((12299841817164726634218773489024308280641 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G019082E2AtanP3 : Rat := ((1364109675385324464561695048568057160873410924685951365550561 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G019082E2AtanP4 : Rat := ((151286108727274084576902601437525400636413769063390507720523436345405721615370881 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G019082E2AtanP5 : Rat := ((16778333228503414632860559519920199761765747269333842741484350545123086837299666056461209216262989601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G019082E2AtanP6 : Rat := ((1860795206479855285394080643292320321558285098885294954276438560626985898388781307230171644613203779357407364234647414721 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G019082E2AtanH6_exact : hsum (-q11EdgeS001G019082E2AtanDown ^ 2) 6 0 = q11EdgeS001G019082E2AtanH6 := by
  have hBridge1 : q11EdgeS001G019082E2AtanDown = N3.frac (10531127761) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10531127761 : Int) * (10531127761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (110904651918504873121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G019082E2AtanDown * q11EdgeS001G019082E2AtanDown) = N3.frac (110904651918504873121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082E2AtanDown ^ 2) = (q11EdgeS001G019082E2AtanDown * q11EdgeS001G019082E2AtanDown) := pow_two q11EdgeS001G019082E2AtanDown
  have hBridge8 : (q11EdgeS001G019082E2AtanDown ^ 2) = N3.frac (110904651918504873121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082E2AtanDown ^ 2)) = N3.frac (-110904651918504873121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (110904651918504873121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G019082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G019082E2AtanH5_exact : hsum (-q11EdgeS001G019082E2AtanDown ^ 2) 5 1 = q11EdgeS001G019082E2AtanH5 := by
  have hBridge1 : q11EdgeS001G019082E2AtanDown = N3.frac (10531127761) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10531127761 : Int) * (10531127761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (110904651918504873121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G019082E2AtanDown * q11EdgeS001G019082E2AtanDown) = N3.frac (110904651918504873121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082E2AtanDown ^ 2) = (q11EdgeS001G019082E2AtanDown * q11EdgeS001G019082E2AtanDown) := pow_two q11EdgeS001G019082E2AtanDown
  have hBridge8 : (q11EdgeS001G019082E2AtanDown ^ 2) = N3.frac (110904651918504873121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082E2AtanDown ^ 2)) = N3.frac (-110904651918504873121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (110904651918504873121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-110904651918504873121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G019082E2AtanDown ^ 2)) * q11EdgeS001G019082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G019082E2AtanDown ^ 2)) * q11EdgeS001G019082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G019082E2AtanDown ^ 2)) * q11EdgeS001G019082E2AtanH6)) = q11EdgeS001G019082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082E2AtanDown ^ 2) 5 0 q11EdgeS001G019082E2AtanH6 q11EdgeS001G019082E2AtanH5 q11EdgeS001G019082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_fbeb1088bb9b37c5 : q11EdgeS001G019082E2AtanH4 = N3.frac (1208835079444877670719077) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G019082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082E2AtanH4_exact : hsum (-q11EdgeS001G019082E2AtanDown ^ 2) 4 2 = q11EdgeS001G019082E2AtanH4 := by
  have hBridge1 : q11EdgeS001G019082E2AtanDown = N3.frac (10531127761) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10531127761 : Int) * (10531127761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (110904651918504873121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G019082E2AtanDown * q11EdgeS001G019082E2AtanDown) = N3.frac (110904651918504873121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082E2AtanDown ^ 2) = (q11EdgeS001G019082E2AtanDown * q11EdgeS001G019082E2AtanDown) := pow_two q11EdgeS001G019082E2AtanDown
  have hBridge8 : (q11EdgeS001G019082E2AtanDown ^ 2) = N3.frac (110904651918504873121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082E2AtanDown ^ 2)) = N3.frac (-110904651918504873121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (110904651918504873121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082E2AtanH4 = N3.frac (1208835079444877670719077) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fbeb1088bb9b37c5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-110904651918504873121 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-10082241083500443011 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G019082E2AtanDown ^ 2)) * q11EdgeS001G019082E2AtanH5) = N3.frac (-10082241083500443011) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-10082241083500443011 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1208835079444877670719077 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G019082E2AtanDown ^ 2)) * q11EdgeS001G019082E2AtanH5)) = N3.frac (1208835079444877670719077) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1208835079444877670719077 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1208835079444877670719077 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G019082E2AtanDown ^ 2)) * q11EdgeS001G019082E2AtanH5)) = q11EdgeS001G019082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082E2AtanDown ^ 2) 4 1 q11EdgeS001G019082E2AtanH5 q11EdgeS001G019082E2AtanH4 q11EdgeS001G019082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3f0913266d8de202 : q11EdgeS001G019082E2AtanH3 = N3.frac (13152576277942137277431613830130056945046358281565) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G019082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082E2AtanH3_exact : hsum (-q11EdgeS001G019082E2AtanDown ^ 2) 3 3 = q11EdgeS001G019082E2AtanH3 := by
  have hBridge1 : q11EdgeS001G019082E2AtanDown = N3.frac (10531127761) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10531127761 : Int) * (10531127761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (110904651918504873121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G019082E2AtanDown * q11EdgeS001G019082E2AtanDown) = N3.frac (110904651918504873121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082E2AtanDown ^ 2) = (q11EdgeS001G019082E2AtanDown * q11EdgeS001G019082E2AtanDown) := pow_two q11EdgeS001G019082E2AtanDown
  have hBridge8 : (q11EdgeS001G019082E2AtanDown ^ 2) = N3.frac (110904651918504873121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082E2AtanDown ^ 2)) = N3.frac (-110904651918504873121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (110904651918504873121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082E2AtanH3 = N3.frac (13152576277942137277431613830130056945046358281565) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3f0913266d8de202
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082E2AtanH4 = N3.frac (1208835079444877670719077) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fbeb1088bb9b37c5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-110904651918504873121 : Int) * (1208835079444877670719077 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-134065433712712343078523473784318836719229317 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G019082E2AtanDown ^ 2)) * q11EdgeS001G019082E2AtanH4) = N3.frac (-134065433712712343078523473784318836719229317) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-134065433712712343078523473784318836719229317 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13152576277942137277431613830130056945046358281565 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G019082E2AtanDown ^ 2)) * q11EdgeS001G019082E2AtanH4)) = N3.frac (13152576277942137277431613830130056945046358281565) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13152576277942137277431613830130056945046358281565 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13152576277942137277431613830130056945046358281565 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G019082E2AtanDown ^ 2)) * q11EdgeS001G019082E2AtanH4)) = q11EdgeS001G019082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082E2AtanDown ^ 2) 3 2 q11EdgeS001G019082E2AtanH4 q11EdgeS001G019082E2AtanH3 q11EdgeS001G019082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3a20be5f4992a411 : q11EdgeS001G019082E2AtanH2 = N3.frac (15900581667366932711150868106301135045241713379491087597207536548834782009) (((45 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G019082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082E2AtanH2_exact : hsum (-q11EdgeS001G019082E2AtanDown ^ 2) 2 4 = q11EdgeS001G019082E2AtanH2 := by
  have hBridge1 : q11EdgeS001G019082E2AtanDown = N3.frac (10531127761) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10531127761 : Int) * (10531127761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (110904651918504873121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G019082E2AtanDown * q11EdgeS001G019082E2AtanDown) = N3.frac (110904651918504873121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082E2AtanDown ^ 2) = (q11EdgeS001G019082E2AtanDown * q11EdgeS001G019082E2AtanDown) := pow_two q11EdgeS001G019082E2AtanDown
  have hBridge8 : (q11EdgeS001G019082E2AtanDown ^ 2) = N3.frac (110904651918504873121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082E2AtanDown ^ 2)) = N3.frac (-110904651918504873121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (110904651918504873121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082E2AtanH2 = N3.frac (15900581667366932711150868106301135045241713379491087597207536548834782009) (((45 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3a20be5f4992a411
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082E2AtanH3 = N3.frac (13152576277942137277431613830130056945046358281565) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3f0913266d8de202
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((9 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-110904651918504873121 : Int) * (13152576277942137277431613830130056945046358281565 : Int) * (((9 * 2 ^ 240 : Nat) : Int) : Int) = (-208383127705251019761880077026319441128338477896605177383852559759195 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G019082E2AtanDown ^ 2)) * q11EdgeS001G019082E2AtanH3) = N3.frac (-208383127705251019761880077026319441128338477896605177383852559759195) (((9 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((45 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 240 : Nat) : Int) + (-208383127705251019761880077026319441128338477896605177383852559759195 : Int) * 5) * (((45 * 2 ^ 240 : Nat) : Int) : Int) = (15900581667366932711150868106301135045241713379491087597207536548834782009 : Int) * 5 * ((9 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G019082E2AtanDown ^ 2)) * q11EdgeS001G019082E2AtanH3)) = N3.frac (15900581667366932711150868106301135045241713379491087597207536548834782009) (((45 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (15900581667366932711150868106301135045241713379491087597207536548834782009 : Int) * ((45 * 2 ^ 240 : Nat) : Int) = (15900581667366932711150868106301135045241713379491087597207536548834782009 : Int) * ((45 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G019082E2AtanDown ^ 2)) * q11EdgeS001G019082E2AtanH3)) = q11EdgeS001G019082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082E2AtanDown ^ 2) 2 3 q11EdgeS001G019082E2AtanH3 q11EdgeS001G019082E2AtanH2 q11EdgeS001G019082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_26a075059c1fbb90 : q11EdgeS001G019082E2AtanH1 = N3.frac (32038042090338530146417119958551598788105604304331449033035639277380754215642546564815863065568551) (((45 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G019082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082E2AtanH1_exact : hsum (-q11EdgeS001G019082E2AtanDown ^ 2) 1 5 = q11EdgeS001G019082E2AtanH1 := by
  have hBridge1 : q11EdgeS001G019082E2AtanDown = N3.frac (10531127761) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10531127761 : Int) * (10531127761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (110904651918504873121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G019082E2AtanDown * q11EdgeS001G019082E2AtanDown) = N3.frac (110904651918504873121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082E2AtanDown ^ 2) = (q11EdgeS001G019082E2AtanDown * q11EdgeS001G019082E2AtanDown) := pow_two q11EdgeS001G019082E2AtanDown
  have hBridge8 : (q11EdgeS001G019082E2AtanDown ^ 2) = N3.frac (110904651918504873121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082E2AtanDown ^ 2)) = N3.frac (-110904651918504873121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (110904651918504873121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082E2AtanH1 = N3.frac (32038042090338530146417119958551598788105604304331449033035639277380754215642546564815863065568551) (((45 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_26a075059c1fbb90
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082E2AtanH2 = N3.frac (15900581667366932711150868106301135045241713379491087597207536548834782009) (((45 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3a20be5f4992a411
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((45 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt22 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt23 : (-110904651918504873121 : Int) * (15900581667366932711150868106301135045241713379491087597207536548834782009 : Int) * (((45 * 2 ^ 320 : Nat) : Int) : Int) = (-1763448475121089508205633991682930934963531018342516169984839952541671067061685528568238480089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((45 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G019082E2AtanDown ^ 2)) * q11EdgeS001G019082E2AtanH2) = N3.frac (-1763448475121089508205633991682930934963531018342516169984839952541671067061685528568238480089) (((45 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt27 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((45 * 2 ^ 320 : Nat) : Int) + (-1763448475121089508205633991682930934963531018342516169984839952541671067061685528568238480089 : Int) * 3) * (((45 * 2 ^ 320 : Nat) : Int) : Int) = (32038042090338530146417119958551598788105604304331449033035639277380754215642546564815863065568551 : Int) * 3 * ((45 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G019082E2AtanDown ^ 2)) * q11EdgeS001G019082E2AtanH2)) = N3.frac (32038042090338530146417119958551598788105604304331449033035639277380754215642546564815863065568551) (((45 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (32038042090338530146417119958551598788105604304331449033035639277380754215642546564815863065568551 : Int) * ((45 * 2 ^ 320 : Nat) : Int) = (32038042090338530146417119958551598788105604304331449033035639277380754215642546564815863065568551 : Int) * ((45 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G019082E2AtanDown ^ 2)) * q11EdgeS001G019082E2AtanH2)) = q11EdgeS001G019082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082E2AtanDown ^ 2) 1 4 q11EdgeS001G019082E2AtanH2 q11EdgeS001G019082E2AtanH1 q11EdgeS001G019082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_879d9fee47fc4f3b : q11EdgeS001G019082E2AtanH0 = N3.frac (116197691346004707131573389721294033554987402129294741464790838950219704708025509409190472702327646215642643885733654384249) (((45 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G019082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082E2AtanH0_exact : hsum (-q11EdgeS001G019082E2AtanDown ^ 2) 0 6 = q11EdgeS001G019082E2AtanH0 := by
  have hBridge1 : q11EdgeS001G019082E2AtanDown = N3.frac (10531127761) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10531127761 : Int) * (10531127761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (110904651918504873121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G019082E2AtanDown * q11EdgeS001G019082E2AtanDown) = N3.frac (110904651918504873121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082E2AtanDown ^ 2) = (q11EdgeS001G019082E2AtanDown * q11EdgeS001G019082E2AtanDown) := pow_two q11EdgeS001G019082E2AtanDown
  have hBridge8 : (q11EdgeS001G019082E2AtanDown ^ 2) = N3.frac (110904651918504873121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082E2AtanDown ^ 2)) = N3.frac (-110904651918504873121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (110904651918504873121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082E2AtanH0 = N3.frac (116197691346004707131573389721294033554987402129294741464790838950219704708025509409190472702327646215642643885733654384249) (((45 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_879d9fee47fc4f3b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082E2AtanH1 = N3.frac (32038042090338530146417119958551598788105604304331449033035639277380754215642546564815863065568551) (((45 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_26a075059c1fbb90
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt22 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt23 : (-110904651918504873121 : Int) * (32038042090338530146417119958551598788105604304331449033035639277380754215642546564815863065568551 : Int) * (((45 * 2 ^ 400 : Nat) : Int) : Int) = (-3553167906179402942973018841500789849358548020316612588832094109438282732344349143568195278556198972998853039982817671 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((45 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G019082E2AtanDown ^ 2)) * q11EdgeS001G019082E2AtanH1) = N3.frac (-3553167906179402942973018841500789849358548020316612588832094109438282732344349143568195278556198972998853039982817671) (((45 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt27 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((45 * 2 ^ 400 : Nat) : Int) + (-3553167906179402942973018841500789849358548020316612588832094109438282732344349143568195278556198972998853039982817671 : Int) * 1) * (((45 * 2 ^ 400 : Nat) : Int) : Int) = (116197691346004707131573389721294033554987402129294741464790838950219704708025509409190472702327646215642643885733654384249 : Int) * 1 * ((45 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G019082E2AtanDown ^ 2)) * q11EdgeS001G019082E2AtanH1)) = N3.frac (116197691346004707131573389721294033554987402129294741464790838950219704708025509409190472702327646215642643885733654384249) (((45 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (116197691346004707131573389721294033554987402129294741464790838950219704708025509409190472702327646215642643885733654384249 : Int) * ((45 * 2 ^ 400 : Nat) : Int) = (116197691346004707131573389721294033554987402129294741464790838950219704708025509409190472702327646215642643885733654384249 : Int) * ((45 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G019082E2AtanDown ^ 2)) * q11EdgeS001G019082E2AtanH1)) = q11EdgeS001G019082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082E2AtanDown ^ 2) 0 5 q11EdgeS001G019082E2AtanH1 q11EdgeS001G019082E2AtanH0 q11EdgeS001G019082E2AtanH1_exact hBridge33
theorem q11EdgeS001G019082E2AtanP0_exact : (q11EdgeS001G019082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G019082E2AtanP0 := by
  have hBridge1 : q11EdgeS001G019082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G019082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8b7bd391245524ab : q11EdgeS001G019082E2AtanP1 = N3.frac (110904651918504873121) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G019082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082E2AtanP1_exact : (q11EdgeS001G019082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G019082E2AtanP1 := by
  have hBridge1 : q11EdgeS001G019082E2AtanP1 = N3.frac (110904651918504873121) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8b7bd391245524ab
  have hBridge2 : q11EdgeS001G019082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G019082E2AtanDown = N3.frac (10531127761) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10531127761 : Int) * (10531127761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (110904651918504873121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G019082E2AtanDown * q11EdgeS001G019082E2AtanDown) = N3.frac (110904651918504873121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082E2AtanDown ^ 2) = (q11EdgeS001G019082E2AtanDown * q11EdgeS001G019082E2AtanDown) := pow_two q11EdgeS001G019082E2AtanDown
  have hBridge10 : (q11EdgeS001G019082E2AtanDown ^ 2) = N3.frac (110904651918504873121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (110904651918504873121 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (110904651918504873121 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082E2AtanP0 * (q11EdgeS001G019082E2AtanDown ^ 2)) = N3.frac (110904651918504873121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (110904651918504873121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (110904651918504873121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082E2AtanP0 * (q11EdgeS001G019082E2AtanDown ^ 2)) = q11EdgeS001G019082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082E2AtanDown ^ 2) 0 q11EdgeS001G019082E2AtanP0 q11EdgeS001G019082E2AtanP1 q11EdgeS001G019082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5708ea5905d6cdda : q11EdgeS001G019082E2AtanP2 = N3.frac (12299841817164726634218773489024308280641) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G019082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082E2AtanP2_exact : (q11EdgeS001G019082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G019082E2AtanP2 := by
  have hBridge1 : q11EdgeS001G019082E2AtanP2 = N3.frac (12299841817164726634218773489024308280641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5708ea5905d6cdda
  have hBridge2 : q11EdgeS001G019082E2AtanP1 = N3.frac (110904651918504873121) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8b7bd391245524ab
  have hBridge3 : q11EdgeS001G019082E2AtanDown = N3.frac (10531127761) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10531127761 : Int) * (10531127761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (110904651918504873121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G019082E2AtanDown * q11EdgeS001G019082E2AtanDown) = N3.frac (110904651918504873121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082E2AtanDown ^ 2) = (q11EdgeS001G019082E2AtanDown * q11EdgeS001G019082E2AtanDown) := pow_two q11EdgeS001G019082E2AtanDown
  have hBridge10 : (q11EdgeS001G019082E2AtanDown ^ 2) = N3.frac (110904651918504873121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (110904651918504873121 : Int) * (110904651918504873121 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (12299841817164726634218773489024308280641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082E2AtanP1 * (q11EdgeS001G019082E2AtanDown ^ 2)) = N3.frac (12299841817164726634218773489024308280641) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12299841817164726634218773489024308280641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (12299841817164726634218773489024308280641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082E2AtanP1 * (q11EdgeS001G019082E2AtanDown ^ 2)) = q11EdgeS001G019082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082E2AtanDown ^ 2) 1 q11EdgeS001G019082E2AtanP1 q11EdgeS001G019082E2AtanP2 q11EdgeS001G019082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6ac7328b43795944 : q11EdgeS001G019082E2AtanP3 = N3.frac (1364109675385324464561695048568057160873410924685951365550561) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G019082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082E2AtanP3_exact : (q11EdgeS001G019082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G019082E2AtanP3 := by
  have hBridge1 : q11EdgeS001G019082E2AtanP3 = N3.frac (1364109675385324464561695048568057160873410924685951365550561) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6ac7328b43795944
  have hBridge2 : q11EdgeS001G019082E2AtanP2 = N3.frac (12299841817164726634218773489024308280641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5708ea5905d6cdda
  have hBridge3 : q11EdgeS001G019082E2AtanDown = N3.frac (10531127761) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10531127761 : Int) * (10531127761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (110904651918504873121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G019082E2AtanDown * q11EdgeS001G019082E2AtanDown) = N3.frac (110904651918504873121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082E2AtanDown ^ 2) = (q11EdgeS001G019082E2AtanDown * q11EdgeS001G019082E2AtanDown) := pow_two q11EdgeS001G019082E2AtanDown
  have hBridge10 : (q11EdgeS001G019082E2AtanDown ^ 2) = N3.frac (110904651918504873121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12299841817164726634218773489024308280641 : Int) * (110904651918504873121 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1364109675385324464561695048568057160873410924685951365550561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082E2AtanP2 * (q11EdgeS001G019082E2AtanDown ^ 2)) = N3.frac (1364109675385324464561695048568057160873410924685951365550561) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1364109675385324464561695048568057160873410924685951365550561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1364109675385324464561695048568057160873410924685951365550561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082E2AtanP2 * (q11EdgeS001G019082E2AtanDown ^ 2)) = q11EdgeS001G019082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082E2AtanDown ^ 2) 2 q11EdgeS001G019082E2AtanP2 q11EdgeS001G019082E2AtanP3 q11EdgeS001G019082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b6ec658a2a59269e : q11EdgeS001G019082E2AtanP4 = N3.frac (151286108727274084576902601437525400636413769063390507720523436345405721615370881) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G019082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082E2AtanP4_exact : (q11EdgeS001G019082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G019082E2AtanP4 := by
  have hBridge1 : q11EdgeS001G019082E2AtanP4 = N3.frac (151286108727274084576902601437525400636413769063390507720523436345405721615370881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b6ec658a2a59269e
  have hBridge2 : q11EdgeS001G019082E2AtanP3 = N3.frac (1364109675385324464561695048568057160873410924685951365550561) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6ac7328b43795944
  have hBridge3 : q11EdgeS001G019082E2AtanDown = N3.frac (10531127761) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10531127761 : Int) * (10531127761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (110904651918504873121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G019082E2AtanDown * q11EdgeS001G019082E2AtanDown) = N3.frac (110904651918504873121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082E2AtanDown ^ 2) = (q11EdgeS001G019082E2AtanDown * q11EdgeS001G019082E2AtanDown) := pow_two q11EdgeS001G019082E2AtanDown
  have hBridge10 : (q11EdgeS001G019082E2AtanDown ^ 2) = N3.frac (110904651918504873121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1364109675385324464561695048568057160873410924685951365550561 : Int) * (110904651918504873121 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (151286108727274084576902601437525400636413769063390507720523436345405721615370881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082E2AtanP3 * (q11EdgeS001G019082E2AtanDown ^ 2)) = N3.frac (151286108727274084576902601437525400636413769063390507720523436345405721615370881) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (151286108727274084576902601437525400636413769063390507720523436345405721615370881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (151286108727274084576902601437525400636413769063390507720523436345405721615370881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082E2AtanP3 * (q11EdgeS001G019082E2AtanDown ^ 2)) = q11EdgeS001G019082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082E2AtanDown ^ 2) 3 q11EdgeS001G019082E2AtanP3 q11EdgeS001G019082E2AtanP4 q11EdgeS001G019082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5ad23ad3cac2dc3a : q11EdgeS001G019082E2AtanP5 = N3.frac (16778333228503414632860559519920199761765747269333842741484350545123086837299666056461209216262989601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G019082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082E2AtanP5_exact : (q11EdgeS001G019082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G019082E2AtanP5 := by
  have hBridge1 : q11EdgeS001G019082E2AtanP5 = N3.frac (16778333228503414632860559519920199761765747269333842741484350545123086837299666056461209216262989601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5ad23ad3cac2dc3a
  have hBridge2 : q11EdgeS001G019082E2AtanP4 = N3.frac (151286108727274084576902601437525400636413769063390507720523436345405721615370881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b6ec658a2a59269e
  have hBridge3 : q11EdgeS001G019082E2AtanDown = N3.frac (10531127761) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10531127761 : Int) * (10531127761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (110904651918504873121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G019082E2AtanDown * q11EdgeS001G019082E2AtanDown) = N3.frac (110904651918504873121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082E2AtanDown ^ 2) = (q11EdgeS001G019082E2AtanDown * q11EdgeS001G019082E2AtanDown) := pow_two q11EdgeS001G019082E2AtanDown
  have hBridge10 : (q11EdgeS001G019082E2AtanDown ^ 2) = N3.frac (110904651918504873121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (151286108727274084576902601437525400636413769063390507720523436345405721615370881 : Int) * (110904651918504873121 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (16778333228503414632860559519920199761765747269333842741484350545123086837299666056461209216262989601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082E2AtanP4 * (q11EdgeS001G019082E2AtanDown ^ 2)) = N3.frac (16778333228503414632860559519920199761765747269333842741484350545123086837299666056461209216262989601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16778333228503414632860559519920199761765747269333842741484350545123086837299666056461209216262989601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (16778333228503414632860559519920199761765747269333842741484350545123086837299666056461209216262989601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082E2AtanP4 * (q11EdgeS001G019082E2AtanDown ^ 2)) = q11EdgeS001G019082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082E2AtanDown ^ 2) 4 q11EdgeS001G019082E2AtanP4 q11EdgeS001G019082E2AtanP5 q11EdgeS001G019082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_cd2815638da3ce32 : q11EdgeS001G019082E2AtanP6 = N3.frac (1860795206479855285394080643292320321558285098885294954276438560626985898388781307230171644613203779357407364234647414721) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G019082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082E2AtanP6_exact : (q11EdgeS001G019082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G019082E2AtanP6 := by
  have hBridge1 : q11EdgeS001G019082E2AtanP6 = N3.frac (1860795206479855285394080643292320321558285098885294954276438560626985898388781307230171644613203779357407364234647414721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_cd2815638da3ce32
  have hBridge2 : q11EdgeS001G019082E2AtanP5 = N3.frac (16778333228503414632860559519920199761765747269333842741484350545123086837299666056461209216262989601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5ad23ad3cac2dc3a
  have hBridge3 : q11EdgeS001G019082E2AtanDown = N3.frac (10531127761) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10531127761 : Int) * (10531127761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (110904651918504873121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G019082E2AtanDown * q11EdgeS001G019082E2AtanDown) = N3.frac (110904651918504873121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082E2AtanDown ^ 2) = (q11EdgeS001G019082E2AtanDown * q11EdgeS001G019082E2AtanDown) := pow_two q11EdgeS001G019082E2AtanDown
  have hBridge10 : (q11EdgeS001G019082E2AtanDown ^ 2) = N3.frac (110904651918504873121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16778333228503414632860559519920199761765747269333842741484350545123086837299666056461209216262989601 : Int) * (110904651918504873121 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1860795206479855285394080643292320321558285098885294954276438560626985898388781307230171644613203779357407364234647414721 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082E2AtanP5 * (q11EdgeS001G019082E2AtanDown ^ 2)) = N3.frac (1860795206479855285394080643292320321558285098885294954276438560626985898388781307230171644613203779357407364234647414721) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1860795206479855285394080643292320321558285098885294954276438560626985898388781307230171644613203779357407364234647414721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1860795206479855285394080643292320321558285098885294954276438560626985898388781307230171644613203779357407364234647414721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082E2AtanP5 * (q11EdgeS001G019082E2AtanDown ^ 2)) = q11EdgeS001G019082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082E2AtanDown ^ 2) 5 q11EdgeS001G019082E2AtanP5 q11EdgeS001G019082E2AtanP6 q11EdgeS001G019082E2AtanP5_exact hBridge19
def q11EdgeS001G019082E2AtanSeries : QI := ⟨((19231598624120857524489576151705348395786934326560510105689202026754345636939603635341503567034908208012140333524386741206947492792010443302128030515394893187 : Rat) / (585 * 2 ^ 520)), ((19231598625947080426424433370728067859831734110279683907512578032028221056440832391395567917481235703290082734310641600215248881867876612034563326787859917437 : Rat) / (585 * 2 ^ 520))⟩
def q11EdgeS001G019082E2AtanShifted : QI := ⟨((48745853185469939205993655718242128463786828543168412658247221808890145985140343193499499920363974174517672371120770684789928073174016824294245275825876253592601059881607187 : Rat) / (55789947509765625 * 2 ^ 520)), ((48745853185644101394137458728247996054434450818633594851424063130440296769060344211992924060601206028553015521314290827695165245419031250590875339765190071654463605519720429 : Rat) / (55789947509765625 * 2 ^ 520))⟩
def q11EdgeS001G019082E2AtanPositive : QI := ⟨((252051198482674040553563432542731204684908832479183633173092590462710575363208508419287672662773954380364865335800684424385733656655411546903978841775263748390795092300357651 : Rat) / (55789947509765625 * 2 ^ 520)), ((252051198482848202742664702305546693772535312740970888118292799582728322598052372162949215938459553541703564987999531533257605184007737293970804953254249043920756232258363373 : Rat) / (55789947509765625 * 2 ^ 520))⟩
def q11EdgeS001G019082E2AtanValue : QI := ⟨((1447221131769 : Rat) / 1099511627776), ((1447221131771 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_9650778702a4bcd2 : q11EdgeS001G019082E2AtanSeries.lo = N3.frac (19231598624120857524489576151705348395786934326560510105689202026754345636939603635341503567034908208012140333524386741206947492792010443302128030515394893187) (((585 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G019082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_71548cb6d706e156 : q11EdgeS001G019082E2AtanSeries.hi = N3.frac (19231598625947080426424433370728067859831734110279683907512578032028221056440832391395567917481235703290082734310641600215248881867876612034563326787859917437) (((585 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G019082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082E2AtanSeries_exact : atser q11EdgeS001G019082E2AtanRatio = q11EdgeS001G019082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G019082E2AtanRatio q11EdgeS001G019082E2AtanDown q11EdgeS001G019082E2AtanUp q11EdgeS001G019082E2AtanH0 q11EdgeS001G019082E2AtanP6 q11EdgeS001G019082E2AtanSeries
    q11EdgeS001G019082E2AtanDown_exact q11EdgeS001G019082E2AtanUp_exact q11EdgeS001G019082E2AtanH0_exact q11EdgeS001G019082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082E2AtanDown = N3.frac (10531127761) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G019082E2AtanUp = N3.frac (5265563881) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G019082E2AtanH0 = N3.frac (116197691346004707131573389721294033554987402129294741464790838950219704708025509409190472702327646215642643885733654384249) (((45 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_879d9fee47fc4f3b
  have hBridge7 : q11EdgeS001G019082E2AtanP6 = N3.frac (1860795206479855285394080643292320321558285098885294954276438560626985898388781307230171644613203779357407364234647414721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_cd2815638da3ce32
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (10531127761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10531127761 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G019082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt14 : (((45 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt15 : (10531127761 : Int) * (116197691346004707131573389721294033554987402129294741464790838950219704708025509409190472702327646215642643885733654384249 : Int) * (((45 * 2 ^ 440 : Nat) : Int) : Int) = (1223692733098019627709987204102791649614593350569086363191176608127138829299909841635292495612195364379340839480486599537944005036489 : Int) * 1099511627776 * ((45 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G019082E2AtanDown * q11EdgeS001G019082E2AtanH0) = N3.frac (1223692733098019627709987204102791649614593350569086363191176608127138829299909841635292495612195364379340839480486599537944005036489) (((45 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (10531127761 : Int) * (1860795206479855285394080643292320321558285098885294954276438560626985898388781307230171644613203779357407364234647414721 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (19596272056495731083276180487648492976466902984423559847653827794029732760277619995529530623381136427940911434477333907215203169681 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G019082E2AtanDown * q11EdgeS001G019082E2AtanP6) = N3.frac (19596272056495731083276180487648492976466902984423559847653827794029732760277619995529530623381136427940911434477333907215203169681) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (19596272056495731083276180487648492976466902984423559847653827794029732760277619995529530623381136427940911434477333907215203169681 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (19596272056495731083276180487648492976466902984423559847653827794029732760277619995529530623381136427940911434477333907215203169681 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G019082E2AtanDown * q11EdgeS001G019082E2AtanP6) / (13 : Rat)) = N3.frac (19596272056495731083276180487648492976466902984423559847653827794029732760277619995529530623381136427940911434477333907215203169681) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((45 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt32 : ((1223692733098019627709987204102791649614593350569086363191176608127138829299909841635292495612195364379340839480486599537944005036489 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (19596272056495731083276180487648492976466902984423559847653827794029732760277619995529530623381136427940911434477333907215203169681 : Int) * ((45 * 2 ^ 440 : Nat) : Int)) * (((585 * 2 ^ 520 : Nat) : Int) : Int) = (19231598624120857524489576151705348395786934326560510105689202026754345636939603635341503567034908208012140333524386741206947492792010443302128030515394893187 : Int) * ((45 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G019082E2AtanDown * q11EdgeS001G019082E2AtanH0) - ((q11EdgeS001G019082E2AtanDown * q11EdgeS001G019082E2AtanP6) / (13 : Rat))) = N3.frac (19231598624120857524489576151705348395786934326560510105689202026754345636939603635341503567034908208012140333524386741206947492792010443302128030515394893187) (((585 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((45 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt37 : ((1223692733098019627709987204102791649614593350569086363191176608127138829299909841635292495612195364379340839480486599537944005036489 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (19596272056495731083276180487648492976466902984423559847653827794029732760277619995529530623381136427940911434477333907215203169681 : Int) * ((45 * 2 ^ 440 : Nat) : Int)) * (((585 * 2 ^ 520 : Nat) : Int) : Int) = (19231598624120857524489577915369833480402731821416753994053569908775614235059989924186005029710856632997939931182142845509226007474039546262179679883680164477 : Int) * ((45 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G019082E2AtanDown * q11EdgeS001G019082E2AtanH0) + ((q11EdgeS001G019082E2AtanDown * q11EdgeS001G019082E2AtanP6) / (13 : Rat))) = N3.frac (19231598624120857524489577915369833480402731821416753994053569908775614235059989924186005029710856632997939931182142845509226007474039546262179679883680164477) (((585 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((5265563881 : Int) * 1099511627776 - (10531127761 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G019082E2AtanUp - q11EdgeS001G019082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt47 : ((19231598624120857524489577915369833480402731821416753994053569908775614235059989924186005029710856632997939931182142845509226007474039546262179679883680164477 : Int) * 1099511627776 + (1 : Int) * ((585 * 2 ^ 520 : Nat) : Int)) * (((585 * 2 ^ 520 : Nat) : Int) : Int) = (19231598625947080426424433370728067859831734110279683907512578032028221056440832391395567917481235703290082734310641600215248881867876612034563326787859917437 : Int) * ((585 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G019082E2AtanDown * q11EdgeS001G019082E2AtanH0) + ((q11EdgeS001G019082E2AtanDown * q11EdgeS001G019082E2AtanP6) / (13 : Rat))) + (q11EdgeS001G019082E2AtanUp - q11EdgeS001G019082E2AtanDown)) = N3.frac (19231598625947080426424433370728067859831734110279683907512578032028221056440832391395567917481235703290082734310641600215248881867876612034563326787859917437) (((585 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G019082E2AtanSeries.lo = N3.frac (19231598624120857524489576151705348395786934326560510105689202026754345636939603635341503567034908208012140333524386741206947492792010443302128030515394893187) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9650778702a4bcd2
  have hBridge52 : q11EdgeS001G019082E2AtanSeries.hi = N3.frac (19231598625947080426424433370728067859831734110279683907512578032028221056440832391395567917481235703290082734310641600215248881867876612034563326787859917437) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_71548cb6d706e156
  have hInt53 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt54 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt55 : (19231598624120857524489576151705348395786934326560510105689202026754345636939603635341503567034908208012140333524386741206947492792010443302128030515394893187 : Int) * ((585 * 2 ^ 520 : Nat) : Int) = (19231598624120857524489576151705348395786934326560510105689202026754345636939603635341503567034908208012140333524386741206947492792010443302128030515394893187 : Int) * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G019082E2AtanDown * q11EdgeS001G019082E2AtanH0) - ((q11EdgeS001G019082E2AtanDown * q11EdgeS001G019082E2AtanP6) / (13 : Rat))) = q11EdgeS001G019082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt58 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt59 : (19231598625947080426424433370728067859831734110279683907512578032028221056440832391395567917481235703290082734310641600215248881867876612034563326787859917437 : Int) * ((585 * 2 ^ 520 : Nat) : Int) = (19231598625947080426424433370728067859831734110279683907512578032028221056440832391395567917481235703290082734310641600215248881867876612034563326787859917437 : Int) * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G019082E2AtanDown * q11EdgeS001G019082E2AtanH0) + ((q11EdgeS001G019082E2AtanDown * q11EdgeS001G019082E2AtanP6) / (13 : Rat))) + (q11EdgeS001G019082E2AtanUp - q11EdgeS001G019082E2AtanDown)) = q11EdgeS001G019082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_7d3173cb14fd4027 : q11EdgeS001G019082E2AtanShifted.lo = N3.frac (48745853185469939205993655718242128463786828543168412658247221808890145985140343193499499920363974174517672371120770684789928073174016824294245275825876253592601059881607187) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G019082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9c7ea2f3786d32c8 : q11EdgeS001G019082E2AtanShifted.hi = N3.frac (48745853185644101394137458728247996054434450818633594851424063130440296769060344211992924060601206028553015521314290827695165245419031250590875339765190071654463605519720429) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G019082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082E2AtanShifted_exact : atanS q11EdgeS001G019082E2AtanReduced = q11EdgeS001G019082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G019082E2AtanReduced q11EdgeS001G019082E2AtanRatio q11EdgeS001G019082E2AtanIndex q11EdgeS001G019082E2AtanSeries q11EdgeS001G019082E2AtanShifted
    q11EdgeS001G019082E2AtanIndex_exact q11EdgeS001G019082E2AtanRatio_exact q11EdgeS001G019082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS001G019082E2AtanSeries.lo = N3.frac (19231598624120857524489576151705348395786934326560510105689202026754345636939603635341503567034908208012140333524386741206947492792010443302128030515394893187) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9650778702a4bcd2
  have hBridge9 : q11EdgeS001G019082E2AtanSeries.hi = N3.frac (19231598625947080426424433370728067859831734110279683907512578032028221056440832391395567917481235703290082734310641600215248881867876612034563326787859917437) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_71548cb6d706e156
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt12 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt13 : ((244978663126864154172 : Int) * ((585 * 2 ^ 520 : Nat) : Int) + (19231598624120857524489576151705348395786934326560510105689202026754345636939603635341503567034908208012140333524386741206947492792010443302128030515394893187 : Int) * 1000000000000000000000) * (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) = (48745853185469939205993655718242128463786828543168412658247221808890145985140343193499499920363974174517672371120770684789928073174016824294245275825876253592601059881607187 : Int) * 1000000000000000000000 * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS001G019082E2AtanSeries.lo) = N3.frac (48745853185469939205993655718242128463786828543168412658247221808890145985140343193499499920363974174517672371120770684789928073174016824294245275825876253592601059881607187) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt17 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt18 : ((244978663126864154174 : Int) * ((585 * 2 ^ 520 : Nat) : Int) + (19231598625947080426424433370728067859831734110279683907512578032028221056440832391395567917481235703290082734310641600215248881867876612034563326787859917437 : Int) * 1000000000000000000000) * (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) = (48745853185644101394137458728247996054434450818633594851424063130440296769060344211992924060601206028553015521314290827695165245419031250590875339765190071654463605519720429 : Int) * 1000000000000000000000 * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS001G019082E2AtanSeries.hi) = N3.frac (48745853185644101394137458728247996054434450818633594851424063130440296769060344211992924060601206028553015521314290827695165245419031250590875339765190071654463605519720429) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS001G019082E2AtanShifted.lo = N3.frac (48745853185469939205993655718242128463786828543168412658247221808890145985140343193499499920363974174517672371120770684789928073174016824294245275825876253592601059881607187) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7d3173cb14fd4027
  have hBridge21 : q11EdgeS001G019082E2AtanShifted.hi = N3.frac (48745853185644101394137458728247996054434450818633594851424063130440296769060344211992924060601206028553015521314290827695165245419031250590875339765190071654463605519720429) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9c7ea2f3786d32c8
  have hInt22 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt23 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt24 : (48745853185469939205993655718242128463786828543168412658247221808890145985140343193499499920363974174517672371120770684789928073174016824294245275825876253592601059881607187 : Int) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) = (48745853185469939205993655718242128463786828543168412658247221808890145985140343193499499920363974174517672371120770684789928073174016824294245275825876253592601059881607187 : Int) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS001G019082E2AtanSeries.lo) = q11EdgeS001G019082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt27 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt28 : (48745853185644101394137458728247996054434450818633594851424063130440296769060344211992924060601206028553015521314290827695165245419031250590875339765190071654463605519720429 : Int) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) = (48745853185644101394137458728247996054434450818633594851424063130440296769060344211992924060601206028553015521314290827695165245419031250590875339765190071654463605519720429 : Int) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS001G019082E2AtanSeries.hi) = q11EdgeS001G019082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS001G019082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_9d8baf2be7b47fa5 : q11EdgeS001G019082E2AtanPositive.lo = N3.frac (252051198482674040553563432542731204684908832479183633173092590462710575363208508419287672662773954380364865335800684424385733656655411546903978841775263748390795092300357651) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G019082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1f6eb4875dc2feec : q11EdgeS001G019082E2AtanPositive.hi = N3.frac (252051198482848202742664702305546693772535312740970888118292799582728322598052372162949215938459553541703564987999531533257605184007737293970804953254249043920756232258363373) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G019082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082E2AtanPositive_exact : atanP q11EdgeS001G019082E2AtanMagnitude = q11EdgeS001G019082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G019082E2AtanMagnitude q11EdgeS001G019082E2AtanReduced q11EdgeS001G019082E2AtanShifted q11EdgeS001G019082E2AtanPositive
    q11EdgeS001G019082E2AtanReduced_exact q11EdgeS001G019082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082E2AtanMagnitude = N3.frac (125598652184710364969) (32680902012500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (32680902012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32680902012499999999 rfl
  have hInt7 : (1 : Int) * 32680902012500000000 < (125598652184710364969 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92917750172210364968 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G019082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G019082E2AtanShifted.lo = N3.frac (48745853185469939205993655718242128463786828543168412658247221808890145985140343193499499920363974174517672371120770684789928073174016824294245275825876253592601059881607187) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7d3173cb14fd4027
  have hBridge24 : q11EdgeS001G019082E2AtanShifted.hi = N3.frac (48745853185644101394137458728247996054434450818633594851424063130440296769060344211992924060601206028553015521314290827695165245419031250590875339765190071654463605519720429) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9c7ea2f3786d32c8
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt32 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt33 : ((157079632679489661923 : Int) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) - (48745853185644101394137458728247996054434450818633594851424063130440296769060344211992924060601206028553015521314290827695165245419031250590875339765190071654463605519720429 : Int) * 100000000000000000000) * (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) = (252051198482674040553563432542731204684908832479183633173092590462710575363208508419287672662773954380364865335800684424385733656655411546903978841775263748390795092300357651 : Int) * 100000000000000000000 * ((55789947509765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G019082E2AtanShifted.hi) = N3.frac (252051198482674040553563432542731204684908832479183633173092590462710575363208508419287672662773954380364865335800684424385733656655411546903978841775263748390795092300357651) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt42 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt43 : ((314159265358979323847 : Int) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) - (48745853185469939205993655718242128463786828543168412658247221808890145985140343193499499920363974174517672371120770684789928073174016824294245275825876253592601059881607187 : Int) * 200000000000000000000) * (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) = (252051198482848202742664702305546693772535312740970888118292799582728322598052372162949215938459553541703564987999531533257605184007737293970804953254249043920756232258363373 : Int) * 200000000000000000000 * ((55789947509765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G019082E2AtanShifted.lo) = N3.frac (252051198482848202742664702305546693772535312740970888118292799582728322598052372162949215938459553541703564987999531533257605184007737293970804953254249043920756232258363373) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G019082E2AtanPositive.lo = N3.frac (252051198482674040553563432542731204684908832479183633173092590462710575363208508419287672662773954380364865335800684424385733656655411546903978841775263748390795092300357651) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9d8baf2be7b47fa5
  have hBridge46 : q11EdgeS001G019082E2AtanPositive.hi = N3.frac (252051198482848202742664702305546693772535312740970888118292799582728322598052372162949215938459553541703564987999531533257605184007737293970804953254249043920756232258363373) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1f6eb4875dc2feec
  have hInt47 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt48 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt49 : (252051198482674040553563432542731204684908832479183633173092590462710575363208508419287672662773954380364865335800684424385733656655411546903978841775263748390795092300357651 : Int) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) = (252051198482674040553563432542731204684908832479183633173092590462710575363208508419287672662773954380364865335800684424385733656655411546903978841775263748390795092300357651 : Int) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G019082E2AtanShifted.hi) = q11EdgeS001G019082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt52 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt53 : (252051198482848202742664702305546693772535312740970888118292799582728322598052372162949215938459553541703564987999531533257605184007737293970804953254249043920756232258363373 : Int) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) = (252051198482848202742664702305546693772535312740970888118292799582728322598052372162949215938459553541703564987999531533257605184007737293970804953254249043920756232258363373 : Int) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G019082E2AtanShifted.lo) = q11EdgeS001G019082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G019082E2AtanValue_exact : atanI q11EdgeS001G019082E2AtanArgument = q11EdgeS001G019082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G019082E2AtanArgument q11EdgeS001G019082E2AtanMagnitude q11EdgeS001G019082E2AtanPositive q11EdgeS001G019082E2AtanValue
    q11EdgeS001G019082E2AtanMagnitude_exact q11EdgeS001G019082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082E2AtanArgument = N3.frac (125598652184710364969) (32680902012500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (32680902012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32680902012499999999 rfl
  have hInt7 : (0 : Int) * 32680902012500000000 ≤ (125598652184710364969 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 125598652184710364969 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G019082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G019082E2AtanPositive.lo = N3.frac (252051198482674040553563432542731204684908832479183633173092590462710575363208508419287672662773954380364865335800684424385733656655411546903978841775263748390795092300357651) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9d8baf2be7b47fa5
  have hBridge10 : q11EdgeS001G019082E2AtanPositive.hi = N3.frac (252051198482848202742664702305546693772535312740970888118292799582728322598052372162949215938459553541703564987999531533257605184007737293970804953254249043920756232258363373) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1f6eb4875dc2feec
  have hInt11 : 0 < ((55789947509765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt12 : (1447221131769 : Int) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) ≤ (252051198482674040553563432542731204684908832479183633173092590462710575363208508419287672662773954380364865335800684424385733656655411546903978841775263748390795092300357651 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 110638972216591986297467554090581574701926229924650350219842546648521166427466434930404949665835240125140361417383464866403536289573896668825446366446988510038405157985714176 rfl
  have hInt13 : (252051198482674040553563432542731204684908832479183633173092590462710575363208508419287672662773954380364865335800684424385733656655411546903978841775263748390795092300357651 : Int) * 1099511627776 < ((1447221131769 : Int)+1) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 80854378345332313098304043173832975702747329768868939964929998385102660662207026530266350735230153068186509604078799287635673218360398824794272497531507489961594842014285823 rfl
  have hBridge14 : (rdn q11EdgeS001G019082E2AtanPositive.lo) = N3.frac (1447221131769) 1099511627776 := root129_rdn_cert (1447221131769 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((55789947509765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt16 : ((1447221131771 : Int)-1) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) < (252051198482848202742664702305546693772535312740970888118292799582728322598052372162949215938459553541703564987999531533257605184007737293970804953254249043920756232258363373 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 110638973690436330323443800307923437216491966038918667801383809806596909336245622931073905550143948784132932702184154771067316398480836457405288607384482083289832836927848447 rfl
  have hInt17 : (252051198482848202742664702305546693772535312740970888118292799582728322598052372162949215938459553541703564987999531533257605184007737293970804953254249043920756232258363373 : Int) * 1099511627776 ≤ (1447221131771 : Int) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 80854376871487969072327796956491113188181593654600622383388735227026917753427838529597394850921444409193938319278109382971893109453459036214430256594013916710167163072151552 rfl
  have hBridge18 : (rup q11EdgeS001G019082E2AtanPositive.hi) = N3.frac (1447221131771) 1099511627776 := root129_rup_cert (1447221131771 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G019082E2AtanValue.lo = N3.frac (1447221131769) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G019082E2AtanValue.hi = N3.frac (1447221131771) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1447221131769 : Int) * 1099511627776 = (1447221131769 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G019082E2AtanPositive.lo) = q11EdgeS001G019082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1447221131771 : Int) * 1099511627776 = (1447221131771 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G019082E2AtanPositive.hi) = q11EdgeS001G019082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G019082E2 : EV := ⟨⟨((-84800070579 : Rat) / 137438953472), ((-169600141087 : Rat) / 274877906944)⟩, ⟨((-484247327413 : Rat) / 549755813888), ((-1936989308245 : Rat) / 2199023255552)⟩, ⟨((1447221131769 : Rat) / 1099511627776), ((1447221131771 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G019082E2AtU_exact : edge q11EdgeS001G019082E2U q11EdgeS001G019082Y = q11EdgeS001G019082E2 := by
  refine q11Edge082_exact q11EdgeS001G019082E2U q11EdgeS001G019082Y q11EdgeS001G019082E2LogArgument q11EdgeS001G019082E2AtanArgument q11EdgeS001G019082E2LogValue q11EdgeS001G019082E2AtanValue q11EdgeS001G019082E2
    q11EdgeS001G019082E2LogArgument_exact q11EdgeS001G019082E2AtanArgument_exact q11EdgeS001G019082E2LogValue_exact q11EdgeS001G019082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082E2U = N3.frac (125598652184710364969) (313151729055571405000) := rfl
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
  have hInt18 : (0 : Int) * 313151729055571405000 ≤ (125598652184710364969 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 125598652184710364969 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G019082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62630345811114281 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62630345811114280 rfl
  have hInt22 : (0 : Int) * 62630345811114281 ≤ (6536180402500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6536180402500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G019082E2LogValue.lo = N3.frac (-484247327413) (274877906944) := rfl
  have hBridge25 : q11EdgeS001G019082E2LogValue.hi = N3.frac (-1936989308245) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-484247327413 : Int) * (549755813888 : Int) = (-484247327413 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082E2LogValue.lo) = N3.frac (-484247327413) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-1936989308245 : Int) * (2199023255552 : Int) = (-1936989308245 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082E2LogValue.hi) = N3.frac (-1936989308245) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G019082E2AtanValue.lo = N3.frac (1447221131769) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G019082E2AtanValue.hi = N3.frac (1447221131771) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-484247327413 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-1034003141301 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082E2LogValue.lo) - (1 : Rat)) = N3.frac (-1034003141301) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (172156983677380115336674672640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (125598652184710364969 : Int) * (-1034003141301 : Int) * (172156983677380115336674672640000 : Int) = (-129869400902162223860800187484669 : Int) * 313151729055571405000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS001G019082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082E2LogValue.lo) - (1 : Rat))) = N3.frac (-129869400902162223860800187484669) (172156983677380115336674672640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62630345811114281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2151962295967251441708433408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6536180402500000 : Int) * (1447221131769 : Int) * (2151962295967251441708433408 : Int) = (295603074986012748656953125 : Int) * 62630345811114281 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G019082Y * q11EdgeS001G019082E2AtanValue.lo) = N3.frac (295603074986012748656953125) (2151962295967251441708433408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (172156983677380115336674672640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2151962295967251441708433408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (172156983677380115336674672640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-129869400902162223860800187484669 : Int) * 2151962295967251441708433408 + (295603074986012748656953125 : Int) * 172156983677380115336674672640000) * (172156983677380115336674672640000 : Int) = (-106221154903281203968243937484669 : Int) * 172156983677380115336674672640000 * 2151962295967251441708433408 := rfl
  have hBridge57 : ((q11EdgeS001G019082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082E2AtanValue.lo)) = N3.frac (-106221154903281203968243937484669) (172156983677380115336674672640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-1936989308245 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4136012563797 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082E2LogValue.hi) - (1 : Rat)) = N3.frac (-4136012563797) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (688627934709520461346698690560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (125598652184710364969 : Int) * (-4136012563797 : Int) * (688627934709520461346698690560000 : Int) = (-519477603431931591819313266427293 : Int) * 313151729055571405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G019082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082E2LogValue.hi) - (1 : Rat))) = N3.frac (-519477603431931591819313266427293) (688627934709520461346698690560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62630345811114281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2151962295967251441708433408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6536180402500000 : Int) * (1447221131771 : Int) * (2151962295967251441708433408 : Int) = (295603074986421259932109375 : Int) * 62630345811114281 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G019082Y * q11EdgeS001G019082E2AtanValue.hi) = N3.frac (295603074986421259932109375) (2151962295967251441708433408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (688627934709520461346698690560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2151962295967251441708433408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (688627934709520461346698690560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-519477603431931591819313266427293 : Int) * 2151962295967251441708433408 + (295603074986421259932109375 : Int) * 688627934709520461346698690560000) * (688627934709520461346698690560000 : Int) = (-424884619436276788641038266427293 : Int) * 688627934709520461346698690560000 * 2151962295967251441708433408 := rfl
  have hBridge77 : ((q11EdgeS001G019082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082E2AtanValue.hi)) = N3.frac (-424884619436276788641038266427293) (688627934709520461346698690560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (172156983677380115336674672640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-678400564632 : Int) * 172156983677380115336674672640000 ≤ (-106221154903281203968243937484669 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 123317552300418380257766833913856 rfl
  have hInt80 : (-106221154903281203968243937484669 : Int) * 1099511627776 < ((-678400564632 : Int)+1) * 172156983677380115336674672640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48839431376961735078907838726143 rfl
  have hBridge81 : (rdn ((q11EdgeS001G019082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082E2AtanValue.lo))) = N3.frac (-678400564632) 1099511627776 := root129_rdn_cert (-678400564632 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (688627934709520461346698690560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-678400564348 : Int)-1) * 688627934709520461346698690560000 < (-424884619436276788641038266427293 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58026977169340949785220462149631 rfl
  have hInt84 : (-424884619436276788641038266427293 : Int) * 1099511627776 ≤ (-678400564348 : Int) * 688627934709520461346698690560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 630600957540179511561478228410368 rfl
  have hBridge85 : (rup ((q11EdgeS001G019082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082E2AtanValue.hi))) = N3.frac (-678400564348) 1099511627776 := root129_rup_cert (-678400564348 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G019082E2.g.lo = N3.frac (-84800070579) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-678400564632 : Int) * 137438953472 = (-84800070579 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G019082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082E2AtanValue.lo))) = q11EdgeS001G019082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G019082E2.g.hi = N3.frac (-169600141087) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-678400564348 : Int) * 274877906944 = (-169600141087 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G019082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082E2AtanValue.hi))) = q11EdgeS001G019082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G019082E2.l.lo = N3.frac (-484247327413) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-484247327413 : Int) * 549755813888 = (-484247327413 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082E2LogValue.lo) = q11EdgeS001G019082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G019082E2.l.hi = N3.frac (-1936989308245) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-1936989308245 : Int) * 2199023255552 = (-1936989308245 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082E2LogValue.hi) = q11EdgeS001G019082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G019082E2.a.lo = N3.frac (1447221131769) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1447221131769 : Int) * 1099511627776 = (1447221131769 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G019082E2AtanValue.lo = q11EdgeS001G019082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G019082E2.a.hi = N3.frac (1447221131771) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1447221131771 : Int) * 1099511627776 = (1447221131771 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G019082E2AtanValue.hi = q11EdgeS001G019082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G019082E2_exact : edge (q11EdgeS001G019082X - 2) q11EdgeS001G019082Y = q11EdgeS001G019082E2 := by
  rw [q11EdgeS001G019082E2U_exact]
  exact q11EdgeS001G019082E2AtU_exact

end Li2Lean.P0.Q11Data
end
