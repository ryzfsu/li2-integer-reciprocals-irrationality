/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G006.Coordinates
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
def q11EdgeS001G006082F04U : Rat := ((34559688118155909472261 : Rat) / 5006365377294567445000)
def q11EdgeS001G006082F04LogArgument : Rat := ((1194538946199558953087611072353136703528452121 : Rat) / 25063694290973776644765473509653828025000000)
def q11EdgeS001G006082F04AtanArgument : Rat := ((34559688118155909472261 : Rat) / 408538095350000000000)
theorem q11EdgeS001G006082F04U_exact : q11EdgeS001G006082X + frequencyEdge 4 = q11EdgeS001G006082F04U := by
  have hBridge1 : q11EdgeS001G006082X = N3.frac (12031043920330355969761) (5006365377294567445000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031043920330355969761 : Int) * 2 + (9 : Int) * 5006365377294567445000) * (5006365377294567445000 : Int) = (34559688118155909472261 : Int) * 5006365377294567445000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G006082X + frequencyEdge 4) = N3.frac (34559688118155909472261) (5006365377294567445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G006082F04U = N3.frac (34559688118155909472261) (5006365377294567445000) := rfl
  have hInt9 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34559688118155909472261 : Int) * 5006365377294567445000 = (34559688118155909472261 : Int) * 5006365377294567445000 := rfl
  have hBridge12 : (q11EdgeS001G006082X + frequencyEdge 4) = q11EdgeS001G006082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G006082F04LogArgument_exact : q11EdgeS001G006082F04U ^ 2 + q11EdgeS001G006082Y ^ 2 = q11EdgeS001G006082F04LogArgument := by
  have hBridge1 : q11EdgeS001G006082F04U = N3.frac (34559688118155909472261) (5006365377294567445000) := rfl
  have hInt2 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34559688118155909472261 : Int) * (34559688118155909472261 : Int) * (25063694290973776644765473509653828025000000 : Int) = (1194372042824206747395988572353136703528452121 : Int) * 5006365377294567445000 * 5006365377294567445000 := rfl
  have hBridge6 : (q11EdgeS001G006082F04U * q11EdgeS001G006082F04U) = N3.frac (1194372042824206747395988572353136703528452121) (25063694290973776644765473509653828025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082F04U ^ 2) = (q11EdgeS001G006082F04U * q11EdgeS001G006082F04U) := pow_two q11EdgeS001G006082F04U
  have hBridge8 : (q11EdgeS001G006082F04U ^ 2) = N3.frac (1194372042824206747395988572353136703528452121) (25063694290973776644765473509653828025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082Y = N3.frac (81707619070000000) (1001273075458913489) := rfl
  have hInt10 : (1001273075458913489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1001273075458913489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1002547771638951065790618940386153121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (81707619070000000 : Int) * (81707619070000000 : Int) * (1002547771638951065790618940386153121 : Int) = (6676135014088227664900000000000000 : Int) * 1001273075458913489 * 1001273075458913489 := rfl
  have hBridge14 : (q11EdgeS001G006082Y * q11EdgeS001G006082Y) = N3.frac (6676135014088227664900000000000000) (1002547771638951065790618940386153121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G006082Y ^ 2) = (q11EdgeS001G006082Y * q11EdgeS001G006082Y) := pow_two q11EdgeS001G006082Y
  have hBridge16 : (q11EdgeS001G006082Y ^ 2) = N3.frac (6676135014088227664900000000000000) (1002547771638951065790618940386153121) := hBridge15.trans hBridge14
  have hInt17 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1002547771638951065790618940386153121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1194372042824206747395988572353136703528452121 : Int) * 1002547771638951065790618940386153121 + (6676135014088227664900000000000000 : Int) * 25063694290973776644765473509653828025000000) * (25063694290973776644765473509653828025000000 : Int) = (1194538946199558953087611072353136703528452121 : Int) * 25063694290973776644765473509653828025000000 * 1002547771638951065790618940386153121 := rfl
  have hBridge21 : ((q11EdgeS001G006082F04U ^ 2) + (q11EdgeS001G006082Y ^ 2)) = N3.frac (1194538946199558953087611072353136703528452121) (25063694290973776644765473509653828025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G006082F04LogArgument = N3.frac (1194538946199558953087611072353136703528452121) (25063694290973776644765473509653828025000000) := rfl
  have hInt23 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1194538946199558953087611072353136703528452121 : Int) * 25063694290973776644765473509653828025000000 = (1194538946199558953087611072353136703528452121 : Int) * 25063694290973776644765473509653828025000000 := rfl
  have hBridge26 : ((q11EdgeS001G006082F04U ^ 2) + (q11EdgeS001G006082Y ^ 2)) = q11EdgeS001G006082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G006082F04AtanArgument_exact : q11EdgeS001G006082F04U / q11EdgeS001G006082Y = q11EdgeS001G006082F04AtanArgument := by
  have hBridge1 : q11EdgeS001G006082F04U = N3.frac (34559688118155909472261) (5006365377294567445000) := rfl
  have hBridge2 : q11EdgeS001G006082Y = N3.frac (81707619070000000) (1001273075458913489) := rfl
  have hInt3 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001273075458913489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (408538095350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (81707619070000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34559688118155909472261 : Int) * 1001273075458913489 * (408538095350000000000 : Int) = (34559688118155909472261 : Int) * 5006365377294567445000 * (81707619070000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G006082F04U / q11EdgeS001G006082Y) = N3.frac (34559688118155909472261) (408538095350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G006082F04AtanArgument = N3.frac (34559688118155909472261) (408538095350000000000) := rfl
  have hInt10 : (408538095350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (408538095350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (34559688118155909472261 : Int) * 408538095350000000000 = (34559688118155909472261 : Int) * 408538095350000000000 := rfl
  have hBridge13 : (q11EdgeS001G006082F04U / q11EdgeS001G006082Y) = q11EdgeS001G006082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G006082F04LogK : Int := 6
def q11EdgeS001G006082F04LogDown : Rat := ((409397405519 : Rat) / 549755813888)
def q11EdgeS001G006082F04LogUp : Rat := ((818794811039 : Rat) / 1099511627776)
def q11EdgeS001G006082F04LogY : Rat := ((-140358408369 : Rat) / 959153219407)
theorem q11EdgeS001G006082F04LogK_exact : logRed q11EdgeS001G006082F04LogArgument = q11EdgeS001G006082F04LogK := by
  have hBridge1 : q11EdgeS001G006082F04LogArgument = N3.frac (1194538946199558953087611072353136703528452121) (25063694290973776644765473509653828025000000) := rfl
  have hInt2 : (25063694290973776644765473509653828025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (163333413214036882440748021302899613074281 : Int) * 1194538946199558953087611072353136703528452121 + (-7784491824500799820881065389108895277106645 : Int) * 25063694290973776644765473509653828025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G006082F04LogArgument.num = (1194538946199558953087611072353136703528452121 : Int) ∧ q11EdgeS001G006082F04LogArgument.den = (25063694290973776644765473509653828025000000 : Nat) := N3.canonical hInt2 (163333413214036882440748021302899613074281) (-7784491824500799820881065389108895277106645) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1194538946199558953087611072353136703528452121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1194538946199558953087611072353136703528452121 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1194538946199558953087611072353136703528452121 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25063694290973776644765473509653828025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25063694290973776644765473509653828025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25063694290973776644765473509653828025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (802038217311160852632495152308922496800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1194538946199558953087611072353136703528452121 : Int) * 1 * (802038217311160852632495152308922496800000000 : Int) = (1194538946199558953087611072353136703528452121 : Int) * 25063694290973776644765473509653828025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS001G006082F04LogArgument / pow2z (5 : Int)) = N3.frac (1194538946199558953087611072353136703528452121) (802038217311160852632495152308922496800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (802038217311160852632495152308922496800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 802038217311160852632495152308922496799999999 rfl
  have hInt41 : (4 : Int) * 802038217311160852632495152308922496800000000 < (1194538946199558953087611072353136703528452121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 375463969354033448732852607823720123385356362 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G006082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS001G006082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G006082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1194538946199558953087611072353136703528452121 : Int) - (Nat.log2 25063694290973776644765473509653828025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G006082F04LogArgument (5) he hBridge42
theorem q11EdgeS001G006082F04LogDown_exact : rdn (q11EdgeS001G006082F04LogArgument / pow2z q11EdgeS001G006082F04LogK) = q11EdgeS001G006082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G006082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS001G006082F04LogK]
  have hBridge8 : pow2z q11EdgeS001G006082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082F04LogArgument = N3.frac (1194538946199558953087611072353136703528452121) (25063694290973776644765473509653828025000000) := rfl
  have hInt10 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1604076434622321705264990304617844993600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1194538946199558953087611072353136703528452121 : Int) * 1 * (1604076434622321705264990304617844993600000000 : Int) = (1194538946199558953087611072353136703528452121 : Int) * 25063694290973776644765473509653828025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082F04LogArgument / pow2z q11EdgeS001G006082F04LogK) = N3.frac (1194538946199558953087611072353136703528452121) (1604076434622321705264990304617844993600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1604076434622321705264990304617844993600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (818794811038 : Int) * 1604076434622321705264990304617844993600000000 ≤ (1194538946199558953087611072353136703528452121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 612091883340005115727797258532794933589712896 rfl
  have hInt18 : (1194538946199558953087611072353136703528452121 : Int) * 1099511627776 < ((818794811038 : Int)+1) * 1604076434622321705264990304617844993600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 991984551282316589537193046085050060010287103 rfl
  have hBridge19 : (rdn (q11EdgeS001G006082F04LogArgument / pow2z q11EdgeS001G006082F04LogK)) = N3.frac (818794811038) 1099511627776 := root129_rdn_cert (818794811038 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G006082F04LogDown = N3.frac (409397405519) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (818794811038 : Int) * 549755813888 = (409397405519 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G006082F04LogArgument / pow2z q11EdgeS001G006082F04LogK)) = q11EdgeS001G006082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G006082F04LogUp_exact : rup (q11EdgeS001G006082F04LogArgument / pow2z q11EdgeS001G006082F04LogK) = q11EdgeS001G006082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G006082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS001G006082F04LogK]
  have hBridge8 : pow2z q11EdgeS001G006082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082F04LogArgument = N3.frac (1194538946199558953087611072353136703528452121) (25063694290973776644765473509653828025000000) := rfl
  have hInt10 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1604076434622321705264990304617844993600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1194538946199558953087611072353136703528452121 : Int) * 1 * (1604076434622321705264990304617844993600000000 : Int) = (1194538946199558953087611072353136703528452121 : Int) * 25063694290973776644765473509653828025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082F04LogArgument / pow2z q11EdgeS001G006082F04LogK) = N3.frac (1194538946199558953087611072353136703528452121) (1604076434622321705264990304617844993600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1604076434622321705264990304617844993600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((818794811039 : Int)-1) * 1604076434622321705264990304617844993600000000 < (1194538946199558953087611072353136703528452121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 612091883340005115727797258532794933589712895 rfl
  have hInt18 : (1194538946199558953087611072353136703528452121 : Int) * 1099511627776 ≤ (818794811039 : Int) * 1604076434622321705264990304617844993600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 991984551282316589537193046085050060010287104 rfl
  have hBridge19 : (rup (q11EdgeS001G006082F04LogArgument / pow2z q11EdgeS001G006082F04LogK)) = N3.frac (818794811039) 1099511627776 := root129_rup_cert (818794811039 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G006082F04LogUp = N3.frac (818794811039) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (818794811039 : Int) * 1099511627776 = (818794811039 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G006082F04LogArgument / pow2z q11EdgeS001G006082F04LogK)) = q11EdgeS001G006082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G006082F04LogY_exact : logCoordinate q11EdgeS001G006082F04LogDown = q11EdgeS001G006082F04LogY := by
  have hBridge1 : q11EdgeS001G006082F04LogDown = N3.frac (409397405519) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((409397405519 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-140358408369 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G006082F04LogDown - (1 : Rat)) = N3.frac (-140358408369) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((409397405519 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (959153219407 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G006082F04LogDown + (1 : Rat)) = N3.frac (959153219407) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (959153219407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (959153219407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-140358408369 : Int) * 549755813888 * (959153219407 : Int) = (-140358408369 : Int) * 549755813888 * (959153219407 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G006082F04LogDown - (1 : Rat)) / (q11EdgeS001G006082F04LogDown + (1 : Rat))) = N3.frac (-140358408369) (959153219407) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G006082F04LogDown = ((q11EdgeS001G006082F04LogDown - (1 : Rat)) / (q11EdgeS001G006082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G006082F04LogDown = N3.frac (-140358408369) (959153219407) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G006082F04LogY = N3.frac (-140358408369) (959153219407) := rfl
  have hInt23 : (959153219407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (959153219407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-140358408369 : Int) * 959153219407 = (-140358408369 : Int) * 959153219407 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G006082F04LogDown = q11EdgeS001G006082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G006082F04LogH0 : Rat := ((255546409844836245001379047096337866059787777718260435736973181640899633774618816165276749431442946642347497773694399299468 : Rat) / 253711771658064075407855031924484980857844651488110823738721692521324998542691723016740152601854621437820176986854836800865)
def q11EdgeS001G006082F04LogH1 : Rat := ((279379678976716363286394858860839326169625103606924723613666085259846665685000534368339272927092769 : Rat) / 827343568157847146126252821954174677474015661242872300943164676454774904306476213458442343423953155)
def q11EdgeS001G006082F04LogH2 : Rat := ((60886656557632216210890655382244335996399309455135981327073925365224804448 : Rat) / 299770341447266172220290675250867316506147714817814071522371350535557192865)
def q11EdgeS001G006082F04LogH3 : Rat := ((9467669169861270230394386593833978639145094445175 : Rat) / 65169243639493126697538172974004163632255932158477)
def q11EdgeS001G006082F04LogH4 : Rat := ((10297028226485850218909588 : Rat) / 91077514931582455461733251)
def q11EdgeS001G006082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G006082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G006082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G006082F04LogP1 : Rat := ((19700482799878969240161 : Rat) / 919974898298812681431649)
def q11EdgeS001G006082F04LogP2 : Rat := ((388109022548327111195056347906427205695305921 : Rat) / 846353813499910736331664584077976151068258859201)
def q11EdgeS001G006082F04LogP3 : Rat := ((7645935123191157292972499412595123662124901115821614376065814293281 : Rat) / 778624263499392655117638117534720302613370687838478107850315196196252449)
def q11EdgeS001G006082F04LogP4 : Rat := ((150628613383417882024659761713226109130727256900251376796546677220061604667411933777658241 : Rat) / 716314777625841684957794651042575478332481091985170823327415304289848401996949102561421942358401)
def q11EdgeS001G006082F04LogP5 : Rat := ((2967456407129643094507948780579204864745214839650478108571381334007183519635573793674208705872028473409709816801 : Rat) / 658991614696270325734688394609051898332064029839248892827848552003441554656342137705818578186635380357974485680142433249)
def q11EdgeS001G006082F04LogP6 : Rat := ((58460323908048177649748609774372423146850636679536443414504834632189544183399372918343685541019010650229485131646231136512077481744961 : Rat) / 606255743709971645326561339117802193770516231434178080458979970297066882520294074986415571920757175054154300780095566745539381312345031738497601)
theorem q11EdgeS001G006082F04LogH6_exact : hsum (q11EdgeS001G006082F04LogY ^ 2) 6 0 = q11EdgeS001G006082F04LogH6 := by
  have hBridge1 : q11EdgeS001G006082F04LogY = N3.frac (-140358408369) (959153219407) := rfl
  have hInt2 : (959153219407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959153219407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (919974898298812681431649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140358408369 : Int) * (-140358408369 : Int) * (919974898298812681431649 : Int) = (19700482799878969240161 : Int) * 959153219407 * 959153219407 := rfl
  have hBridge6 : (q11EdgeS001G006082F04LogY * q11EdgeS001G006082F04LogY) = N3.frac (19700482799878969240161) (919974898298812681431649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082F04LogY ^ 2) = (q11EdgeS001G006082F04LogY * q11EdgeS001G006082F04LogY) := pow_two q11EdgeS001G006082F04LogY
  have hBridge8 : (q11EdgeS001G006082F04LogY ^ 2) = N3.frac (19700482799878969240161) (919974898298812681431649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G006082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G006082F04LogH5_exact : hsum (q11EdgeS001G006082F04LogY ^ 2) 5 1 = q11EdgeS001G006082F04LogH5 := by
  have hBridge1 : q11EdgeS001G006082F04LogY = N3.frac (-140358408369) (959153219407) := rfl
  have hInt2 : (959153219407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959153219407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (919974898298812681431649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140358408369 : Int) * (-140358408369 : Int) * (919974898298812681431649 : Int) = (19700482799878969240161 : Int) * 959153219407 * 959153219407 := rfl
  have hBridge6 : (q11EdgeS001G006082F04LogY * q11EdgeS001G006082F04LogY) = N3.frac (19700482799878969240161) (919974898298812681431649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082F04LogY ^ 2) = (q11EdgeS001G006082F04LogY * q11EdgeS001G006082F04LogY) := pow_two q11EdgeS001G006082F04LogY
  have hBridge8 : (q11EdgeS001G006082F04LogY ^ 2) = N3.frac (19700482799878969240161) (919974898298812681431649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (919974898298812681431649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19700482799878969240161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 919974898298812681431649 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G006082F04LogY ^ 2) * q11EdgeS001G006082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G006082F04LogY ^ 2) * q11EdgeS001G006082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G006082F04LogY ^ 2) * q11EdgeS001G006082F04LogH6)) = q11EdgeS001G006082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082F04LogY ^ 2) 5 0 q11EdgeS001G006082F04LogH6 q11EdgeS001G006082F04LogH5 q11EdgeS001G006082F04LogH6_exact hBridge32
theorem q11EdgeS001G006082F04LogH4_exact : hsum (q11EdgeS001G006082F04LogY ^ 2) 4 2 = q11EdgeS001G006082F04LogH4 := by
  have hBridge1 : q11EdgeS001G006082F04LogY = N3.frac (-140358408369) (959153219407) := rfl
  have hInt2 : (959153219407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959153219407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (919974898298812681431649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140358408369 : Int) * (-140358408369 : Int) * (919974898298812681431649 : Int) = (19700482799878969240161 : Int) * 959153219407 * 959153219407 := rfl
  have hBridge6 : (q11EdgeS001G006082F04LogY * q11EdgeS001G006082F04LogY) = N3.frac (19700482799878969240161) (919974898298812681431649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082F04LogY ^ 2) = (q11EdgeS001G006082F04LogY * q11EdgeS001G006082F04LogY) := pow_two q11EdgeS001G006082F04LogY
  have hBridge8 : (q11EdgeS001G006082F04LogY ^ 2) = N3.frac (19700482799878969240161) (919974898298812681431649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082F04LogH4 = N3.frac (10297028226485850218909588) (91077514931582455461733251) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (919974898298812681431649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10119723881286939495748139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19700482799878969240161 : Int) * (1 : Int) * (10119723881286939495748139 : Int) = (19700482799878969240161 : Int) * 919974898298812681431649 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G006082F04LogY ^ 2) * q11EdgeS001G006082F04LogH5) = N3.frac (19700482799878969240161) (10119723881286939495748139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10119723881286939495748139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (91077514931582455461733251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10119723881286939495748139 + (19700482799878969240161 : Int) * 9) * (91077514931582455461733251 : Int) = (10297028226485850218909588 : Int) * 9 * 10119723881286939495748139 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G006082F04LogY ^ 2) * q11EdgeS001G006082F04LogH5)) = N3.frac (10297028226485850218909588) (91077514931582455461733251) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (91077514931582455461733251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (91077514931582455461733251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10297028226485850218909588 : Int) * 91077514931582455461733251 = (10297028226485850218909588 : Int) * 91077514931582455461733251 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G006082F04LogY ^ 2) * q11EdgeS001G006082F04LogH5)) = q11EdgeS001G006082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082F04LogY ^ 2) 4 1 q11EdgeS001G006082F04LogH5 q11EdgeS001G006082F04LogH4 q11EdgeS001G006082F04LogH5_exact hBridge32
theorem q11EdgeS001G006082F04LogH3_exact : hsum (q11EdgeS001G006082F04LogY ^ 2) 3 3 = q11EdgeS001G006082F04LogH3 := by
  have hBridge1 : q11EdgeS001G006082F04LogY = N3.frac (-140358408369) (959153219407) := rfl
  have hInt2 : (959153219407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959153219407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (919974898298812681431649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140358408369 : Int) * (-140358408369 : Int) * (919974898298812681431649 : Int) = (19700482799878969240161 : Int) * 959153219407 * 959153219407 := rfl
  have hBridge6 : (q11EdgeS001G006082F04LogY * q11EdgeS001G006082F04LogY) = N3.frac (19700482799878969240161) (919974898298812681431649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082F04LogY ^ 2) = (q11EdgeS001G006082F04LogY * q11EdgeS001G006082F04LogY) := pow_two q11EdgeS001G006082F04LogY
  have hBridge8 : (q11EdgeS001G006082F04LogY ^ 2) = N3.frac (19700482799878969240161) (919974898298812681431649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082F04LogH3 = N3.frac (9467669169861270230394386593833978639145094445175) (65169243639493126697538172974004163632255932158477) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082F04LogH4 = N3.frac (10297028226485850218909588) (91077514931582455461733251) := rfl
  have hInt19 : (919974898298812681431649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (91077514931582455461733251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9309891948499018099648310424857737661750847451211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19700482799878969240161 : Int) * (10297028226485850218909588 : Int) * (9309891948499018099648310424857737661750847451211 : Int) = (22539603051750304392296595568034425342035284852 : Int) * 919974898298812681431649 * 91077514931582455461733251 := rfl
  have hBridge23 : ((q11EdgeS001G006082F04LogY ^ 2) * q11EdgeS001G006082F04LogH4) = N3.frac (22539603051750304392296595568034425342035284852) (9309891948499018099648310424857737661750847451211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9309891948499018099648310424857737661750847451211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (65169243639493126697538172974004163632255932158477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9309891948499018099648310424857737661750847451211 + (22539603051750304392296595568034425342035284852 : Int) * 7) * (65169243639493126697538172974004163632255932158477 : Int) = (9467669169861270230394386593833978639145094445175 : Int) * 7 * 9309891948499018099648310424857737661750847451211 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G006082F04LogY ^ 2) * q11EdgeS001G006082F04LogH4)) = N3.frac (9467669169861270230394386593833978639145094445175) (65169243639493126697538172974004163632255932158477) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (65169243639493126697538172974004163632255932158477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (65169243639493126697538172974004163632255932158477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9467669169861270230394386593833978639145094445175 : Int) * 65169243639493126697538172974004163632255932158477 = (9467669169861270230394386593833978639145094445175 : Int) * 65169243639493126697538172974004163632255932158477 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G006082F04LogY ^ 2) * q11EdgeS001G006082F04LogH4)) = q11EdgeS001G006082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082F04LogY ^ 2) 3 2 q11EdgeS001G006082F04LogH4 q11EdgeS001G006082F04LogH3 q11EdgeS001G006082F04LogH4_exact hBridge32
theorem q11EdgeS001G006082F04LogH2_exact : hsum (q11EdgeS001G006082F04LogY ^ 2) 2 4 = q11EdgeS001G006082F04LogH2 := by
  have hBridge1 : q11EdgeS001G006082F04LogY = N3.frac (-140358408369) (959153219407) := rfl
  have hInt2 : (959153219407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959153219407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (919974898298812681431649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140358408369 : Int) * (-140358408369 : Int) * (919974898298812681431649 : Int) = (19700482799878969240161 : Int) * 959153219407 * 959153219407 := rfl
  have hBridge6 : (q11EdgeS001G006082F04LogY * q11EdgeS001G006082F04LogY) = N3.frac (19700482799878969240161) (919974898298812681431649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082F04LogY ^ 2) = (q11EdgeS001G006082F04LogY * q11EdgeS001G006082F04LogY) := pow_two q11EdgeS001G006082F04LogY
  have hBridge8 : (q11EdgeS001G006082F04LogY ^ 2) = N3.frac (19700482799878969240161) (919974898298812681431649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082F04LogH2 = N3.frac (60886656557632216210890655382244335996399309455135981327073925365224804448) (299770341447266172220290675250867316506147714817814071522371350535557192865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082F04LogH3 = N3.frac (9467669169861270230394386593833978639145094445175) (65169243639493126697538172974004163632255932158477) := rfl
  have hInt19 : (919974898298812681431649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (65169243639493126697538172974004163632255932158477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (59954068289453234444058135050173463301229542963562814304474270107111438573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19700482799878969240161 : Int) * (9467669169861270230394386593833978639145094445175 : Int) * (59954068289453234444058135050173463301229542963562814304474270107111438573 : Int) = (186517653635796353366504066414174539033953298314633404519931051622673175 : Int) * 919974898298812681431649 * 65169243639493126697538172974004163632255932158477 := rfl
  have hBridge23 : ((q11EdgeS001G006082F04LogY ^ 2) * q11EdgeS001G006082F04LogH3) = N3.frac (186517653635796353366504066414174539033953298314633404519931051622673175) (59954068289453234444058135050173463301229542963562814304474270107111438573) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (59954068289453234444058135050173463301229542963562814304474270107111438573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (299770341447266172220290675250867316506147714817814071522371350535557192865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 59954068289453234444058135050173463301229542963562814304474270107111438573 + (186517653635796353366504066414174539033953298314633404519931051622673175 : Int) * 5) * (299770341447266172220290675250867316506147714817814071522371350535557192865 : Int) = (60886656557632216210890655382244335996399309455135981327073925365224804448 : Int) * 5 * 59954068289453234444058135050173463301229542963562814304474270107111438573 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G006082F04LogY ^ 2) * q11EdgeS001G006082F04LogH3)) = N3.frac (60886656557632216210890655382244335996399309455135981327073925365224804448) (299770341447266172220290675250867316506147714817814071522371350535557192865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (299770341447266172220290675250867316506147714817814071522371350535557192865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (299770341447266172220290675250867316506147714817814071522371350535557192865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (60886656557632216210890655382244335996399309455135981327073925365224804448 : Int) * 299770341447266172220290675250867316506147714817814071522371350535557192865 = (60886656557632216210890655382244335996399309455135981327073925365224804448 : Int) * 299770341447266172220290675250867316506147714817814071522371350535557192865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G006082F04LogY ^ 2) * q11EdgeS001G006082F04LogH3)) = q11EdgeS001G006082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082F04LogY ^ 2) 2 3 q11EdgeS001G006082F04LogH3 q11EdgeS001G006082F04LogH2 q11EdgeS001G006082F04LogH3_exact hBridge32
theorem q11EdgeS001G006082F04LogH1_exact : hsum (q11EdgeS001G006082F04LogY ^ 2) 1 5 = q11EdgeS001G006082F04LogH1 := by
  have hBridge1 : q11EdgeS001G006082F04LogY = N3.frac (-140358408369) (959153219407) := rfl
  have hInt2 : (959153219407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959153219407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (919974898298812681431649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140358408369 : Int) * (-140358408369 : Int) * (919974898298812681431649 : Int) = (19700482799878969240161 : Int) * 959153219407 * 959153219407 := rfl
  have hBridge6 : (q11EdgeS001G006082F04LogY * q11EdgeS001G006082F04LogY) = N3.frac (19700482799878969240161) (919974898298812681431649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082F04LogY ^ 2) = (q11EdgeS001G006082F04LogY * q11EdgeS001G006082F04LogY) := pow_two q11EdgeS001G006082F04LogY
  have hBridge8 : (q11EdgeS001G006082F04LogY ^ 2) = N3.frac (19700482799878969240161) (919974898298812681431649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082F04LogH1 = N3.frac (279379678976716363286394858860839326169625103606924723613666085259846665685000534368339272927092769) (827343568157847146126252821954174677474015661242872300943164676454774904306476213458442343423953155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082F04LogH2 = N3.frac (60886656557632216210890655382244335996399309455135981327073925365224804448) (299770341447266172220290675250867316506147714817814071522371350535557192865) := rfl
  have hInt19 : (919974898298812681431649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (299770341447266172220290675250867316506147714817814071522371350535557192865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (275781189385949048708750940651391559158005220414290766981054892151591634768825404486147447807984385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19700482799878969240161 : Int) * (60886656557632216210890655382244335996399309455135981327073925365224804448 : Int) * (275781189385949048708750940651391559158005220414290766981054892151591634768825404486147447807984385 : Int) = (1199496530255771525881306069815922337206627730877985544203731036085010305391709960730608373036128 : Int) * 919974898298812681431649 * 299770341447266172220290675250867316506147714817814071522371350535557192865 := rfl
  have hBridge23 : ((q11EdgeS001G006082F04LogY ^ 2) * q11EdgeS001G006082F04LogH2) = N3.frac (1199496530255771525881306069815922337206627730877985544203731036085010305391709960730608373036128) (275781189385949048708750940651391559158005220414290766981054892151591634768825404486147447807984385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (275781189385949048708750940651391559158005220414290766981054892151591634768825404486147447807984385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (827343568157847146126252821954174677474015661242872300943164676454774904306476213458442343423953155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 275781189385949048708750940651391559158005220414290766981054892151591634768825404486147447807984385 + (1199496530255771525881306069815922337206627730877985544203731036085010305391709960730608373036128 : Int) * 3) * (827343568157847146126252821954174677474015661242872300943164676454774904306476213458442343423953155 : Int) = (279379678976716363286394858860839326169625103606924723613666085259846665685000534368339272927092769 : Int) * 3 * 275781189385949048708750940651391559158005220414290766981054892151591634768825404486147447807984385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G006082F04LogY ^ 2) * q11EdgeS001G006082F04LogH2)) = N3.frac (279379678976716363286394858860839326169625103606924723613666085259846665685000534368339272927092769) (827343568157847146126252821954174677474015661242872300943164676454774904306476213458442343423953155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (827343568157847146126252821954174677474015661242872300943164676454774904306476213458442343423953155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (827343568157847146126252821954174677474015661242872300943164676454774904306476213458442343423953155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (279379678976716363286394858860839326169625103606924723613666085259846665685000534368339272927092769 : Int) * 827343568157847146126252821954174677474015661242872300943164676454774904306476213458442343423953155 = (279379678976716363286394858860839326169625103606924723613666085259846665685000534368339272927092769 : Int) * 827343568157847146126252821954174677474015661242872300943164676454774904306476213458442343423953155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G006082F04LogY ^ 2) * q11EdgeS001G006082F04LogH2)) = q11EdgeS001G006082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082F04LogY ^ 2) 1 4 q11EdgeS001G006082F04LogH2 q11EdgeS001G006082F04LogH1 q11EdgeS001G006082F04LogH2_exact hBridge32
theorem q11EdgeS001G006082F04LogH0_exact : hsum (q11EdgeS001G006082F04LogY ^ 2) 0 6 = q11EdgeS001G006082F04LogH0 := by
  have hBridge1 : q11EdgeS001G006082F04LogY = N3.frac (-140358408369) (959153219407) := rfl
  have hInt2 : (959153219407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959153219407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (919974898298812681431649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140358408369 : Int) * (-140358408369 : Int) * (919974898298812681431649 : Int) = (19700482799878969240161 : Int) * 959153219407 * 959153219407 := rfl
  have hBridge6 : (q11EdgeS001G006082F04LogY * q11EdgeS001G006082F04LogY) = N3.frac (19700482799878969240161) (919974898298812681431649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082F04LogY ^ 2) = (q11EdgeS001G006082F04LogY * q11EdgeS001G006082F04LogY) := pow_two q11EdgeS001G006082F04LogY
  have hBridge8 : (q11EdgeS001G006082F04LogY ^ 2) = N3.frac (19700482799878969240161) (919974898298812681431649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082F04LogH0 = N3.frac (255546409844836245001379047096337866059787777718260435736973181640899633774618816165276749431442946642347497773694399299468) (253711771658064075407855031924484980857844651488110823738721692521324998542691723016740152601854621437820176986854836800865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082F04LogH1 = N3.frac (279379678976716363286394858860839326169625103606924723613666085259846665685000534368339272927092769) (827343568157847146126252821954174677474015661242872300943164676454774904306476213458442343423953155) := rfl
  have hInt19 : (919974898298812681431649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (827343568157847146126252821954174677474015661242872300943164676454774904306476213458442343423953155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (253711771658064075407855031924484980857844651488110823738721692521324998542691723016740152601854621437820176986854836800865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19700482799878969240161 : Int) * (279379678976716363286394858860839326169625103606924723613666085259846665685000534368339272927092769 : Int) * (253711771658064075407855031924484980857844651488110823738721692521324998542691723016740152601854621437820176986854836800865 : Int) = (1834638186772169593524015171852885201943126230149611998251489119574635231927093148536596829588325204527320786839562498603 : Int) * 919974898298812681431649 * 827343568157847146126252821954174677474015661242872300943164676454774904306476213458442343423953155 := rfl
  have hBridge23 : ((q11EdgeS001G006082F04LogY ^ 2) * q11EdgeS001G006082F04LogH1) = N3.frac (1834638186772169593524015171852885201943126230149611998251489119574635231927093148536596829588325204527320786839562498603) (253711771658064075407855031924484980857844651488110823738721692521324998542691723016740152601854621437820176986854836800865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (253711771658064075407855031924484980857844651488110823738721692521324998542691723016740152601854621437820176986854836800865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (253711771658064075407855031924484980857844651488110823738721692521324998542691723016740152601854621437820176986854836800865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 253711771658064075407855031924484980857844651488110823738721692521324998542691723016740152601854621437820176986854836800865 + (1834638186772169593524015171852885201943126230149611998251489119574635231927093148536596829588325204527320786839562498603 : Int) * 1) * (253711771658064075407855031924484980857844651488110823738721692521324998542691723016740152601854621437820176986854836800865 : Int) = (255546409844836245001379047096337866059787777718260435736973181640899633774618816165276749431442946642347497773694399299468 : Int) * 1 * 253711771658064075407855031924484980857844651488110823738721692521324998542691723016740152601854621437820176986854836800865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G006082F04LogY ^ 2) * q11EdgeS001G006082F04LogH1)) = N3.frac (255546409844836245001379047096337866059787777718260435736973181640899633774618816165276749431442946642347497773694399299468) (253711771658064075407855031924484980857844651488110823738721692521324998542691723016740152601854621437820176986854836800865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (253711771658064075407855031924484980857844651488110823738721692521324998542691723016740152601854621437820176986854836800865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (253711771658064075407855031924484980857844651488110823738721692521324998542691723016740152601854621437820176986854836800865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (255546409844836245001379047096337866059787777718260435736973181640899633774618816165276749431442946642347497773694399299468 : Int) * 253711771658064075407855031924484980857844651488110823738721692521324998542691723016740152601854621437820176986854836800865 = (255546409844836245001379047096337866059787777718260435736973181640899633774618816165276749431442946642347497773694399299468 : Int) * 253711771658064075407855031924484980857844651488110823738721692521324998542691723016740152601854621437820176986854836800865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G006082F04LogY ^ 2) * q11EdgeS001G006082F04LogH1)) = q11EdgeS001G006082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082F04LogY ^ 2) 0 5 q11EdgeS001G006082F04LogH1 q11EdgeS001G006082F04LogH0 q11EdgeS001G006082F04LogH1_exact hBridge32
theorem q11EdgeS001G006082F04LogP0_exact : (q11EdgeS001G006082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G006082F04LogP0 := by
  have hBridge1 : q11EdgeS001G006082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G006082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G006082F04LogP1_exact : (q11EdgeS001G006082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G006082F04LogP1 := by
  have hBridge1 : q11EdgeS001G006082F04LogP1 = N3.frac (19700482799878969240161) (919974898298812681431649) := rfl
  have hBridge2 : q11EdgeS001G006082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G006082F04LogY = N3.frac (-140358408369) (959153219407) := rfl
  have hInt4 : (959153219407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959153219407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (919974898298812681431649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140358408369 : Int) * (-140358408369 : Int) * (919974898298812681431649 : Int) = (19700482799878969240161 : Int) * 959153219407 * 959153219407 := rfl
  have hBridge8 : (q11EdgeS001G006082F04LogY * q11EdgeS001G006082F04LogY) = N3.frac (19700482799878969240161) (919974898298812681431649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082F04LogY ^ 2) = (q11EdgeS001G006082F04LogY * q11EdgeS001G006082F04LogY) := pow_two q11EdgeS001G006082F04LogY
  have hBridge10 : (q11EdgeS001G006082F04LogY ^ 2) = N3.frac (19700482799878969240161) (919974898298812681431649) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (919974898298812681431649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (919974898298812681431649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (19700482799878969240161 : Int) * (919974898298812681431649 : Int) = (19700482799878969240161 : Int) * 1 * 919974898298812681431649 := rfl
  have hBridge15 : (q11EdgeS001G006082F04LogP0 * (q11EdgeS001G006082F04LogY ^ 2)) = N3.frac (19700482799878969240161) (919974898298812681431649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (919974898298812681431649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (919974898298812681431649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19700482799878969240161 : Int) * 919974898298812681431649 = (19700482799878969240161 : Int) * 919974898298812681431649 := rfl
  have hBridge19 : (q11EdgeS001G006082F04LogP0 * (q11EdgeS001G006082F04LogY ^ 2)) = q11EdgeS001G006082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082F04LogY ^ 2) 0 q11EdgeS001G006082F04LogP0 q11EdgeS001G006082F04LogP1 q11EdgeS001G006082F04LogP0_exact hBridge19
theorem q11EdgeS001G006082F04LogP2_exact : (q11EdgeS001G006082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G006082F04LogP2 := by
  have hBridge1 : q11EdgeS001G006082F04LogP2 = N3.frac (388109022548327111195056347906427205695305921) (846353813499910736331664584077976151068258859201) := rfl
  have hBridge2 : q11EdgeS001G006082F04LogP1 = N3.frac (19700482799878969240161) (919974898298812681431649) := rfl
  have hBridge3 : q11EdgeS001G006082F04LogY = N3.frac (-140358408369) (959153219407) := rfl
  have hInt4 : (959153219407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959153219407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (919974898298812681431649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140358408369 : Int) * (-140358408369 : Int) * (919974898298812681431649 : Int) = (19700482799878969240161 : Int) * 959153219407 * 959153219407 := rfl
  have hBridge8 : (q11EdgeS001G006082F04LogY * q11EdgeS001G006082F04LogY) = N3.frac (19700482799878969240161) (919974898298812681431649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082F04LogY ^ 2) = (q11EdgeS001G006082F04LogY * q11EdgeS001G006082F04LogY) := pow_two q11EdgeS001G006082F04LogY
  have hBridge10 : (q11EdgeS001G006082F04LogY ^ 2) = N3.frac (19700482799878969240161) (919974898298812681431649) := hBridge9.trans hBridge8
  have hInt11 : (919974898298812681431649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (919974898298812681431649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (846353813499910736331664584077976151068258859201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19700482799878969240161 : Int) * (19700482799878969240161 : Int) * (846353813499910736331664584077976151068258859201 : Int) = (388109022548327111195056347906427205695305921 : Int) * 919974898298812681431649 * 919974898298812681431649 := rfl
  have hBridge15 : (q11EdgeS001G006082F04LogP1 * (q11EdgeS001G006082F04LogY ^ 2)) = N3.frac (388109022548327111195056347906427205695305921) (846353813499910736331664584077976151068258859201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (846353813499910736331664584077976151068258859201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (846353813499910736331664584077976151068258859201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (388109022548327111195056347906427205695305921 : Int) * 846353813499910736331664584077976151068258859201 = (388109022548327111195056347906427205695305921 : Int) * 846353813499910736331664584077976151068258859201 := rfl
  have hBridge19 : (q11EdgeS001G006082F04LogP1 * (q11EdgeS001G006082F04LogY ^ 2)) = q11EdgeS001G006082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082F04LogY ^ 2) 1 q11EdgeS001G006082F04LogP1 q11EdgeS001G006082F04LogP2 q11EdgeS001G006082F04LogP1_exact hBridge19
theorem q11EdgeS001G006082F04LogP3_exact : (q11EdgeS001G006082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G006082F04LogP3 := by
  have hBridge1 : q11EdgeS001G006082F04LogP3 = N3.frac (7645935123191157292972499412595123662124901115821614376065814293281) (778624263499392655117638117534720302613370687838478107850315196196252449) := rfl
  have hBridge2 : q11EdgeS001G006082F04LogP2 = N3.frac (388109022548327111195056347906427205695305921) (846353813499910736331664584077976151068258859201) := rfl
  have hBridge3 : q11EdgeS001G006082F04LogY = N3.frac (-140358408369) (959153219407) := rfl
  have hInt4 : (959153219407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959153219407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (919974898298812681431649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140358408369 : Int) * (-140358408369 : Int) * (919974898298812681431649 : Int) = (19700482799878969240161 : Int) * 959153219407 * 959153219407 := rfl
  have hBridge8 : (q11EdgeS001G006082F04LogY * q11EdgeS001G006082F04LogY) = N3.frac (19700482799878969240161) (919974898298812681431649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082F04LogY ^ 2) = (q11EdgeS001G006082F04LogY * q11EdgeS001G006082F04LogY) := pow_two q11EdgeS001G006082F04LogY
  have hBridge10 : (q11EdgeS001G006082F04LogY ^ 2) = N3.frac (19700482799878969240161) (919974898298812681431649) := hBridge9.trans hBridge8
  have hInt11 : (846353813499910736331664584077976151068258859201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (919974898298812681431649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (778624263499392655117638117534720302613370687838478107850315196196252449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (388109022548327111195056347906427205695305921 : Int) * (19700482799878969240161 : Int) * (778624263499392655117638117534720302613370687838478107850315196196252449 : Int) = (7645935123191157292972499412595123662124901115821614376065814293281 : Int) * 846353813499910736331664584077976151068258859201 * 919974898298812681431649 := rfl
  have hBridge15 : (q11EdgeS001G006082F04LogP2 * (q11EdgeS001G006082F04LogY ^ 2)) = N3.frac (7645935123191157292972499412595123662124901115821614376065814293281) (778624263499392655117638117534720302613370687838478107850315196196252449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (778624263499392655117638117534720302613370687838478107850315196196252449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (778624263499392655117638117534720302613370687838478107850315196196252449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7645935123191157292972499412595123662124901115821614376065814293281 : Int) * 778624263499392655117638117534720302613370687838478107850315196196252449 = (7645935123191157292972499412595123662124901115821614376065814293281 : Int) * 778624263499392655117638117534720302613370687838478107850315196196252449 := rfl
  have hBridge19 : (q11EdgeS001G006082F04LogP2 * (q11EdgeS001G006082F04LogY ^ 2)) = q11EdgeS001G006082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082F04LogY ^ 2) 2 q11EdgeS001G006082F04LogP2 q11EdgeS001G006082F04LogP3 q11EdgeS001G006082F04LogP2_exact hBridge19
theorem q11EdgeS001G006082F04LogP4_exact : (q11EdgeS001G006082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G006082F04LogP4 := by
  have hBridge1 : q11EdgeS001G006082F04LogP4 = N3.frac (150628613383417882024659761713226109130727256900251376796546677220061604667411933777658241) (716314777625841684957794651042575478332481091985170823327415304289848401996949102561421942358401) := rfl
  have hBridge2 : q11EdgeS001G006082F04LogP3 = N3.frac (7645935123191157292972499412595123662124901115821614376065814293281) (778624263499392655117638117534720302613370687838478107850315196196252449) := rfl
  have hBridge3 : q11EdgeS001G006082F04LogY = N3.frac (-140358408369) (959153219407) := rfl
  have hInt4 : (959153219407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959153219407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (919974898298812681431649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140358408369 : Int) * (-140358408369 : Int) * (919974898298812681431649 : Int) = (19700482799878969240161 : Int) * 959153219407 * 959153219407 := rfl
  have hBridge8 : (q11EdgeS001G006082F04LogY * q11EdgeS001G006082F04LogY) = N3.frac (19700482799878969240161) (919974898298812681431649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082F04LogY ^ 2) = (q11EdgeS001G006082F04LogY * q11EdgeS001G006082F04LogY) := pow_two q11EdgeS001G006082F04LogY
  have hBridge10 : (q11EdgeS001G006082F04LogY ^ 2) = N3.frac (19700482799878969240161) (919974898298812681431649) := hBridge9.trans hBridge8
  have hInt11 : (778624263499392655117638117534720302613370687838478107850315196196252449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (919974898298812681431649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (716314777625841684957794651042575478332481091985170823327415304289848401996949102561421942358401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7645935123191157292972499412595123662124901115821614376065814293281 : Int) * (19700482799878969240161 : Int) * (716314777625841684957794651042575478332481091985170823327415304289848401996949102561421942358401 : Int) = (150628613383417882024659761713226109130727256900251376796546677220061604667411933777658241 : Int) * 778624263499392655117638117534720302613370687838478107850315196196252449 * 919974898298812681431649 := rfl
  have hBridge15 : (q11EdgeS001G006082F04LogP3 * (q11EdgeS001G006082F04LogY ^ 2)) = N3.frac (150628613383417882024659761713226109130727256900251376796546677220061604667411933777658241) (716314777625841684957794651042575478332481091985170823327415304289848401996949102561421942358401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (716314777625841684957794651042575478332481091985170823327415304289848401996949102561421942358401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (716314777625841684957794651042575478332481091985170823327415304289848401996949102561421942358401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (150628613383417882024659761713226109130727256900251376796546677220061604667411933777658241 : Int) * 716314777625841684957794651042575478332481091985170823327415304289848401996949102561421942358401 = (150628613383417882024659761713226109130727256900251376796546677220061604667411933777658241 : Int) * 716314777625841684957794651042575478332481091985170823327415304289848401996949102561421942358401 := rfl
  have hBridge19 : (q11EdgeS001G006082F04LogP3 * (q11EdgeS001G006082F04LogY ^ 2)) = q11EdgeS001G006082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082F04LogY ^ 2) 3 q11EdgeS001G006082F04LogP3 q11EdgeS001G006082F04LogP4 q11EdgeS001G006082F04LogP3_exact hBridge19
theorem q11EdgeS001G006082F04LogP5_exact : (q11EdgeS001G006082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G006082F04LogP5 := by
  have hBridge1 : q11EdgeS001G006082F04LogP5 = N3.frac (2967456407129643094507948780579204864745214839650478108571381334007183519635573793674208705872028473409709816801) (658991614696270325734688394609051898332064029839248892827848552003441554656342137705818578186635380357974485680142433249) := rfl
  have hBridge2 : q11EdgeS001G006082F04LogP4 = N3.frac (150628613383417882024659761713226109130727256900251376796546677220061604667411933777658241) (716314777625841684957794651042575478332481091985170823327415304289848401996949102561421942358401) := rfl
  have hBridge3 : q11EdgeS001G006082F04LogY = N3.frac (-140358408369) (959153219407) := rfl
  have hInt4 : (959153219407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959153219407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (919974898298812681431649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140358408369 : Int) * (-140358408369 : Int) * (919974898298812681431649 : Int) = (19700482799878969240161 : Int) * 959153219407 * 959153219407 := rfl
  have hBridge8 : (q11EdgeS001G006082F04LogY * q11EdgeS001G006082F04LogY) = N3.frac (19700482799878969240161) (919974898298812681431649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082F04LogY ^ 2) = (q11EdgeS001G006082F04LogY * q11EdgeS001G006082F04LogY) := pow_two q11EdgeS001G006082F04LogY
  have hBridge10 : (q11EdgeS001G006082F04LogY ^ 2) = N3.frac (19700482799878969240161) (919974898298812681431649) := hBridge9.trans hBridge8
  have hInt11 : (716314777625841684957794651042575478332481091985170823327415304289848401996949102561421942358401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (919974898298812681431649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (658991614696270325734688394609051898332064029839248892827848552003441554656342137705818578186635380357974485680142433249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (150628613383417882024659761713226109130727256900251376796546677220061604667411933777658241 : Int) * (19700482799878969240161 : Int) * (658991614696270325734688394609051898332064029839248892827848552003441554656342137705818578186635380357974485680142433249 : Int) = (2967456407129643094507948780579204864745214839650478108571381334007183519635573793674208705872028473409709816801 : Int) * 716314777625841684957794651042575478332481091985170823327415304289848401996949102561421942358401 * 919974898298812681431649 := rfl
  have hBridge15 : (q11EdgeS001G006082F04LogP4 * (q11EdgeS001G006082F04LogY ^ 2)) = N3.frac (2967456407129643094507948780579204864745214839650478108571381334007183519635573793674208705872028473409709816801) (658991614696270325734688394609051898332064029839248892827848552003441554656342137705818578186635380357974485680142433249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (658991614696270325734688394609051898332064029839248892827848552003441554656342137705818578186635380357974485680142433249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (658991614696270325734688394609051898332064029839248892827848552003441554656342137705818578186635380357974485680142433249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2967456407129643094507948780579204864745214839650478108571381334007183519635573793674208705872028473409709816801 : Int) * 658991614696270325734688394609051898332064029839248892827848552003441554656342137705818578186635380357974485680142433249 = (2967456407129643094507948780579204864745214839650478108571381334007183519635573793674208705872028473409709816801 : Int) * 658991614696270325734688394609051898332064029839248892827848552003441554656342137705818578186635380357974485680142433249 := rfl
  have hBridge19 : (q11EdgeS001G006082F04LogP4 * (q11EdgeS001G006082F04LogY ^ 2)) = q11EdgeS001G006082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082F04LogY ^ 2) 4 q11EdgeS001G006082F04LogP4 q11EdgeS001G006082F04LogP5 q11EdgeS001G006082F04LogP4_exact hBridge19
theorem q11EdgeS001G006082F04LogP6_exact : (q11EdgeS001G006082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G006082F04LogP6 := by
  have hBridge1 : q11EdgeS001G006082F04LogP6 = N3.frac (58460323908048177649748609774372423146850636679536443414504834632189544183399372918343685541019010650229485131646231136512077481744961) (606255743709971645326561339117802193770516231434178080458979970297066882520294074986415571920757175054154300780095566745539381312345031738497601) := rfl
  have hBridge2 : q11EdgeS001G006082F04LogP5 = N3.frac (2967456407129643094507948780579204864745214839650478108571381334007183519635573793674208705872028473409709816801) (658991614696270325734688394609051898332064029839248892827848552003441554656342137705818578186635380357974485680142433249) := rfl
  have hBridge3 : q11EdgeS001G006082F04LogY = N3.frac (-140358408369) (959153219407) := rfl
  have hInt4 : (959153219407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959153219407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (919974898298812681431649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140358408369 : Int) * (-140358408369 : Int) * (919974898298812681431649 : Int) = (19700482799878969240161 : Int) * 959153219407 * 959153219407 := rfl
  have hBridge8 : (q11EdgeS001G006082F04LogY * q11EdgeS001G006082F04LogY) = N3.frac (19700482799878969240161) (919974898298812681431649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082F04LogY ^ 2) = (q11EdgeS001G006082F04LogY * q11EdgeS001G006082F04LogY) := pow_two q11EdgeS001G006082F04LogY
  have hBridge10 : (q11EdgeS001G006082F04LogY ^ 2) = N3.frac (19700482799878969240161) (919974898298812681431649) := hBridge9.trans hBridge8
  have hInt11 : (658991614696270325734688394609051898332064029839248892827848552003441554656342137705818578186635380357974485680142433249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (919974898298812681431649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (606255743709971645326561339117802193770516231434178080458979970297066882520294074986415571920757175054154300780095566745539381312345031738497601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2967456407129643094507948780579204864745214839650478108571381334007183519635573793674208705872028473409709816801 : Int) * (19700482799878969240161 : Int) * (606255743709971645326561339117802193770516231434178080458979970297066882520294074986415571920757175054154300780095566745539381312345031738497601 : Int) = (58460323908048177649748609774372423146850636679536443414504834632189544183399372918343685541019010650229485131646231136512077481744961 : Int) * 658991614696270325734688394609051898332064029839248892827848552003441554656342137705818578186635380357974485680142433249 * 919974898298812681431649 := rfl
  have hBridge15 : (q11EdgeS001G006082F04LogP5 * (q11EdgeS001G006082F04LogY ^ 2)) = N3.frac (58460323908048177649748609774372423146850636679536443414504834632189544183399372918343685541019010650229485131646231136512077481744961) (606255743709971645326561339117802193770516231434178080458979970297066882520294074986415571920757175054154300780095566745539381312345031738497601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (606255743709971645326561339117802193770516231434178080458979970297066882520294074986415571920757175054154300780095566745539381312345031738497601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (606255743709971645326561339117802193770516231434178080458979970297066882520294074986415571920757175054154300780095566745539381312345031738497601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (58460323908048177649748609774372423146850636679536443414504834632189544183399372918343685541019010650229485131646231136512077481744961 : Int) * 606255743709971645326561339117802193770516231434178080458979970297066882520294074986415571920757175054154300780095566745539381312345031738497601 = (58460323908048177649748609774372423146850636679536443414504834632189544183399372918343685541019010650229485131646231136512077481744961 : Int) * 606255743709971645326561339117802193770516231434178080458979970297066882520294074986415571920757175054154300780095566745539381312345031738497601 := rfl
  have hBridge19 : (q11EdgeS001G006082F04LogP5 * (q11EdgeS001G006082F04LogY ^ 2)) = q11EdgeS001G006082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082F04LogY ^ 2) 5 q11EdgeS001G006082F04LogP5 q11EdgeS001G006082F04LogP6 q11EdgeS001G006082F04LogP5_exact hBridge19
def q11EdgeS001G006082F04LogPositive : QI := ⟨((4248617619035 : Rat) / 1099511627776), ((4248617619101 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G006082F04LogPositive_exact : logPos q11EdgeS001G006082F04LogArgument q11EdgeS001G006082F04LogK = q11EdgeS001G006082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G006082F04LogArgument q11EdgeS001G006082F04LogK q11EdgeS001G006082F04LogDown q11EdgeS001G006082F04LogUp q11EdgeS001G006082F04LogY q11EdgeS001G006082F04LogH0 q11EdgeS001G006082F04LogP6 q11EdgeS001G006082F04LogPositive
    q11EdgeS001G006082F04LogDown_exact q11EdgeS001G006082F04LogUp_exact q11EdgeS001G006082F04LogY_exact q11EdgeS001G006082F04LogH0_exact q11EdgeS001G006082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082F04LogDown = N3.frac (409397405519) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G006082F04LogUp = N3.frac (818794811039) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G006082F04LogY = N3.frac (-140358408369) (959153219407) := rfl
  have hBridge7 : q11EdgeS001G006082F04LogH0 = N3.frac (255546409844836245001379047096337866059787777718260435736973181640899633774618816165276749431442946642347497773694399299468) (253711771658064075407855031924484980857844651488110823738721692521324998542691723016740152601854621437820176986854836800865) := rfl
  have hBridge8 : q11EdgeS001G006082F04LogP6 = N3.frac (58460323908048177649748609774372423146850636679536443414504834632189544183399372918343685541019010650229485131646231136512077481744961) (606255743709971645326561339117802193770516231434178080458979970297066882520294074986415571920757175054154300780095566745539381312345031738497601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (409397405519 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 409397405518 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G006082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (959153219407 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 959153219406 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-140358408369 : Int) * 1 < (0 : Int) * 959153219407 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 140358408368 rfl
  have hBridge16 : q11EdgeS001G006082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G006082F04LogY) = N3.frac (140358408369) (959153219407) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-140358408369) (959153219407))
  have hInt18 : (959153219407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (253711771658064075407855031924484980857844651488110823738721692521324998542691723016740152601854621437820176986854836800865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (243348462587285816300534970446714532300220466085897409973397631588616827353572349463038239522433327631066462025284349436919245312387055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-140358408369 : Int) * (255546409844836245001379047096337866059787777718260435736973181640899633774618816165276749431442946642347497773694399299468 : Int) * (243348462587285816300534970446714532300220466085897409973397631588616827353572349463038239522433327631066462025284349436919245312387055 : Int) = (-35868087350233367601836095260507873888817717874454597267465963300754604309880492706637252594599357673751287481325516842682877068447692 : Int) * 959153219407 * 253711771658064075407855031924484980857844651488110823738721692521324998542691723016740152601854621437820176986854836800865 := rfl
  have hBridge22 : (q11EdgeS001G006082F04LogY * q11EdgeS001G006082F04LogH0) = N3.frac (-35868087350233367601836095260507873888817717874454597267465963300754604309880492706637252594599357673751287481325516842682877068447692) (243348462587285816300534970446714532300220466085897409973397631588616827353572349463038239522433327631066462025284349436919245312387055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (243348462587285816300534970446714532300220466085897409973397631588616827353572349463038239522433327631066462025284349436919245312387055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (243348462587285816300534970446714532300220466085897409973397631588616827353572349463038239522433327631066462025284349436919245312387055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-35868087350233367601836095260507873888817717874454597267465963300754604309880492706637252594599357673751287481325516842682877068447692 : Int) * (243348462587285816300534970446714532300220466085897409973397631588616827353572349463038239522433327631066462025284349436919245312387055 : Int) = (-71736174700466735203672190521015747777635435748909194534931926601509208619760985413274505189198715347502574962651033685365754136895384 : Int) * 1 * 243348462587285816300534970446714532300220466085897409973397631588616827353572349463038239522433327631066462025284349436919245312387055 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G006082F04LogY * q11EdgeS001G006082F04LogH0)) = N3.frac (-71736174700466735203672190521015747777635435748909194534931926601509208619760985413274505189198715347502574962651033685365754136895384) (243348462587285816300534970446714532300220466085897409973397631588616827353572349463038239522433327631066462025284349436919245312387055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (959153219407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (606255743709971645326561339117802193770516231434178080458979970297066882520294074986415571920757175054154300780095566745539381312345031738497601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (581492148363404393703656074263701059381197883536440998685182114713760934538541116035607565598991395142286767162963674389112347142438709824761568140496142607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (140358408369 : Int) * (58460323908048177649748609774372423146850636679536443414504834632189544183399372918343685541019010650229485131646231136512077481744961 : Int) * (581492148363404393703656074263701059381197883536440998685182114713760934538541116035607565598991395142286767162963674389112347142438709824761568140496142607 : Int) = (8205398016469840124289674020901389518737729719314026310390930317229673955105537814691402306258866997237270297672215435098325157483328378745978609 : Int) * 959153219407 * 606255743709971645326561339117802193770516231434178080458979970297066882520294074986415571920757175054154300780095566745539381312345031738497601 := rfl
  have hBridge32 : ((-q11EdgeS001G006082F04LogY) * q11EdgeS001G006082F04LogP6) = N3.frac (8205398016469840124289674020901389518737729719314026310390930317229673955105537814691402306258866997237270297672215435098325157483328378745978609) (581492148363404393703656074263701059381197883536440998685182114713760934538541116035607565598991395142286767162963674389112347142438709824761568140496142607) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (959153219407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (959153219407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (919974898298812681431649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-140358408369 : Int) * (-140358408369 : Int) * (919974898298812681431649 : Int) = (19700482799878969240161 : Int) * 959153219407 * 959153219407 := rfl
  have hBridge37 : (q11EdgeS001G006082F04LogY * q11EdgeS001G006082F04LogY) = N3.frac (19700482799878969240161) (919974898298812681431649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G006082F04LogY ^ 2) = (q11EdgeS001G006082F04LogY * q11EdgeS001G006082F04LogY) := pow_two q11EdgeS001G006082F04LogY
  have hBridge39 : (q11EdgeS001G006082F04LogY ^ 2) = N3.frac (19700482799878969240161) (919974898298812681431649) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (919974898298812681431649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (919974898298812681431649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 919974898298812681431649 - (19700482799878969240161 : Int) * 1) * (919974898298812681431649 : Int) = (900274415498933712191488 : Int) * 1 * 919974898298812681431649 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G006082F04LogY ^ 2)) = N3.frac (900274415498933712191488) (919974898298812681431649) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (581492148363404393703656074263701059381197883536440998685182114713760934538541116035607565598991395142286767162963674389112347142438709824761568140496142607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (919974898298812681431649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (569039986800864614292279302445840054600327284941044151785785040415316778510120419137232111748374756120552542241777798328254197340819809367850624359159824384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (900274415498933712191488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (8205398016469840124289674020901389518737729719314026310390930317229673955105537814691402306258866997237270297672215435098325157483328378745978609 : Int) * 919974898298812681431649 * (569039986800864614292279302445840054600327284941044151785785040415316778510120419137232111748374756120552542241777798328254197340819809367850624359159824384 : Int) = (8205398016469840124289674020901389518737729719314026310390930317229673955105537814691402306258866997237270297672215435098325157483328378745978609 : Int) * 581492148363404393703656074263701059381197883536440998685182114713760934538541116035607565598991395142286767162963674389112347142438709824761568140496142607 * (900274415498933712191488 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G006082F04LogY) * q11EdgeS001G006082F04LogP6) / ((1 : Rat) - (q11EdgeS001G006082F04LogY ^ 2))) = N3.frac (8205398016469840124289674020901389518737729719314026310390930317229673955105537814691402306258866997237270297672215435098325157483328378745978609) (569039986800864614292279302445840054600327284941044151785785040415316778510120419137232111748374756120552542241777798328254197340819809367850624359159824384) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (569039986800864614292279302445840054600327284941044151785785040415316778510120419137232111748374756120552542241777798328254197340819809367850624359159824384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (284519993400432307146139651222920027300163642470522075892892520207658389255060209568616055874187378060276271120888899164127098670409904683925312179579912192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (8205398016469840124289674020901389518737729719314026310390930317229673955105537814691402306258866997237270297672215435098325157483328378745978609 : Int) * (284519993400432307146139651222920027300163642470522075892892520207658389255060209568616055874187378060276271120888899164127098670409904683925312179579912192 : Int) = (8205398016469840124289674020901389518737729719314026310390930317229673955105537814691402306258866997237270297672215435098325157483328378745978609 : Int) * 1 * 569039986800864614292279302445840054600327284941044151785785040415316778510120419137232111748374756120552542241777798328254197340819809367850624359159824384 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G006082F04LogY) * q11EdgeS001G006082F04LogP6) / ((1 : Rat) - (q11EdgeS001G006082F04LogY ^ 2)))) = N3.frac (8205398016469840124289674020901389518737729719314026310390930317229673955105537814691402306258866997237270297672215435098325157483328378745978609) (284519993400432307146139651222920027300163642470522075892892520207658389255060209568616055874187378060276271120888899164127098670409904683925312179579912192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS001G006082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS001G006082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G006082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G006082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((818794811039 : Int) * 549755813888 - (409397405519 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G006082F04LogUp - q11EdgeS001G006082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (818794811038 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (409397405519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (818794811038 : Int) = (1 : Int) * 1099511627776 * (409397405519 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G006082F04LogUp - q11EdgeS001G006082F04LogDown) / q11EdgeS001G006082F04LogDown) = N3.frac (1) (818794811038) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (243348462587285816300534970446714532300220466085897409973397631588616827353572349463038239522433327631066462025284349436919245312387055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (284519993400432307146139651222920027300163642470522075892892520207658389255060209568616055874187378060276271120888899164127098670409904683925312179579912192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (109540197459166438251263765720824210510563002351150999218763620279948479863198180683917181511562140553206364381542226178188932988107813303311245189138266193920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-71736174700466735203672190521015747777635435748909194534931926601509208619760985413274505189198715347502574962651033685365754136895384 : Int) * 284519993400432307146139651222920027300163642470522075892892520207658389255060209568616055874187378060276271120888899164127098670409904683925312179579912192 - (8205398016469840124289674020901389518737729719314026310390930317229673955105537814691402306258866997237270297672215435098325157483328378745978609 : Int) * 243348462587285816300534970446714532300220466085897409973397631588616827353572349463038239522433327631066462025284349436919245312387055) * (109540197459166438251263765720824210510563002351150999218763620279948479863198180683917181511562140553206364381542226178188932988107813303311245189138266193920 : Int) = (-32291121377455121338424318508755631385447371699593512966656728122964240450621353274050021428068206038935507888498558794790934461688864522803205237292817410161 : Int) * 243348462587285816300534970446714532300220466085897409973397631588616827353572349463038239522433327631066462025284349436919245312387055 * 284519993400432307146139651222920027300163642470522075892892520207658389255060209568616055874187378060276271120888899164127098670409904683925312179579912192 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G006082F04LogY * q11EdgeS001G006082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G006082F04LogY) * q11EdgeS001G006082F04LogP6) / ((1 : Rat) - (q11EdgeS001G006082F04LogY ^ 2))))) = N3.frac (-32291121377455121338424318508755631385447371699593512966656728122964240450621353274050021428068206038935507888498558794790934461688864522803205237292817410161) (109540197459166438251263765720824210510563002351150999218763620279948479863198180683917181511562140553206364381542226178188932988107813303311245189138266193920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G006082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (109540197459166438251263765720824210510563002351150999218763620279948479863198180683917181511562140553206364381542226178188932988107813303311245189138266193920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (10446567293087619614721657344896718073898601756205654069782602336878631578750436848060339118152822547264706075815413110560315417109280901270985144532992000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-32291121377455121338424318508755631385447371699593512966656728122964240450621353274050021428068206038935507888498558794790934461688864522803205237292817410161 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 109540197459166438251263765720824210510563002351150999218763620279948479863198180683917181511562140553206364381542226178188932988107813303311245189138266193920) * (10446567293087619614721657344896718073898601756205654069782602336878631578750436848060339118152822547264706075815413110560315417109280901270985144532992000000000000000000000 : Int) = (40366530683836964432511779432458731030297882425329233131378076480931690168684707771871544605936172288793713380502696751944536406687599009743069435349752616195141008653323359 : Int) * 109540197459166438251263765720824210510563002351150999218763620279948479863198180683917181511562140553206364381542226178188932988107813303311245189138266193920 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G006082F04LogY * q11EdgeS001G006082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G006082F04LogY) * q11EdgeS001G006082F04LogP6) / ((1 : Rat) - (q11EdgeS001G006082F04LogY ^ 2))))) + ((q11EdgeS001G006082F04LogK : Rat) * L2.lo)) = N3.frac (40366530683836964432511779432458731030297882425329233131378076480931690168684707771871544605936172288793713380502696751944536406687599009743069435349752616195141008653323359) (10446567293087619614721657344896718073898601756205654069782602336878631578750436848060339118152822547264706075815413110560315417109280901270985144532992000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (243348462587285816300534970446714532300220466085897409973397631588616827353572349463038239522433327631066462025284349436919245312387055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (284519993400432307146139651222920027300163642470522075892892520207658389255060209568616055874187378060276271120888899164127098670409904683925312179579912192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (109540197459166438251263765720824210510563002351150999218763620279948479863198180683917181511562140553206364381542226178188932988107813303311245189138266193920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-71736174700466735203672190521015747777635435748909194534931926601509208619760985413274505189198715347502574962651033685365754136895384 : Int) * 284519993400432307146139651222920027300163642470522075892892520207658389255060209568616055874187378060276271120888899164127098670409904683925312179579912192 + (8205398016469840124289674020901389518737729719314026310390930317229673955105537814691402306258866997237270297672215435098325157483328378745978609 : Int) * 243348462587285816300534970446714532300220466085897409973397631588616827353572349463038239522433327631066462025284349436919245312387055) * (109540197459166438251263765720824210510563002351150999218763620279948479863198180683917181511562140553206364381542226178188932988107813303311245189138266193920 : Int) = (-32291121371136964865742541613052582389353301770165461082784927863963224106354504328618757310755826263116180300625860665583328576663154151541042385658413881231 : Int) * 243348462587285816300534970446714532300220466085897409973397631588616827353572349463038239522433327631066462025284349436919245312387055 * 284519993400432307146139651222920027300163642470522075892892520207658389255060209568616055874187378060276271120888899164127098670409904683925312179579912192 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G006082F04LogY * q11EdgeS001G006082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G006082F04LogY) * q11EdgeS001G006082F04LogP6) / ((1 : Rat) - (q11EdgeS001G006082F04LogY ^ 2))))) = N3.frac (-32291121371136964865742541613052582389353301770165461082784927863963224106354504328618757310755826263116180300625860665583328576663154151541042385658413881231) (109540197459166438251263765720824210510563002351150999218763620279948479863198180683917181511562140553206364381542226178188932988107813303311245189138266193920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (109540197459166438251263765720824210510563002351150999218763620279948479863198180683917181511562140553206364381542226178188932988107813303311245189138266193920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (818794811038 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (109540197459166438251263765720824210510563002351150999218763620279948479863198180683917181511562140553206364381542226178188932988107813303311245189138266193920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-32291121371136964865742541613052582389353301770165461082784927863963224106354504328618757310755826263116180300625860665583328576663154151541042385658413881231 : Int) * 818794811038 + (1 : Int) * 109540197459166438251263765720824210510563002351150999218763620279948479863198180683917181511562140553206364381542226178188932988107813303311245189138266193920) * (109540197459166438251263765720824210510563002351150999218763620279948479863198180683917181511562140553206364381542226178188932988107813303311245189138266193920 : Int) = (-32291121371003182633634474780871403329465562195525156115690040631624427682971852706300821762632481315974258278159827563759197734303832017319000311428813461391 : Int) * 109540197459166438251263765720824210510563002351150999218763620279948479863198180683917181511562140553206364381542226178188932988107813303311245189138266193920 * 818794811038 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G006082F04LogY * q11EdgeS001G006082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G006082F04LogY) * q11EdgeS001G006082F04LogP6) / ((1 : Rat) - (q11EdgeS001G006082F04LogY ^ 2))))) + ((q11EdgeS001G006082F04LogUp - q11EdgeS001G006082F04LogDown) / q11EdgeS001G006082F04LogDown)) = N3.frac (-32291121371003182633634474780871403329465562195525156115690040631624427682971852706300821762632481315974258278159827563759197734303832017319000311428813461391) (109540197459166438251263765720824210510563002351150999218763620279948479863198180683917181511562140553206364381542226178188932988107813303311245189138266193920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G006082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (109540197459166438251263765720824210510563002351150999218763620279948479863198180683917181511562140553206364381542226178188932988107813303311245189138266193920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (10446567293087619614721657344896718073898601756205654069782602336878631578750436848060339118152822547264706075815413110560315417109280901270985144532992000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-32291121371003182633634474780871403329465562195525156115690040631624427682971852706300821762632481315974258278159827563759197734303832017319000311428813461391 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 109540197459166438251263765720824210510563002351150999218763620279948479863198180683917181511562140553206364381542226178188932988107813303311245189138266193920) * (10446567293087619614721657344896718073898601756205654069782602336878631578750436848060339118152822547264706075815413110560315417109280901270985144532992000000000000000000000 : Int) = (40366530684452269255953006860193032281279155322896343394633202051748370958914703717747560321021670508003837653746420056154338549181255727286989811535422594202444959071302561 : Int) * 109540197459166438251263765720824210510563002351150999218763620279948479863198180683917181511562140553206364381542226178188932988107813303311245189138266193920 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G006082F04LogY * q11EdgeS001G006082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G006082F04LogY) * q11EdgeS001G006082F04LogP6) / ((1 : Rat) - (q11EdgeS001G006082F04LogY ^ 2))))) + ((q11EdgeS001G006082F04LogUp - q11EdgeS001G006082F04LogDown) / q11EdgeS001G006082F04LogDown)) + ((q11EdgeS001G006082F04LogK : Rat) * L2.hi)) = N3.frac (40366530684452269255953006860193032281279155322896343394633202051748370958914703717747560321021670508003837653746420056154338549181255727286989811535422594202444959071302561) (10446567293087619614721657344896718073898601756205654069782602336878631578750436848060339118152822547264706075815413110560315417109280901270985144532992000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (10446567293087619614721657344896718073898601756205654069782602336878631578750436848060339118152822547264706075815413110560315417109280901270985144532992000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4248617619035 : Int) * 10446567293087619614721657344896718073898601756205654069782602336878631578750436848060339118152822547264706075815413110560315417109280901270985144532992000000000000000000000 ≤ (40366530683836964432511779432458731030297882425329233131378076480931690168684707771871544605936172288793713380502696751944536406687599009743069435349752616195141008653323359 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8603715455150837152762653953457706173472363234680853053505810553774961297112033467156787585720082752133120944554815589339994356836148301383876866931350086266068126174019584 rfl
  have hInt115 : (40366530683836964432511779432458731030297882425329233131378076480931690168684707771871544605936172288793713380502696751944536406687599009743069435349752616195141008653323359 : Int) * 1099511627776 < ((4248617619035 : Int)+1) * 10446567293087619614721657344896718073898601756205654069782602336878631578750436848060339118152822547264706075815413110560315417109280901270985144532992000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1842851837936782461959003391439011900426238521524801016276791783103670281638403380903551532432739795131585131260597521220321060273132599887108277601641913733931873825980415 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G006082F04LogY * q11EdgeS001G006082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G006082F04LogY) * q11EdgeS001G006082F04LogP6) / ((1 : Rat) - (q11EdgeS001G006082F04LogY ^ 2))))) + ((q11EdgeS001G006082F04LogK : Rat) * L2.lo))) = N3.frac (4248617619035) 1099511627776 := root129_rdn_cert (4248617619035 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (10446567293087619614721657344896718073898601756205654069782602336878631578750436848060339118152822547264706075815413110560315417109280901270985144532992000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4248617619101 : Int)-1) * 10446567293087619614721657344896718073898601756205654069782602336878631578750436848060339118152822547264706075815413110560315417109280901270985144532992000000000000000000000 < (40366530684452269255953006860193032281279155322896343394633202051748370958914703717747560321021670508003837653746420056154338549181255727286989811535422594202444959071302561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6111649404743813131413902631543512266548764833432335261566516015836748550352471514247530921459629833382439803217750511012289506005839311210105996231757427533576093707534335 rfl
  have hInt119 : (40366530684452269255953006860193032281279155322896343394633202051748370958914703717747560321021670508003837653746420056154338549181255727286989811535422594202444959071302561 : Int) * 1099511627776 ≤ (4248617619101 : Int) * 10446567293087619614721657344896718073898601756205654069782602336878631578750436848060339118152822547264706075815413110560315417109280901270985144532992000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4334917888343806483307754713353205807349836922773318808216086321041883028397965333812808196693192713882266272597662599548025911103441590060879148301234572466423906292465664 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G006082F04LogY * q11EdgeS001G006082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G006082F04LogY) * q11EdgeS001G006082F04LogP6) / ((1 : Rat) - (q11EdgeS001G006082F04LogY ^ 2))))) + ((q11EdgeS001G006082F04LogUp - q11EdgeS001G006082F04LogDown) / q11EdgeS001G006082F04LogDown)) + ((q11EdgeS001G006082F04LogK : Rat) * L2.hi))) = N3.frac (4248617619101) 1099511627776 := root129_rup_cert (4248617619101 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G006082F04LogPositive.lo = N3.frac (4248617619035) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G006082F04LogPositive.hi = N3.frac (4248617619101) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4248617619035 : Int) * 1099511627776 = (4248617619035 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G006082F04LogY * q11EdgeS001G006082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G006082F04LogY) * q11EdgeS001G006082F04LogP6) / ((1 : Rat) - (q11EdgeS001G006082F04LogY ^ 2))))) + ((q11EdgeS001G006082F04LogK : Rat) * L2.lo))) = q11EdgeS001G006082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4248617619101 : Int) * 1099511627776 = (4248617619101 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G006082F04LogY * q11EdgeS001G006082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G006082F04LogY) * q11EdgeS001G006082F04LogP6) / ((1 : Rat) - (q11EdgeS001G006082F04LogY ^ 2))))) + ((q11EdgeS001G006082F04LogUp - q11EdgeS001G006082F04LogDown) / q11EdgeS001G006082F04LogDown)) + ((q11EdgeS001G006082F04LogK : Rat) * L2.hi))) = q11EdgeS001G006082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G006082F04LogValue : QI := ⟨((4248617619035 : Rat) / 1099511627776), ((4248617619101 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G006082F04LogValue_exact : logI q11EdgeS001G006082F04LogArgument = q11EdgeS001G006082F04LogValue := by
  refine q11LogI082_exact q11EdgeS001G006082F04LogArgument q11EdgeS001G006082F04LogK q11EdgeS001G006082F04LogPositive q11EdgeS001G006082F04LogValue q11EdgeS001G006082F04LogK_exact q11EdgeS001G006082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082F04LogArgument = N3.frac (1194538946199558953087611072353136703528452121) (25063694290973776644765473509653828025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25063694290973776644765473509653828025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25063694290973776644765473509653828024999999 rfl
  have hInt7 : (0 : Int) * 25063694290973776644765473509653828025000000 < (1194538946199558953087611072353136703528452121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1194538946199558953087611072353136703528452120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G006082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G006082F04LogPositive.lo = N3.frac (4248617619035) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G006082F04LogPositive.hi = N3.frac (4248617619101) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G006082F04LogValue.lo = N3.frac (4248617619035) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G006082F04LogValue.hi = N3.frac (4248617619101) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4248617619035 : Int) * 1099511627776 = (4248617619035 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G006082F04LogPositive.lo = q11EdgeS001G006082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4248617619101 : Int) * 1099511627776 = (4248617619101 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G006082F04LogPositive.hi = q11EdgeS001G006082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G006082F04AtanMagnitude : Rat := ((34559688118155909472261 : Rat) / 408538095350000000000)
def q11EdgeS001G006082F04AtanReduced : Rat := ((408538095350000000000 : Rat) / 34559688118155909472261)
def q11EdgeS001G006082F04AtanRatio : Rat := ((408538095350000000000 : Rat) / 34559688118155909472261)
def q11EdgeS001G006082F04AtanDown : Rat := ((6498791087 : Rat) / 549755813888)
def q11EdgeS001G006082F04AtanUp : Rat := ((12997582175 : Rat) / 1099511627776)
def q11EdgeS001G006082F04AtanIndex : Nat := 0
theorem q11EdgeS001G006082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G006082F04AtanArgument = q11EdgeS001G006082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS001G006082F04AtanArgument = N3.frac (34559688118155909472261) (408538095350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (408538095350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408538095349999999999 rfl
  have hInt5 : (0 : Int) * 408538095350000000000 ≤ (34559688118155909472261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34559688118155909472261 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G006082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G006082F04AtanMagnitude = N3.frac (34559688118155909472261) (408538095350000000000) := rfl
  have hInt8 : (408538095350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (408538095350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34559688118155909472261 : Int) * 408538095350000000000 = (34559688118155909472261 : Int) * 408538095350000000000 := rfl
  have hBridge11 : q11EdgeS001G006082F04AtanArgument = q11EdgeS001G006082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G006082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS001G006082F04AtanMagnitude = q11EdgeS001G006082F04AtanReduced := by
  have hBridge1 : q11EdgeS001G006082F04AtanMagnitude = N3.frac (34559688118155909472261) (408538095350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (408538095350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408538095349999999999 rfl
  have hInt5 : (1 : Int) * 408538095350000000000 < (34559688118155909472261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34151150022805909472260 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G006082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (408538095350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34559688118155909472261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34559688118155909472261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 408538095350000000000 * (34559688118155909472261 : Int) = (408538095350000000000 : Int) * 1 * (34559688118155909472261 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G006082F04AtanMagnitude) = N3.frac (408538095350000000000) (34559688118155909472261) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G006082F04AtanReduced = N3.frac (408538095350000000000) (34559688118155909472261) := rfl
  have hInt14 : (34559688118155909472261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34559688118155909472261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (408538095350000000000 : Int) * 34559688118155909472261 = (408538095350000000000 : Int) * 34559688118155909472261 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G006082F04AtanMagnitude) = q11EdgeS001G006082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G006082F04AtanIndex_exact : atIdx q11EdgeS001G006082F04AtanReduced = q11EdgeS001G006082F04AtanIndex := by
  have hBridge1 : q11EdgeS001G006082F04AtanReduced = N3.frac (408538095350000000000) (34559688118155909472261) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (34559688118155909472261 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34559688118155909472260 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (408538095350000000000 : Int) * 8 < (1 : Int) * 34559688118155909472261 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31291383355355909472260 rfl
  have hBridge13 : q11EdgeS001G006082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G006082F04AtanIndex]
theorem q11EdgeS001G006082F04AtanRatio_exact : (q11EdgeS001G006082F04AtanReduced - (q11EdgeS001G006082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS001G006082F04AtanReduced * ((q11EdgeS001G006082F04AtanIndex : Rat) / 4)) = q11EdgeS001G006082F04AtanRatio := by
  have hBridge1 : q11EdgeS001G006082F04AtanReduced = N3.frac (408538095350000000000) (34559688118155909472261) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G006082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G006082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G006082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G006082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (34559688118155909472261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34559688118155909472261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((408538095350000000000 : Int) * 1 - (0 : Int) * 34559688118155909472261) * (34559688118155909472261 : Int) = (408538095350000000000 : Int) * 34559688118155909472261 * 1 := rfl
  have hBridge16 : (q11EdgeS001G006082F04AtanReduced - ((q11EdgeS001G006082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (408538095350000000000) (34559688118155909472261) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (34559688118155909472261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (408538095350000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 34559688118155909472261 * 1 := rfl
  have hBridge22 : (q11EdgeS001G006082F04AtanReduced * ((q11EdgeS001G006082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G006082F04AtanReduced * ((q11EdgeS001G006082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (34559688118155909472261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34559688118155909472261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (408538095350000000000 : Int) * 1 * (34559688118155909472261 : Int) = (408538095350000000000 : Int) * 34559688118155909472261 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G006082F04AtanReduced - ((q11EdgeS001G006082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G006082F04AtanReduced * ((q11EdgeS001G006082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (408538095350000000000) (34559688118155909472261) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G006082F04AtanRatio = N3.frac (408538095350000000000) (34559688118155909472261) := rfl
  have hInt35 : (34559688118155909472261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (34559688118155909472261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (408538095350000000000 : Int) * 34559688118155909472261 = (408538095350000000000 : Int) * 34559688118155909472261 := rfl
  have hBridge38 : ((q11EdgeS001G006082F04AtanReduced - ((q11EdgeS001G006082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G006082F04AtanReduced * ((q11EdgeS001G006082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G006082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G006082F04AtanDown_exact : rdn q11EdgeS001G006082F04AtanRatio = q11EdgeS001G006082F04AtanDown := by
  have hBridge1 : q11EdgeS001G006082F04AtanRatio = N3.frac (408538095350000000000) (34559688118155909472261) := rfl
  have hInt2 : 0 < (34559688118155909472261 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (12997582174 : Int) * 34559688118155909472261 ≤ (408538095350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3242341732182678924586 rfl
  have hInt4 : (408538095350000000000 : Int) * 1099511627776 < ((12997582174 : Int)+1) * 34559688118155909472261 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31317346385973230547674 rfl
  have hBridge5 : (rdn q11EdgeS001G006082F04AtanRatio) = N3.frac (12997582174) 1099511627776 := root129_rdn_cert (12997582174 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G006082F04AtanDown = N3.frac (6498791087) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12997582174 : Int) * 549755813888 = (6498791087 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G006082F04AtanRatio) = q11EdgeS001G006082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G006082F04AtanUp_exact : rup q11EdgeS001G006082F04AtanRatio = q11EdgeS001G006082F04AtanUp := by
  have hBridge1 : q11EdgeS001G006082F04AtanRatio = N3.frac (408538095350000000000) (34559688118155909472261) := rfl
  have hInt2 : 0 < (34559688118155909472261 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((12997582175 : Int)-1) * 34559688118155909472261 < (408538095350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3242341732182678924585 rfl
  have hInt4 : (408538095350000000000 : Int) * 1099511627776 ≤ (12997582175 : Int) * 34559688118155909472261 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31317346385973230547675 rfl
  have hBridge5 : (rup q11EdgeS001G006082F04AtanRatio) = N3.frac (12997582175) 1099511627776 := root129_rup_cert (12997582175 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G006082F04AtanUp = N3.frac (12997582175) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12997582175 : Int) * 1099511627776 = (12997582175 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G006082F04AtanRatio) = q11EdgeS001G006082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G006082F04AtanH0 : Rat := ((8737381917575028001992427402187254710029642509300474665206941409647639915983326895712959999034276399705494990303694704997 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS001G006082F04AtanH1 : Rat := ((9636164829179974609813746612488088427306230945930800303716108182511942469533185499386126703575227 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS001G006082F04AtanH2 : Rat := ((19129731448871970423125990084593109815938305586050439378951630744337670437 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS001G006082F04AtanH3 : Rat := ((9042058624582489184314024635847723811792349230335 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G006082F04AtanH4 : Rat := ((3324165895369897994667863 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G006082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G006082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G006082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G006082F04AtanP1 : Rat := ((42234285592470641569 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G006082F04AtanP2 : Rat := ((1783734879506373211337447451182470781761 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G006082F04AtanP3 : Rat := ((75334768322323373974134833371216373957969147641536653623009 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G006082F04AtanP4 : Rat := ((3181710120367615758964100344167845073562923219495541610549749068618470490261121 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G006082F04AtanP5 : Rat := ((134377253896060025035362641548518250420719342839313381154927655380062408426123324581985325207138849 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G006082F04AtanP6 : Rat := ((5675327318178137302529728755548467266795214098557263766506908760009961244061803587027671745220060548454626685894214081 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G006082F04AtanH6_exact : hsum (-q11EdgeS001G006082F04AtanDown ^ 2) 6 0 = q11EdgeS001G006082F04AtanH6 := by
  have hBridge1 : q11EdgeS001G006082F04AtanDown = N3.frac (6498791087) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6498791087 : Int) * (6498791087 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (42234285592470641569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G006082F04AtanDown * q11EdgeS001G006082F04AtanDown) = N3.frac (42234285592470641569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082F04AtanDown ^ 2) = (q11EdgeS001G006082F04AtanDown * q11EdgeS001G006082F04AtanDown) := pow_two q11EdgeS001G006082F04AtanDown
  have hBridge8 : (q11EdgeS001G006082F04AtanDown ^ 2) = N3.frac (42234285592470641569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082F04AtanDown ^ 2)) = N3.frac (-42234285592470641569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (42234285592470641569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G006082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G006082F04AtanH5_exact : hsum (-q11EdgeS001G006082F04AtanDown ^ 2) 5 1 = q11EdgeS001G006082F04AtanH5 := by
  have hBridge1 : q11EdgeS001G006082F04AtanDown = N3.frac (6498791087) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6498791087 : Int) * (6498791087 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (42234285592470641569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G006082F04AtanDown * q11EdgeS001G006082F04AtanDown) = N3.frac (42234285592470641569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082F04AtanDown ^ 2) = (q11EdgeS001G006082F04AtanDown * q11EdgeS001G006082F04AtanDown) := pow_two q11EdgeS001G006082F04AtanDown
  have hBridge8 : (q11EdgeS001G006082F04AtanDown ^ 2) = N3.frac (42234285592470641569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082F04AtanDown ^ 2)) = N3.frac (-42234285592470641569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (42234285592470641569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-42234285592470641569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G006082F04AtanDown ^ 2)) * q11EdgeS001G006082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G006082F04AtanDown ^ 2)) * q11EdgeS001G006082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G006082F04AtanDown ^ 2)) * q11EdgeS001G006082F04AtanH6)) = q11EdgeS001G006082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082F04AtanDown ^ 2) 5 0 q11EdgeS001G006082F04AtanH6 q11EdgeS001G006082F04AtanH5 q11EdgeS001G006082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_406152e527683acd : q11EdgeS001G006082F04AtanH4 = N3.frac (3324165895369897994667863) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G006082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082F04AtanH4_exact : hsum (-q11EdgeS001G006082F04AtanDown ^ 2) 4 2 = q11EdgeS001G006082F04AtanH4 := by
  have hBridge1 : q11EdgeS001G006082F04AtanDown = N3.frac (6498791087) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6498791087 : Int) * (6498791087 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (42234285592470641569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G006082F04AtanDown * q11EdgeS001G006082F04AtanDown) = N3.frac (42234285592470641569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082F04AtanDown ^ 2) = (q11EdgeS001G006082F04AtanDown * q11EdgeS001G006082F04AtanDown) := pow_two q11EdgeS001G006082F04AtanDown
  have hBridge8 : (q11EdgeS001G006082F04AtanDown ^ 2) = N3.frac (42234285592470641569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082F04AtanDown ^ 2)) = N3.frac (-42234285592470641569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (42234285592470641569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082F04AtanH4 = N3.frac (3324165895369897994667863) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_406152e527683acd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-42234285592470641569 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-42234285592470641569 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G006082F04AtanDown ^ 2)) * q11EdgeS001G006082F04AtanH5) = N3.frac (-42234285592470641569) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-42234285592470641569 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324165895369897994667863 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G006082F04AtanDown ^ 2)) * q11EdgeS001G006082F04AtanH5)) = N3.frac (3324165895369897994667863) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324165895369897994667863 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324165895369897994667863 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G006082F04AtanDown ^ 2)) * q11EdgeS001G006082F04AtanH5)) = q11EdgeS001G006082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082F04AtanDown ^ 2) 4 1 q11EdgeS001G006082F04AtanH5 q11EdgeS001G006082F04AtanH4 q11EdgeS001G006082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6c7d2a4d4cb533c5 : q11EdgeS001G006082F04AtanH3 = N3.frac (9042058624582489184314024635847723811792349230335) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G006082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082F04AtanH3_exact : hsum (-q11EdgeS001G006082F04AtanDown ^ 2) 3 3 = q11EdgeS001G006082F04AtanH3 := by
  have hBridge1 : q11EdgeS001G006082F04AtanDown = N3.frac (6498791087) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6498791087 : Int) * (6498791087 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (42234285592470641569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G006082F04AtanDown * q11EdgeS001G006082F04AtanDown) = N3.frac (42234285592470641569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082F04AtanDown ^ 2) = (q11EdgeS001G006082F04AtanDown * q11EdgeS001G006082F04AtanDown) := pow_two q11EdgeS001G006082F04AtanDown
  have hBridge8 : (q11EdgeS001G006082F04AtanDown ^ 2) = N3.frac (42234285592470641569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082F04AtanDown ^ 2)) = N3.frac (-42234285592470641569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (42234285592470641569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082F04AtanH3 = N3.frac (9042058624582489184314024635847723811792349230335) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6c7d2a4d4cb533c5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082F04AtanH4 = N3.frac (3324165895369897994667863) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_406152e527683acd
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-42234285592470641569 : Int) * (3324165895369897994667863 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-140393771781803153039323797753910332676197047 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G006082F04AtanDown ^ 2)) * q11EdgeS001G006082F04AtanH4) = N3.frac (-140393771781803153039323797753910332676197047) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-140393771781803153039323797753910332676197047 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9042058624582489184314024635847723811792349230335 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G006082F04AtanDown ^ 2)) * q11EdgeS001G006082F04AtanH4)) = N3.frac (9042058624582489184314024635847723811792349230335) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9042058624582489184314024635847723811792349230335 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9042058624582489184314024635847723811792349230335 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G006082F04AtanDown ^ 2)) * q11EdgeS001G006082F04AtanH4)) = q11EdgeS001G006082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082F04AtanDown ^ 2) 3 2 q11EdgeS001G006082F04AtanH4 q11EdgeS001G006082F04AtanH3 q11EdgeS001G006082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_fc249c38803c31fe : q11EdgeS001G006082F04AtanH2 = N3.frac (19129731448871970423125990084593109815938305586050439378951630744337670437) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G006082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082F04AtanH2_exact : hsum (-q11EdgeS001G006082F04AtanDown ^ 2) 2 4 = q11EdgeS001G006082F04AtanH2 := by
  have hBridge1 : q11EdgeS001G006082F04AtanDown = N3.frac (6498791087) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6498791087 : Int) * (6498791087 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (42234285592470641569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G006082F04AtanDown * q11EdgeS001G006082F04AtanDown) = N3.frac (42234285592470641569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082F04AtanDown ^ 2) = (q11EdgeS001G006082F04AtanDown * q11EdgeS001G006082F04AtanDown) := pow_two q11EdgeS001G006082F04AtanDown
  have hBridge8 : (q11EdgeS001G006082F04AtanDown ^ 2) = N3.frac (42234285592470641569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082F04AtanDown ^ 2)) = N3.frac (-42234285592470641569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (42234285592470641569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082F04AtanH2 = N3.frac (19129731448871970423125990084593109815938305586050439378951630744337670437) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_fc249c38803c31fe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082F04AtanH3 = N3.frac (9042058624582489184314024635847723811792349230335) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6c7d2a4d4cb533c5
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-42234285592470641569 : Int) * (9042058624582489184314024635847723811792349230335 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-381884886294479128630633127760947651233696961174430391777280806795615 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G006082F04AtanDown ^ 2)) * q11EdgeS001G006082F04AtanH3) = N3.frac (-381884886294479128630633127760947651233696961174430391777280806795615) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-381884886294479128630633127760947651233696961174430391777280806795615 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19129731448871970423125990084593109815938305586050439378951630744337670437 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G006082F04AtanDown ^ 2)) * q11EdgeS001G006082F04AtanH3)) = N3.frac (19129731448871970423125990084593109815938305586050439378951630744337670437) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19129731448871970423125990084593109815938305586050439378951630744337670437 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19129731448871970423125990084593109815938305586050439378951630744337670437 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G006082F04AtanDown ^ 2)) * q11EdgeS001G006082F04AtanH3)) = q11EdgeS001G006082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082F04AtanDown ^ 2) 2 3 q11EdgeS001G006082F04AtanH3 q11EdgeS001G006082F04AtanH2 q11EdgeS001G006082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_614a38a4b5e9846f : q11EdgeS001G006082F04AtanH1 = N3.frac (9636164829179974609813746612488088427306230945930800303716108182511942469533185499386126703575227) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G006082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082F04AtanH1_exact : hsum (-q11EdgeS001G006082F04AtanDown ^ 2) 1 5 = q11EdgeS001G006082F04AtanH1 := by
  have hBridge1 : q11EdgeS001G006082F04AtanDown = N3.frac (6498791087) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6498791087 : Int) * (6498791087 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (42234285592470641569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G006082F04AtanDown * q11EdgeS001G006082F04AtanDown) = N3.frac (42234285592470641569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082F04AtanDown ^ 2) = (q11EdgeS001G006082F04AtanDown * q11EdgeS001G006082F04AtanDown) := pow_two q11EdgeS001G006082F04AtanDown
  have hBridge8 : (q11EdgeS001G006082F04AtanDown ^ 2) = N3.frac (42234285592470641569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082F04AtanDown ^ 2)) = N3.frac (-42234285592470641569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (42234285592470641569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082F04AtanH1 = N3.frac (9636164829179974609813746612488088427306230945930800303716108182511942469533185499386126703575227) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_614a38a4b5e9846f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082F04AtanH2 = N3.frac (19129731448871970423125990084593109815938305586050439378951630744337670437) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_fc249c38803c31fe
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-42234285592470641569 : Int) * (19129731448871970423125990084593109815938305586050439378951630744337670437 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-807930541318925991917725894070527248939848295504185693395946529712933891188857162784274595653 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G006082F04AtanDown ^ 2)) * q11EdgeS001G006082F04AtanH2) = N3.frac (-807930541318925991917725894070527248939848295504185693395946529712933891188857162784274595653) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-807930541318925991917725894070527248939848295504185693395946529712933891188857162784274595653 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9636164829179974609813746612488088427306230945930800303716108182511942469533185499386126703575227 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G006082F04AtanDown ^ 2)) * q11EdgeS001G006082F04AtanH2)) = N3.frac (9636164829179974609813746612488088427306230945930800303716108182511942469533185499386126703575227) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9636164829179974609813746612488088427306230945930800303716108182511942469533185499386126703575227 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9636164829179974609813746612488088427306230945930800303716108182511942469533185499386126703575227 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G006082F04AtanDown ^ 2)) * q11EdgeS001G006082F04AtanH2)) = q11EdgeS001G006082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082F04AtanDown ^ 2) 1 4 q11EdgeS001G006082F04AtanH2 q11EdgeS001G006082F04AtanH1 q11EdgeS001G006082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9e439cd0409a6267 : q11EdgeS001G006082F04AtanH0 = N3.frac (8737381917575028001992427402187254710029642509300474665206941409647639915983326895712959999034276399705494990303694704997) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G006082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082F04AtanH0_exact : hsum (-q11EdgeS001G006082F04AtanDown ^ 2) 0 6 = q11EdgeS001G006082F04AtanH0 := by
  have hBridge1 : q11EdgeS001G006082F04AtanDown = N3.frac (6498791087) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6498791087 : Int) * (6498791087 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (42234285592470641569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G006082F04AtanDown * q11EdgeS001G006082F04AtanDown) = N3.frac (42234285592470641569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082F04AtanDown ^ 2) = (q11EdgeS001G006082F04AtanDown * q11EdgeS001G006082F04AtanDown) := pow_two q11EdgeS001G006082F04AtanDown
  have hBridge8 : (q11EdgeS001G006082F04AtanDown ^ 2) = N3.frac (42234285592470641569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082F04AtanDown ^ 2)) = N3.frac (-42234285592470641569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (42234285592470641569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082F04AtanH0 = N3.frac (8737381917575028001992427402187254710029642509300474665206941409647639915983326895712959999034276399705494990303694704997) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9e439cd0409a6267
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082F04AtanH1 = N3.frac (9636164829179974609813746612488088427306230945930800303716108182511942469533185499386126703575227) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_614a38a4b5e9846f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-42234285592470641569 : Int) * (9636164829179974609813746612488088427306230945930800303716108182511942469533185499386126703575227 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-406976537411708122572530420593087384840471317942787877272135677891344063894529474267685649002492799782832826744811163 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G006082F04AtanDown ^ 2)) * q11EdgeS001G006082F04AtanH1) = N3.frac (-406976537411708122572530420593087384840471317942787877272135677891344063894529474267685649002492799782832826744811163) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-406976537411708122572530420593087384840471317942787877272135677891344063894529474267685649002492799782832826744811163 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8737381917575028001992427402187254710029642509300474665206941409647639915983326895712959999034276399705494990303694704997 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G006082F04AtanDown ^ 2)) * q11EdgeS001G006082F04AtanH1)) = N3.frac (8737381917575028001992427402187254710029642509300474665206941409647639915983326895712959999034276399705494990303694704997) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8737381917575028001992427402187254710029642509300474665206941409647639915983326895712959999034276399705494990303694704997 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8737381917575028001992427402187254710029642509300474665206941409647639915983326895712959999034276399705494990303694704997 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G006082F04AtanDown ^ 2)) * q11EdgeS001G006082F04AtanH1)) = q11EdgeS001G006082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082F04AtanDown ^ 2) 0 5 q11EdgeS001G006082F04AtanH1 q11EdgeS001G006082F04AtanH0 q11EdgeS001G006082F04AtanH1_exact hBridge33
theorem q11EdgeS001G006082F04AtanP0_exact : (q11EdgeS001G006082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G006082F04AtanP0 := by
  have hBridge1 : q11EdgeS001G006082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G006082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6ee4871ce04b82e5 : q11EdgeS001G006082F04AtanP1 = N3.frac (42234285592470641569) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G006082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082F04AtanP1_exact : (q11EdgeS001G006082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G006082F04AtanP1 := by
  have hBridge1 : q11EdgeS001G006082F04AtanP1 = N3.frac (42234285592470641569) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6ee4871ce04b82e5
  have hBridge2 : q11EdgeS001G006082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G006082F04AtanDown = N3.frac (6498791087) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6498791087 : Int) * (6498791087 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (42234285592470641569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G006082F04AtanDown * q11EdgeS001G006082F04AtanDown) = N3.frac (42234285592470641569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082F04AtanDown ^ 2) = (q11EdgeS001G006082F04AtanDown * q11EdgeS001G006082F04AtanDown) := pow_two q11EdgeS001G006082F04AtanDown
  have hBridge10 : (q11EdgeS001G006082F04AtanDown ^ 2) = N3.frac (42234285592470641569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (42234285592470641569 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (42234285592470641569 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082F04AtanP0 * (q11EdgeS001G006082F04AtanDown ^ 2)) = N3.frac (42234285592470641569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (42234285592470641569 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (42234285592470641569 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082F04AtanP0 * (q11EdgeS001G006082F04AtanDown ^ 2)) = q11EdgeS001G006082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082F04AtanDown ^ 2) 0 q11EdgeS001G006082F04AtanP0 q11EdgeS001G006082F04AtanP1 q11EdgeS001G006082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9a0ef58204329887 : q11EdgeS001G006082F04AtanP2 = N3.frac (1783734879506373211337447451182470781761) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G006082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082F04AtanP2_exact : (q11EdgeS001G006082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G006082F04AtanP2 := by
  have hBridge1 : q11EdgeS001G006082F04AtanP2 = N3.frac (1783734879506373211337447451182470781761) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9a0ef58204329887
  have hBridge2 : q11EdgeS001G006082F04AtanP1 = N3.frac (42234285592470641569) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6ee4871ce04b82e5
  have hBridge3 : q11EdgeS001G006082F04AtanDown = N3.frac (6498791087) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6498791087 : Int) * (6498791087 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (42234285592470641569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G006082F04AtanDown * q11EdgeS001G006082F04AtanDown) = N3.frac (42234285592470641569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082F04AtanDown ^ 2) = (q11EdgeS001G006082F04AtanDown * q11EdgeS001G006082F04AtanDown) := pow_two q11EdgeS001G006082F04AtanDown
  have hBridge10 : (q11EdgeS001G006082F04AtanDown ^ 2) = N3.frac (42234285592470641569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (42234285592470641569 : Int) * (42234285592470641569 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1783734879506373211337447451182470781761 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082F04AtanP1 * (q11EdgeS001G006082F04AtanDown ^ 2)) = N3.frac (1783734879506373211337447451182470781761) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1783734879506373211337447451182470781761 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1783734879506373211337447451182470781761 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082F04AtanP1 * (q11EdgeS001G006082F04AtanDown ^ 2)) = q11EdgeS001G006082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082F04AtanDown ^ 2) 1 q11EdgeS001G006082F04AtanP1 q11EdgeS001G006082F04AtanP2 q11EdgeS001G006082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_10c72e0cd3cc0af4 : q11EdgeS001G006082F04AtanP3 = N3.frac (75334768322323373974134833371216373957969147641536653623009) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G006082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082F04AtanP3_exact : (q11EdgeS001G006082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G006082F04AtanP3 := by
  have hBridge1 : q11EdgeS001G006082F04AtanP3 = N3.frac (75334768322323373974134833371216373957969147641536653623009) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_10c72e0cd3cc0af4
  have hBridge2 : q11EdgeS001G006082F04AtanP2 = N3.frac (1783734879506373211337447451182470781761) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9a0ef58204329887
  have hBridge3 : q11EdgeS001G006082F04AtanDown = N3.frac (6498791087) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6498791087 : Int) * (6498791087 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (42234285592470641569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G006082F04AtanDown * q11EdgeS001G006082F04AtanDown) = N3.frac (42234285592470641569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082F04AtanDown ^ 2) = (q11EdgeS001G006082F04AtanDown * q11EdgeS001G006082F04AtanDown) := pow_two q11EdgeS001G006082F04AtanDown
  have hBridge10 : (q11EdgeS001G006082F04AtanDown ^ 2) = N3.frac (42234285592470641569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1783734879506373211337447451182470781761 : Int) * (42234285592470641569 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (75334768322323373974134833371216373957969147641536653623009 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082F04AtanP2 * (q11EdgeS001G006082F04AtanDown ^ 2)) = N3.frac (75334768322323373974134833371216373957969147641536653623009) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (75334768322323373974134833371216373957969147641536653623009 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (75334768322323373974134833371216373957969147641536653623009 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082F04AtanP2 * (q11EdgeS001G006082F04AtanDown ^ 2)) = q11EdgeS001G006082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082F04AtanDown ^ 2) 2 q11EdgeS001G006082F04AtanP2 q11EdgeS001G006082F04AtanP3 q11EdgeS001G006082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_24d279bb3c37fbec : q11EdgeS001G006082F04AtanP4 = N3.frac (3181710120367615758964100344167845073562923219495541610549749068618470490261121) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G006082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082F04AtanP4_exact : (q11EdgeS001G006082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G006082F04AtanP4 := by
  have hBridge1 : q11EdgeS001G006082F04AtanP4 = N3.frac (3181710120367615758964100344167845073562923219495541610549749068618470490261121) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_24d279bb3c37fbec
  have hBridge2 : q11EdgeS001G006082F04AtanP3 = N3.frac (75334768322323373974134833371216373957969147641536653623009) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_10c72e0cd3cc0af4
  have hBridge3 : q11EdgeS001G006082F04AtanDown = N3.frac (6498791087) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6498791087 : Int) * (6498791087 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (42234285592470641569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G006082F04AtanDown * q11EdgeS001G006082F04AtanDown) = N3.frac (42234285592470641569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082F04AtanDown ^ 2) = (q11EdgeS001G006082F04AtanDown * q11EdgeS001G006082F04AtanDown) := pow_two q11EdgeS001G006082F04AtanDown
  have hBridge10 : (q11EdgeS001G006082F04AtanDown ^ 2) = N3.frac (42234285592470641569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (75334768322323373974134833371216373957969147641536653623009 : Int) * (42234285592470641569 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (3181710120367615758964100344167845073562923219495541610549749068618470490261121 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082F04AtanP3 * (q11EdgeS001G006082F04AtanDown ^ 2)) = N3.frac (3181710120367615758964100344167845073562923219495541610549749068618470490261121) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3181710120367615758964100344167845073562923219495541610549749068618470490261121 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (3181710120367615758964100344167845073562923219495541610549749068618470490261121 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082F04AtanP3 * (q11EdgeS001G006082F04AtanDown ^ 2)) = q11EdgeS001G006082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082F04AtanDown ^ 2) 3 q11EdgeS001G006082F04AtanP3 q11EdgeS001G006082F04AtanP4 q11EdgeS001G006082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e0b17e4e67f9f51b : q11EdgeS001G006082F04AtanP5 = N3.frac (134377253896060025035362641548518250420719342839313381154927655380062408426123324581985325207138849) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G006082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082F04AtanP5_exact : (q11EdgeS001G006082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G006082F04AtanP5 := by
  have hBridge1 : q11EdgeS001G006082F04AtanP5 = N3.frac (134377253896060025035362641548518250420719342839313381154927655380062408426123324581985325207138849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e0b17e4e67f9f51b
  have hBridge2 : q11EdgeS001G006082F04AtanP4 = N3.frac (3181710120367615758964100344167845073562923219495541610549749068618470490261121) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_24d279bb3c37fbec
  have hBridge3 : q11EdgeS001G006082F04AtanDown = N3.frac (6498791087) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6498791087 : Int) * (6498791087 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (42234285592470641569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G006082F04AtanDown * q11EdgeS001G006082F04AtanDown) = N3.frac (42234285592470641569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082F04AtanDown ^ 2) = (q11EdgeS001G006082F04AtanDown * q11EdgeS001G006082F04AtanDown) := pow_two q11EdgeS001G006082F04AtanDown
  have hBridge10 : (q11EdgeS001G006082F04AtanDown ^ 2) = N3.frac (42234285592470641569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3181710120367615758964100344167845073562923219495541610549749068618470490261121 : Int) * (42234285592470641569 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (134377253896060025035362641548518250420719342839313381154927655380062408426123324581985325207138849 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082F04AtanP4 * (q11EdgeS001G006082F04AtanDown ^ 2)) = N3.frac (134377253896060025035362641548518250420719342839313381154927655380062408426123324581985325207138849) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (134377253896060025035362641548518250420719342839313381154927655380062408426123324581985325207138849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (134377253896060025035362641548518250420719342839313381154927655380062408426123324581985325207138849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082F04AtanP4 * (q11EdgeS001G006082F04AtanDown ^ 2)) = q11EdgeS001G006082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082F04AtanDown ^ 2) 4 q11EdgeS001G006082F04AtanP4 q11EdgeS001G006082F04AtanP5 q11EdgeS001G006082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f2d85cecefc65dde : q11EdgeS001G006082F04AtanP6 = N3.frac (5675327318178137302529728755548467266795214098557263766506908760009961244061803587027671745220060548454626685894214081) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G006082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082F04AtanP6_exact : (q11EdgeS001G006082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G006082F04AtanP6 := by
  have hBridge1 : q11EdgeS001G006082F04AtanP6 = N3.frac (5675327318178137302529728755548467266795214098557263766506908760009961244061803587027671745220060548454626685894214081) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f2d85cecefc65dde
  have hBridge2 : q11EdgeS001G006082F04AtanP5 = N3.frac (134377253896060025035362641548518250420719342839313381154927655380062408426123324581985325207138849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e0b17e4e67f9f51b
  have hBridge3 : q11EdgeS001G006082F04AtanDown = N3.frac (6498791087) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6498791087 : Int) * (6498791087 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (42234285592470641569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G006082F04AtanDown * q11EdgeS001G006082F04AtanDown) = N3.frac (42234285592470641569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082F04AtanDown ^ 2) = (q11EdgeS001G006082F04AtanDown * q11EdgeS001G006082F04AtanDown) := pow_two q11EdgeS001G006082F04AtanDown
  have hBridge10 : (q11EdgeS001G006082F04AtanDown ^ 2) = N3.frac (42234285592470641569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (134377253896060025035362641548518250420719342839313381154927655380062408426123324581985325207138849 : Int) * (42234285592470641569 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (5675327318178137302529728755548467266795214098557263766506908760009961244061803587027671745220060548454626685894214081 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082F04AtanP5 * (q11EdgeS001G006082F04AtanDown ^ 2)) = N3.frac (5675327318178137302529728755548467266795214098557263766506908760009961244061803587027671745220060548454626685894214081) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5675327318178137302529728755548467266795214098557263766506908760009961244061803587027671745220060548454626685894214081 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (5675327318178137302529728755548467266795214098557263766506908760009961244061803587027671745220060548454626685894214081 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082F04AtanP5 * (q11EdgeS001G006082F04AtanDown ^ 2)) = q11EdgeS001G006082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082F04AtanDown ^ 2) 5 q11EdgeS001G006082F04AtanP5 q11EdgeS001G006082F04AtanP6 q11EdgeS001G006082F04AtanP5_exact hBridge19
def q11EdgeS001G006082F04AtanSeries : QI := ⟨((223098633261955435722668904205113653475961262728275582628949986742070959629190117746400083853854732195923533265419701856442413367561238271108316047506947353 : Rat) / (45045 * 2 ^ 507)), ((223098633279120860948375198628685159580121222563555351558315924535793120493409935541000914577101819881449317956433266217139859894593885848015961018146734823 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G006082F04AtanShifted : QI := ⟨((223098633261955435722668904205113653475961262728275582628949986742070959629190117746400083853854732195923533265419701856442413367561238271108316047506947353 : Rat) / (45045 * 2 ^ 507)), ((223098633279120860948375198628685159580121222563555351558315924535793120493409935541000914577101819881449317956433266217139859894593885848015961018146734823 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G006082F04AtanPositive : QI := ⟨((561207938750273040951099865818768021875182204804788792467842969009497772919902957530937475175452308464460316072861074345168181150319351125203645078935249208081449456351221 : Rat) / (859165191650390625 * 2 ^ 507)), ((561207938750600445456258752109899762461394290585260274923454943115536600187879255443290431045375674429222900788297219939314317025380562736989880266773799933813409704462347 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS001G006082F04AtanValue : QI := ⟨((1714111849387 : Rat) / 1099511627776), ((1714111849389 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_ab707ea26e664d5b : q11EdgeS001G006082F04AtanSeries.lo = N3.frac (223098633261955435722668904205113653475961262728275582628949986742070959629190117746400083853854732195923533265419701856442413367561238271108316047506947353) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G006082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c4f4dbc463c9d84c : q11EdgeS001G006082F04AtanSeries.hi = N3.frac (223098633279120860948375198628685159580121222563555351558315924535793120493409935541000914577101819881449317956433266217139859894593885848015961018146734823) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G006082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082F04AtanSeries_exact : atser q11EdgeS001G006082F04AtanRatio = q11EdgeS001G006082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G006082F04AtanRatio q11EdgeS001G006082F04AtanDown q11EdgeS001G006082F04AtanUp q11EdgeS001G006082F04AtanH0 q11EdgeS001G006082F04AtanP6 q11EdgeS001G006082F04AtanSeries
    q11EdgeS001G006082F04AtanDown_exact q11EdgeS001G006082F04AtanUp_exact q11EdgeS001G006082F04AtanH0_exact q11EdgeS001G006082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082F04AtanDown = N3.frac (6498791087) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G006082F04AtanUp = N3.frac (12997582175) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G006082F04AtanH0 = N3.frac (8737381917575028001992427402187254710029642509300474665206941409647639915983326895712959999034276399705494990303694704997) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9e439cd0409a6267
  have hBridge7 : q11EdgeS001G006082F04AtanP6 = N3.frac (5675327318178137302529728755548467266795214098557263766506908760009961244061803587027671745220060548454626685894214081) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f2d85cecefc65dde
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (6498791087 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6498791087 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G006082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (6498791087 : Int) * (8737381917575028001992427402187254710029642509300474665206941409647639915983326895712959999034276399705494990303694704997 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (56782419729651560633123805442829095214539410245238239359116179843549298096577873670466762952111484073900520267908802572003597961739 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G006082F04AtanDown * q11EdgeS001G006082F04AtanH0) = N3.frac (56782419729651560633123805442829095214539410245238239359116179843549298096577873670466762952111484073900520267908802572003597961739) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (6498791087 : Int) * (5675327318178137302529728755548467266795214098557263766506908760009961244061803587027671745220060548454626685894214081 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (36882766591183691779942423789085980869959988437960685324883147773474958164124280828520061960197864345897259530201667094472696047 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G006082F04AtanDown * q11EdgeS001G006082F04AtanP6) = N3.frac (36882766591183691779942423789085980869959988437960685324883147773474958164124280828520061960197864345897259530201667094472696047) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (36882766591183691779942423789085980869959988437960685324883147773474958164124280828520061960197864345897259530201667094472696047 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (36882766591183691779942423789085980869959988437960685324883147773474958164124280828520061960197864345897259530201667094472696047 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G006082F04AtanDown * q11EdgeS001G006082F04AtanP6) / (13 : Rat)) = N3.frac (36882766591183691779942423789085980869959988437960685324883147773474958164124280828520061960197864345897259530201667094472696047) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((56782419729651560633123805442829095214539410245238239359116179843549298096577873670466762952111484073900520267908802572003597961739 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (36882766591183691779942423789085980869959988437960685324883147773474958164124280828520061960197864345897259530201667094472696047 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (223098633261955435722668904205113653475961262728275582628949986742070959629190117746400083853854732195923533265419701856442413367561238271108316047506947353 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G006082F04AtanDown * q11EdgeS001G006082F04AtanH0) - ((q11EdgeS001G006082F04AtanDown * q11EdgeS001G006082F04AtanP6) / (13 : Rat))) = N3.frac (223098633261955435722668904205113653475961262728275582628949986742070959629190117746400083853854732195923533265419701856442413367561238271108316047506947353) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((56782419729651560633123805442829095214539410245238239359116179843549298096577873670466762952111484073900520267908802572003597961739 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (36882766591183691779942423789085980869959988437960685324883147773474958164124280828520061960197864345897259530201667094472696047 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (223098633261955435722669159802686130378945297729272440994797415564790834696739419186614154035314809577189674909449086027642330435569782568661280743290553063 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G006082F04AtanDown * q11EdgeS001G006082F04AtanH0) + ((q11EdgeS001G006082F04AtanDown * q11EdgeS001G006082F04AtanP6) / (13 : Rat))) = N3.frac (223098633261955435722669159802686130378945297729272440994797415564790834696739419186614154035314809577189674909449086027642330435569782568661280743290553063) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((12997582175 : Int) * 549755813888 - (6498791087 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G006082F04AtanUp - q11EdgeS001G006082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((223098633261955435722669159802686130378945297729272440994797415564790834696739419186614154035314809577189674909449086027642330435569782568661280743290553063 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (223098633279120860948375198628685159580121222563555351558315924535793120493409935541000914577101819881449317956433266217139859894593885848015961018146734823 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G006082F04AtanDown * q11EdgeS001G006082F04AtanH0) + ((q11EdgeS001G006082F04AtanDown * q11EdgeS001G006082F04AtanP6) / (13 : Rat))) + (q11EdgeS001G006082F04AtanUp - q11EdgeS001G006082F04AtanDown)) = N3.frac (223098633279120860948375198628685159580121222563555351558315924535793120493409935541000914577101819881449317956433266217139859894593885848015961018146734823) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G006082F04AtanSeries.lo = N3.frac (223098633261955435722668904205113653475961262728275582628949986742070959629190117746400083853854732195923533265419701856442413367561238271108316047506947353) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ab707ea26e664d5b
  have hBridge52 : q11EdgeS001G006082F04AtanSeries.hi = N3.frac (223098633279120860948375198628685159580121222563555351558315924535793120493409935541000914577101819881449317956433266217139859894593885848015961018146734823) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c4f4dbc463c9d84c
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (223098633261955435722668904205113653475961262728275582628949986742070959629190117746400083853854732195923533265419701856442413367561238271108316047506947353 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (223098633261955435722668904205113653475961262728275582628949986742070959629190117746400083853854732195923533265419701856442413367561238271108316047506947353 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G006082F04AtanDown * q11EdgeS001G006082F04AtanH0) - ((q11EdgeS001G006082F04AtanDown * q11EdgeS001G006082F04AtanP6) / (13 : Rat))) = q11EdgeS001G006082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (223098633279120860948375198628685159580121222563555351558315924535793120493409935541000914577101819881449317956433266217139859894593885848015961018146734823 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (223098633279120860948375198628685159580121222563555351558315924535793120493409935541000914577101819881449317956433266217139859894593885848015961018146734823 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G006082F04AtanDown * q11EdgeS001G006082F04AtanH0) + ((q11EdgeS001G006082F04AtanDown * q11EdgeS001G006082F04AtanP6) / (13 : Rat))) + (q11EdgeS001G006082F04AtanUp - q11EdgeS001G006082F04AtanDown)) = q11EdgeS001G006082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_622370aea4f6b255 : q11EdgeS001G006082F04AtanShifted.lo = N3.frac (223098633261955435722668904205113653475961262728275582628949986742070959629190117746400083853854732195923533265419701856442413367561238271108316047506947353) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G006082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ea78b6325812d852 : q11EdgeS001G006082F04AtanShifted.hi = N3.frac (223098633279120860948375198628685159580121222563555351558315924535793120493409935541000914577101819881449317956433266217139859894593885848015961018146734823) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G006082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082F04AtanShifted_exact : atanS q11EdgeS001G006082F04AtanReduced = q11EdgeS001G006082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G006082F04AtanReduced q11EdgeS001G006082F04AtanRatio q11EdgeS001G006082F04AtanIndex q11EdgeS001G006082F04AtanSeries q11EdgeS001G006082F04AtanShifted
    q11EdgeS001G006082F04AtanIndex_exact q11EdgeS001G006082F04AtanRatio_exact q11EdgeS001G006082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082F04AtanSeries.lo = N3.frac (223098633261955435722668904205113653475961262728275582628949986742070959629190117746400083853854732195923533265419701856442413367561238271108316047506947353) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ab707ea26e664d5b
  have hBridge5 : q11EdgeS001G006082F04AtanSeries.hi = N3.frac (223098633279120860948375198628685159580121222563555351558315924535793120493409935541000914577101819881449317956433266217139859894593885848015961018146734823) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c4f4dbc463c9d84c
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (223098633261955435722668904205113653475961262728275582628949986742070959629190117746400083853854732195923533265419701856442413367561238271108316047506947353 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (223098633261955435722668904205113653475961262728275582628949986742070959629190117746400083853854732195923533265419701856442413367561238271108316047506947353 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G006082F04AtanSeries.lo) = N3.frac (223098633261955435722668904205113653475961262728275582628949986742070959629190117746400083853854732195923533265419701856442413367561238271108316047506947353) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (223098633279120860948375198628685159580121222563555351558315924535793120493409935541000914577101819881449317956433266217139859894593885848015961018146734823 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (223098633279120860948375198628685159580121222563555351558315924535793120493409935541000914577101819881449317956433266217139859894593885848015961018146734823 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G006082F04AtanSeries.hi) = N3.frac (223098633279120860948375198628685159580121222563555351558315924535793120493409935541000914577101819881449317956433266217139859894593885848015961018146734823) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G006082F04AtanShifted.lo = N3.frac (223098633261955435722668904205113653475961262728275582628949986742070959629190117746400083853854732195923533265419701856442413367561238271108316047506947353) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_622370aea4f6b255
  have hBridge17 : q11EdgeS001G006082F04AtanShifted.hi = N3.frac (223098633279120860948375198628685159580121222563555351558315924535793120493409935541000914577101819881449317956433266217139859894593885848015961018146734823) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ea78b6325812d852
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (223098633261955435722668904205113653475961262728275582628949986742070959629190117746400083853854732195923533265419701856442413367561238271108316047506947353 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (223098633261955435722668904205113653475961262728275582628949986742070959629190117746400083853854732195923533265419701856442413367561238271108316047506947353 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G006082F04AtanSeries.lo) = q11EdgeS001G006082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (223098633279120860948375198628685159580121222563555351558315924535793120493409935541000914577101819881449317956433266217139859894593885848015961018146734823 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (223098633279120860948375198628685159580121222563555351558315924535793120493409935541000914577101819881449317956433266217139859894593885848015961018146734823 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G006082F04AtanSeries.hi) = q11EdgeS001G006082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G006082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_44859ab603829713 : q11EdgeS001G006082F04AtanPositive.lo = N3.frac (561207938750273040951099865818768021875182204804788792467842969009497772919902957530937475175452308464460316072861074345168181150319351125203645078935249208081449456351221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G006082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_47cdf5943a4f5740 : q11EdgeS001G006082F04AtanPositive.hi = N3.frac (561207938750600445456258752109899762461394290585260274923454943115536600187879255443290431045375674429222900788297219939314317025380562736989880266773799933813409704462347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G006082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082F04AtanPositive_exact : atanP q11EdgeS001G006082F04AtanMagnitude = q11EdgeS001G006082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G006082F04AtanMagnitude q11EdgeS001G006082F04AtanReduced q11EdgeS001G006082F04AtanShifted q11EdgeS001G006082F04AtanPositive
    q11EdgeS001G006082F04AtanReduced_exact q11EdgeS001G006082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082F04AtanMagnitude = N3.frac (34559688118155909472261) (408538095350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (408538095350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408538095349999999999 rfl
  have hInt7 : (1 : Int) * 408538095350000000000 < (34559688118155909472261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34151150022805909472260 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G006082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G006082F04AtanShifted.lo = N3.frac (223098633261955435722668904205113653475961262728275582628949986742070959629190117746400083853854732195923533265419701856442413367561238271108316047506947353) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_622370aea4f6b255
  have hBridge24 : q11EdgeS001G006082F04AtanShifted.hi = N3.frac (223098633279120860948375198628685159580121222563555351558315924535793120493409935541000914577101819881449317956433266217139859894593885848015961018146734823) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ea78b6325812d852
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (223098633279120860948375198628685159580121222563555351558315924535793120493409935541000914577101819881449317956433266217139859894593885848015961018146734823 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (561207938750273040951099865818768021875182204804788792467842969009497772919902957530937475175452308464460316072861074345168181150319351125203645078935249208081449456351221 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G006082F04AtanShifted.hi) = N3.frac (561207938750273040951099865818768021875182204804788792467842969009497772919902957530937475175452308464460316072861074345168181150319351125203645078935249208081449456351221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (223098633261955435722668904205113653475961262728275582628949986742070959629190117746400083853854732195923533265419701856442413367561238271108316047506947353 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (561207938750600445456258752109899762461394290585260274923454943115536600187879255443290431045375674429222900788297219939314317025380562736989880266773799933813409704462347 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G006082F04AtanShifted.lo) = N3.frac (561207938750600445456258752109899762461394290585260274923454943115536600187879255443290431045375674429222900788297219939314317025380562736989880266773799933813409704462347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G006082F04AtanPositive.lo = N3.frac (561207938750273040951099865818768021875182204804788792467842969009497772919902957530937475175452308464460316072861074345168181150319351125203645078935249208081449456351221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_44859ab603829713
  have hBridge46 : q11EdgeS001G006082F04AtanPositive.hi = N3.frac (561207938750600445456258752109899762461394290585260274923454943115536600187879255443290431045375674429222900788297219939314317025380562736989880266773799933813409704462347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_47cdf5943a4f5740
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (561207938750273040951099865818768021875182204804788792467842969009497772919902957530937475175452308464460316072861074345168181150319351125203645078935249208081449456351221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (561207938750273040951099865818768021875182204804788792467842969009497772919902957530937475175452308464460316072861074345168181150319351125203645078935249208081449456351221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G006082F04AtanShifted.hi) = q11EdgeS001G006082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (561207938750600445456258752109899762461394290585260274923454943115536600187879255443290431045375674429222900788297219939314317025380562736989880266773799933813409704462347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (561207938750600445456258752109899762461394290585260274923454943115536600187879255443290431045375674429222900788297219939314317025380562736989880266773799933813409704462347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G006082F04AtanShifted.lo) = q11EdgeS001G006082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G006082F04AtanValue_exact : atanI q11EdgeS001G006082F04AtanArgument = q11EdgeS001G006082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G006082F04AtanArgument q11EdgeS001G006082F04AtanMagnitude q11EdgeS001G006082F04AtanPositive q11EdgeS001G006082F04AtanValue
    q11EdgeS001G006082F04AtanMagnitude_exact q11EdgeS001G006082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082F04AtanArgument = N3.frac (34559688118155909472261) (408538095350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (408538095350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408538095349999999999 rfl
  have hInt7 : (0 : Int) * 408538095350000000000 ≤ (34559688118155909472261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34559688118155909472261 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G006082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G006082F04AtanPositive.lo = N3.frac (561207938750273040951099865818768021875182204804788792467842969009497772919902957530937475175452308464460316072861074345168181150319351125203645078935249208081449456351221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_44859ab603829713
  have hBridge10 : q11EdgeS001G006082F04AtanPositive.hi = N3.frac (561207938750600445456258752109899762461394290585260274923454943115536600187879255443290431045375674429222900788297219939314317025380562736989880266773799933813409704462347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_47cdf5943a4f5740
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1714111849387 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (561207938750273040951099865818768021875182204804788792467842969009497772919902957530937475175452308464460316072861074345168181150319351125203645078935249208081449456351221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 22546576987702493598042238888631667628040969489051637145883672290556164126841178488972151136571763335581859370955754908852041553179837075843974392147025742201263275114496 rfl
  have hInt13 : (561207938750273040951099865818768021875182204804788792467842969009497772919902957530937475175452308464460316072861074345168181150319351125203645078935249208081449456351221 : Int) * 1099511627776 < ((1714111849387 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 337438481441696213762172921984413263552619775051988044109670184340035503009507857948324971199415426017107815156695474091661120851872427401907938511328174257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS001G006082F04AtanPositive.lo) = N3.frac (1714111849387) 1099511627776 := root129_rdn_cert (1714111849387 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1714111849389 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (561207938750600445456258752109899762461394290585260274923454943115536600187879255443290431045375674429222900788297219939314317025380562736989880266773799933813409704462347 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 22546578966746641711378603221801634897723292465759271457843216530678771988001228836209261093650751833186380850253038717361822062003610929226089022965567210190240871350271 rfl
  have hInt17 : (561207938750600445456258752109899762461394290585260274923454943115536600187879255443290431045375674429222900788297219939314317025380562736989880266773799933813409704462347 : Int) * 1099511627776 ≤ (1714111849389 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 337438479462652065648836557651243296282937452075280409797710640099912895148347807601087861242336437519503293677398190283151340343048653548525823880509632789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS001G006082F04AtanPositive.hi) = N3.frac (1714111849389) 1099511627776 := root129_rup_cert (1714111849389 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G006082F04AtanValue.lo = N3.frac (1714111849387) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G006082F04AtanValue.hi = N3.frac (1714111849389) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1714111849387 : Int) * 1099511627776 = (1714111849387 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G006082F04AtanPositive.lo) = q11EdgeS001G006082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1714111849389 : Int) * 1099511627776 = (1714111849389 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G006082F04AtanPositive.hi) = q11EdgeS001G006082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G006082F04 : EV := ⟨⟨((7214205966531 : Rat) / 1099511627776), ((901775745845 : Rat) / 137438953472)⟩, ⟨((4248617619035 : Rat) / 2199023255552), ((4248617619101 : Rat) / 2199023255552)⟩, ⟨((1714111849387 : Rat) / 1099511627776), ((1714111849389 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G006082F04AtU_exact : edge q11EdgeS001G006082F04U q11EdgeS001G006082Y = q11EdgeS001G006082F04 := by
  refine q11Edge082_exact q11EdgeS001G006082F04U q11EdgeS001G006082Y q11EdgeS001G006082F04LogArgument q11EdgeS001G006082F04AtanArgument q11EdgeS001G006082F04LogValue q11EdgeS001G006082F04AtanValue q11EdgeS001G006082F04
    q11EdgeS001G006082F04LogArgument_exact q11EdgeS001G006082F04AtanArgument_exact q11EdgeS001G006082F04LogValue_exact q11EdgeS001G006082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082F04U = N3.frac (34559688118155909472261) (5006365377294567445000) := rfl
  have hBridge5 : q11EdgeS001G006082Y = N3.frac (81707619070000000) (1001273075458913489) := rfl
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
  have hInt17 : 0 < (5006365377294567445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5006365377294567444999 rfl
  have hInt18 : (0 : Int) * 5006365377294567445000 ≤ (34559688118155909472261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34559688118155909472261 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G006082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001273075458913489 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001273075458913488 rfl
  have hInt22 : (0 : Int) * 1001273075458913489 ≤ (81707619070000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 81707619070000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G006082F04LogValue.lo = N3.frac (4248617619035) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G006082F04LogValue.hi = N3.frac (4248617619101) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4248617619035 : Int) * (2199023255552 : Int) = (4248617619035 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082F04LogValue.lo) = N3.frac (4248617619035) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4248617619101 : Int) * (2199023255552 : Int) = (4248617619101 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082F04LogValue.hi) = N3.frac (4248617619101) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G006082F04AtanValue.lo = N3.frac (1714111849387) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G006082F04AtanValue.hi = N3.frac (1714111849389) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4248617619035 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2049594363483 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082F04LogValue.lo) - (1 : Rat)) = N3.frac (2049594363483) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11009113890461116484987534704640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34559688118155909472261 : Int) * (2049594363483 : Int) * (11009113890461116484987534704640000 : Int) = (70833341970702759370553754739845063 : Int) * 5006365377294567445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G006082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082F04LogValue.lo) - (1 : Rat))) = N3.frac (70833341970702759370553754739845063) (11009113890461116484987534704640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001273075458913489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8600870226922747253896511488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (81707619070000000 : Int) * (1714111849387 : Int) * (8600870226922747253896511488 : Int) = (1094187484633486007891328125 : Int) * 1001273075458913489 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G006082Y * q11EdgeS001G006082F04AtanValue.lo) = N3.frac (1094187484633486007891328125) (8600870226922747253896511488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11009113890461116484987534704640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8600870226922747253896511488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11009113890461116484987534704640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((70833341970702759370553754739845063 : Int) * 8600870226922747253896511488 + (1094187484633486007891328125 : Int) * 11009113890461116484987534704640000) * (11009113890461116484987534704640000 : Int) = (72233901951033621460654654739845063 : Int) * 11009113890461116484987534704640000 * 8600870226922747253896511488 := rfl
  have hBridge57 : ((q11EdgeS001G006082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082F04AtanValue.lo)) = N3.frac (72233901951033621460654654739845063) (11009113890461116484987534704640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4248617619101 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2049594363549 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082F04LogValue.hi) - (1 : Rat)) = N3.frac (2049594363549) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11009113890461116484987534704640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (34559688118155909472261 : Int) * (2049594363549 : Int) * (11009113890461116484987534704640000 : Int) = (70833341972983698786352044765014289 : Int) * 5006365377294567445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G006082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082F04LogValue.hi) - (1 : Rat))) = N3.frac (70833341972983698786352044765014289) (11009113890461116484987534704640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001273075458913489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8600870226922747253896511488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (81707619070000000 : Int) * (1714111849389 : Int) * (8600870226922747253896511488 : Int) = (1094187484634762689439296875 : Int) * 1001273075458913489 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G006082Y * q11EdgeS001G006082F04AtanValue.hi) = N3.frac (1094187484634762689439296875) (8600870226922747253896511488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11009113890461116484987534704640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8600870226922747253896511488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11009113890461116484987534704640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((70833341972983698786352044765014289 : Int) * 8600870226922747253896511488 + (1094187484634762689439296875 : Int) * 11009113890461116484987534704640000) * (11009113890461116484987534704640000 : Int) = (72233901953316195028834344765014289 : Int) * 11009113890461116484987534704640000 * 8600870226922747253896511488 := rfl
  have hBridge77 : ((q11EdgeS001G006082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082F04AtanValue.hi)) = N3.frac (72233901953316195028834344765014289) (11009113890461116484987534704640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11009113890461116484987534704640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7214205966531 : Int) * 11009113890461116484987534704640000 ≤ (72233901951033621460654654739845063 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9062865055731016224002214763429888 rfl
  have hInt80 : (72233901951033621460654654739845063 : Int) * 1099511627776 < ((7214205966531 : Int)+1) * 11009113890461116484987534704640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1946248834730100260985319941210111 rfl
  have hBridge81 : (rdn ((q11EdgeS001G006082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082F04AtanValue.lo))) = N3.frac (7214205966531) 1099511627776 := root129_rdn_cert (7214205966531 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11009113890461116484987534704640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7214205966760 : Int)-1) * 11009113890461116484987534704640000 < (72233901953316195028834344765014289 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8701077498319954483770391227531263 rfl
  have hInt84 : (72233901953316195028834344765014289 : Int) * 1099511627776 ≤ (7214205966760 : Int) * 11009113890461116484987534704640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2308036392141162001217143477108736 rfl
  have hBridge85 : (rup ((q11EdgeS001G006082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082F04AtanValue.hi))) = N3.frac (7214205966760) 1099511627776 := root129_rup_cert (7214205966760 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G006082F04.g.lo = N3.frac (7214205966531) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7214205966531 : Int) * 1099511627776 = (7214205966531 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G006082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082F04AtanValue.lo))) = q11EdgeS001G006082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G006082F04.g.hi = N3.frac (901775745845) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7214205966760 : Int) * 137438953472 = (901775745845 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G006082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082F04AtanValue.hi))) = q11EdgeS001G006082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G006082F04.l.lo = N3.frac (4248617619035) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4248617619035 : Int) * 2199023255552 = (4248617619035 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082F04LogValue.lo) = q11EdgeS001G006082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G006082F04.l.hi = N3.frac (4248617619101) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4248617619101 : Int) * 2199023255552 = (4248617619101 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082F04LogValue.hi) = q11EdgeS001G006082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G006082F04.a.lo = N3.frac (1714111849387) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1714111849387 : Int) * 1099511627776 = (1714111849387 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G006082F04AtanValue.lo = q11EdgeS001G006082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G006082F04.a.hi = N3.frac (1714111849389) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1714111849389 : Int) * 1099511627776 = (1714111849389 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G006082F04AtanValue.hi = q11EdgeS001G006082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G006082F04_exact : edge (q11EdgeS001G006082X + frequencyEdge 4) q11EdgeS001G006082Y = q11EdgeS001G006082F04 := by
  rw [q11EdgeS001G006082F04U_exact]
  exact q11EdgeS001G006082F04AtU_exact

end Li2Lean.P0.Q11Data
end
