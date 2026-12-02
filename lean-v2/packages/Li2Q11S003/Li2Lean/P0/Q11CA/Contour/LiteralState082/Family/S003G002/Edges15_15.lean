/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G002.Coordinates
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
def q11EdgeS003G002082E2U : Rat := ((1936531065120221338409 : Rat) / 5044400025523104205000)
def q11EdgeS003G002082E2LogArgument : Rat := ((4914343435404212745226765521378851298651281 : Rat) / 25445971617497494354832848259288682025000000)
def q11EdgeS003G002082E2AtanArgument : Rat := ((1936531065120221338409 : Rat) / 1078976769550000000000)
theorem q11EdgeS003G002082E2U_exact : q11EdgeS003G002082X - 2 = q11EdgeS003G002082E2U := by
  have hBridge1 : q11EdgeS003G002082X = N3.frac (12025331116166429748409) (5044400025523104205000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12025331116166429748409 : Int) * 1 - (2 : Int) * 5044400025523104205000) * (5044400025523104205000 : Int) = (1936531065120221338409 : Int) * 5044400025523104205000 * 1 := rfl
  have hBridge7 : (q11EdgeS003G002082X - (2 : Rat)) = N3.frac (1936531065120221338409) (5044400025523104205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G002082E2U = N3.frac (1936531065120221338409) (5044400025523104205000) := rfl
  have hInt9 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1936531065120221338409 : Int) * 5044400025523104205000 = (1936531065120221338409 : Int) * 5044400025523104205000 := rfl
  have hBridge12 : (q11EdgeS003G002082X - (2 : Rat)) = q11EdgeS003G002082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G002082E2LogArgument_exact : q11EdgeS003G002082E2U ^ 2 + q11EdgeS003G002082Y ^ 2 = q11EdgeS003G002082E2LogArgument := by
  have hBridge1 : q11EdgeS003G002082E2U = N3.frac (1936531065120221338409) (5044400025523104205000) := rfl
  have hInt2 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25445971617497494354832848259288682025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1936531065120221338409 : Int) * (1936531065120221338409 : Int) * (25445971617497494354832848259288682025000000 : Int) = (3750152566175658938024265521378851298651281 : Int) * 5044400025523104205000 * 5044400025523104205000 := rfl
  have hBridge6 : (q11EdgeS003G002082E2U * q11EdgeS003G002082E2U) = N3.frac (3750152566175658938024265521378851298651281) (25445971617497494354832848259288682025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082E2U ^ 2) = (q11EdgeS003G002082E2U * q11EdgeS003G002082E2U) := pow_two q11EdgeS003G002082E2U
  have hBridge8 : (q11EdgeS003G002082E2U ^ 2) = N3.frac (3750152566175658938024265521378851298651281) (25445971617497494354832848259288682025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082Y = N3.frac (215795353910000000) (1008880005104620841) := rfl
  have hInt10 : (1008880005104620841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1008880005104620841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1017838864699899774193313930371547281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (215795353910000000 : Int) * (215795353910000000 : Int) * (1017838864699899774193313930371547281 : Int) = (46567634769142152288100000000000000 : Int) * 1008880005104620841 * 1008880005104620841 := rfl
  have hBridge14 : (q11EdgeS003G002082Y * q11EdgeS003G002082Y) = N3.frac (46567634769142152288100000000000000) (1017838864699899774193313930371547281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G002082Y ^ 2) = (q11EdgeS003G002082Y * q11EdgeS003G002082Y) := pow_two q11EdgeS003G002082Y
  have hBridge16 : (q11EdgeS003G002082Y ^ 2) = N3.frac (46567634769142152288100000000000000) (1017838864699899774193313930371547281) := hBridge15.trans hBridge14
  have hInt17 : (25445971617497494354832848259288682025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1017838864699899774193313930371547281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25445971617497494354832848259288682025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((3750152566175658938024265521378851298651281 : Int) * 1017838864699899774193313930371547281 + (46567634769142152288100000000000000 : Int) * 25445971617497494354832848259288682025000000) * (25445971617497494354832848259288682025000000 : Int) = (4914343435404212745226765521378851298651281 : Int) * 25445971617497494354832848259288682025000000 * 1017838864699899774193313930371547281 := rfl
  have hBridge21 : ((q11EdgeS003G002082E2U ^ 2) + (q11EdgeS003G002082Y ^ 2)) = N3.frac (4914343435404212745226765521378851298651281) (25445971617497494354832848259288682025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G002082E2LogArgument = N3.frac (4914343435404212745226765521378851298651281) (25445971617497494354832848259288682025000000) := rfl
  have hInt23 : (25445971617497494354832848259288682025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25445971617497494354832848259288682025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4914343435404212745226765521378851298651281 : Int) * 25445971617497494354832848259288682025000000 = (4914343435404212745226765521378851298651281 : Int) * 25445971617497494354832848259288682025000000 := rfl
  have hBridge26 : ((q11EdgeS003G002082E2U ^ 2) + (q11EdgeS003G002082Y ^ 2)) = q11EdgeS003G002082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G002082E2AtanArgument_exact : q11EdgeS003G002082E2U / q11EdgeS003G002082Y = q11EdgeS003G002082E2AtanArgument := by
  have hBridge1 : q11EdgeS003G002082E2U = N3.frac (1936531065120221338409) (5044400025523104205000) := rfl
  have hBridge2 : q11EdgeS003G002082Y = N3.frac (215795353910000000) (1008880005104620841) := rfl
  have hInt3 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1008880005104620841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1078976769550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (215795353910000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1936531065120221338409 : Int) * 1008880005104620841 * (1078976769550000000000 : Int) = (1936531065120221338409 : Int) * 5044400025523104205000 * (215795353910000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G002082E2U / q11EdgeS003G002082Y) = N3.frac (1936531065120221338409) (1078976769550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G002082E2AtanArgument = N3.frac (1936531065120221338409) (1078976769550000000000) := rfl
  have hInt10 : (1078976769550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1078976769550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1936531065120221338409 : Int) * 1078976769550000000000 = (1936531065120221338409 : Int) * 1078976769550000000000 := rfl
  have hBridge13 : (q11EdgeS003G002082E2U / q11EdgeS003G002082Y) = q11EdgeS003G002082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G002082E2LogK : Int := -2
def q11EdgeS003G002082E2LogDown : Rat := ((849388316757 : Rat) / 1099511627776)
def q11EdgeS003G002082E2LogUp : Rat := ((424694158379 : Rat) / 549755813888)
def q11EdgeS003G002082E2LogY : Rat := ((-250123311019 : Rat) / 1948899944533)
theorem q11EdgeS003G002082E2LogK_exact : logRed q11EdgeS003G002082E2LogArgument = q11EdgeS003G002082E2LogK := by
  have hBridge1 : q11EdgeS003G002082E2LogArgument = N3.frac (4914343435404212745226765521378851298651281) (25445971617497494354832848259288682025000000) := rfl
  have hInt2 : (25445971617497494354832848259288682025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (535943000989510845938760496970163321595121 : Int) * 4914343435404212745226765521378851298651281 + (-103505891158525948173157371252263395599234 : Int) * 25445971617497494354832848259288682025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G002082E2LogArgument.num = (4914343435404212745226765521378851298651281 : Int) ∧ q11EdgeS003G002082E2LogArgument.den = (25445971617497494354832848259288682025000000 : Nat) := N3.canonical hInt2 (535943000989510845938760496970163321595121) (-103505891158525948173157371252263395599234) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4914343435404212745226765521378851298651281 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4914343435404212745226765521378851298651281 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4914343435404212745226765521378851298651281 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25445971617497494354832848259288682025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25445971617497494354832848259288682025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25445971617497494354832848259288682025000000 = 144 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (25445971617497494354832848259288682025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3180746452187186794354106032411085253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4914343435404212745226765521378851298651281 : Int) * 8 * (3180746452187186794354106032411085253125000 : Int) = (4914343435404212745226765521378851298651281 : Int) * 25445971617497494354832848259288682025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS003G002082E2LogArgument / pow2z (-3 : Int)) = N3.frac (4914343435404212745226765521378851298651281) (3180746452187186794354106032411085253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt41 : 0 < (3180746452187186794354106032411085253125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3180746452187186794354106032411085253124999 rfl
  have hInt42 : (4 : Int) * 3180746452187186794354106032411085253125000 < (4914343435404212745226765521378851298651281 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2020044497463891058263872434492212883453842 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G002082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (141 : Int) - 144 = -3 := rfl
  have he : (Nat.log2 q11EdgeS003G002082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G002082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4914343435404212745226765521378851298651281 : Int) - (Nat.log2 25445971617497494354832848259288682025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS003G002082E2LogArgument (-3) he hBridge43
theorem q11EdgeS003G002082E2LogDown_exact : rdn (q11EdgeS003G002082E2LogArgument / pow2z q11EdgeS003G002082E2LogK) = q11EdgeS003G002082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS003G002082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS003G002082E2LogK]
  have hBridge9 : pow2z q11EdgeS003G002082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS003G002082E2LogArgument = N3.frac (4914343435404212745226765521378851298651281) (25445971617497494354832848259288682025000000) := rfl
  have hInt11 : (25445971617497494354832848259288682025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6361492904374373588708212064822170506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4914343435404212745226765521378851298651281 : Int) * 4 * (6361492904374373588708212064822170506250000 : Int) = (4914343435404212745226765521378851298651281 : Int) * 25445971617497494354832848259288682025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS003G002082E2LogArgument / pow2z q11EdgeS003G002082E2LogK) = N3.frac (4914343435404212745226765521378851298651281) (6361492904374373588708212064822170506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (6361492904374373588708212064822170506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (849388316757 : Int) * 6361492904374373588708212064822170506250000 ≤ (4914343435404212745226765521378851298651281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3437519352940864892431340522183437466331056 rfl
  have hInt19 : (4914343435404212745226765521378851298651281 : Int) * 1099511627776 < ((849388316757 : Int)+1) * 6361492904374373588708212064822170506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2923973551433508696276871542638733039918943 rfl
  have hBridge20 : (rdn (q11EdgeS003G002082E2LogArgument / pow2z q11EdgeS003G002082E2LogK)) = N3.frac (849388316757) 1099511627776 := root129_rdn_cert (849388316757 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS003G002082E2LogDown = N3.frac (849388316757) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (849388316757 : Int) * 1099511627776 = (849388316757 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS003G002082E2LogArgument / pow2z q11EdgeS003G002082E2LogK)) = q11EdgeS003G002082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS003G002082E2LogUp_exact : rup (q11EdgeS003G002082E2LogArgument / pow2z q11EdgeS003G002082E2LogK) = q11EdgeS003G002082E2LogUp := by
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
  have hBridge15 : pow2z q11EdgeS003G002082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS003G002082E2LogK]
  have hBridge16 : pow2z q11EdgeS003G002082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS003G002082E2LogArgument = N3.frac (4914343435404212745226765521378851298651281) (25445971617497494354832848259288682025000000) := rfl
  have hInt18 : (25445971617497494354832848259288682025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6361492904374373588708212064822170506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4914343435404212745226765521378851298651281 : Int) * 4 * (6361492904374373588708212064822170506250000 : Int) = (4914343435404212745226765521378851298651281 : Int) * 25445971617497494354832848259288682025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS003G002082E2LogArgument / pow2z q11EdgeS003G002082E2LogK) = N3.frac (4914343435404212745226765521378851298651281) (6361492904374373588708212064822170506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (6361492904374373588708212064822170506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((849388316758 : Int)-1) * 6361492904374373588708212064822170506250000 < (4914343435404212745226765521378851298651281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3437519352940864892431340522183437466331055 rfl
  have hInt26 : (4914343435404212745226765521378851298651281 : Int) * 1099511627776 ≤ (849388316758 : Int) * 6361492904374373588708212064822170506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2923973551433508696276871542638733039918944 rfl
  have hBridge27 : (rup (q11EdgeS003G002082E2LogArgument / pow2z q11EdgeS003G002082E2LogK)) = N3.frac (849388316758) 1099511627776 := root129_rup_cert (849388316758 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS003G002082E2LogUp = N3.frac (424694158379) (549755813888) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (849388316758 : Int) * 549755813888 = (424694158379 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS003G002082E2LogArgument / pow2z q11EdgeS003G002082E2LogK)) = q11EdgeS003G002082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS003G002082E2LogY_exact : logCoordinate q11EdgeS003G002082E2LogDown = q11EdgeS003G002082E2LogY := by
  have hBridge1 : q11EdgeS003G002082E2LogDown = N3.frac (849388316757) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((849388316757 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-250123311019 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G002082E2LogDown - (1 : Rat)) = N3.frac (-250123311019) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((849388316757 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1948899944533 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G002082E2LogDown + (1 : Rat)) = N3.frac (1948899944533) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1948899944533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1948899944533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-250123311019 : Int) * 1099511627776 * (1948899944533 : Int) = (-250123311019 : Int) * 1099511627776 * (1948899944533 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G002082E2LogDown - (1 : Rat)) / (q11EdgeS003G002082E2LogDown + (1 : Rat))) = N3.frac (-250123311019) (1948899944533) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G002082E2LogDown = ((q11EdgeS003G002082E2LogDown - (1 : Rat)) / (q11EdgeS003G002082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G002082E2LogDown = N3.frac (-250123311019) (1948899944533) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G002082E2LogY = N3.frac (-250123311019) (1948899944533) := rfl
  have hInt23 : (1948899944533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1948899944533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-250123311019 : Int) * 1948899944533 = (-250123311019 : Int) * 1948899944533 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G002082E2LogDown = q11EdgeS003G002082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G002082E2LogH0 : Rat := ((2754230841116032358593941224479765117308561776815544380419144306059856532348950011752155629957867699923407856226702346769970572 : Rat) / 2739041872044386018760187212728452131608338518287208989240028259578437568195571806834352080790726864351933493468824419157090785)
def q11EdgeS003G002082E2LogH1 : Rat := ((242783942596636954006105418876114034804241623383852899825501426793650860592028115584059492462447953667 : Rat) / 721139998940271416280956902902582401135822384400492468646278361267748246168963314100893107367961785065)
def q11EdgeS003G002082E2LogH2 : Rat := ((38425171872836678292833140279806930850355474365479476827425249255059560900192 : Rat) / 189863069776082413105868454317209961557288748403090427995547413294584394177585)
def q11EdgeS003G002082E2LogH3 : Rat := ((1446757774999483446616873956793404393636324845142335 : Rat) / 9997499880126111724270644481132987307279577633641253)
def q11EdgeS003G002082E2LogH4 : Rat := ((42343375968244001903834228 : Rat) / 376022888386272317182220811)
def q11EdgeS003G002082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G002082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G002082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G002082E2LogP1 : Rat := ((62561670715107406818361 : Rat) / 3798210993800730476588089)
def q11EdgeS003G002082E2LogP2 : Rat := ((3913962642665527711230704932220860432846726321 : Rat) / 14426406753428732646855186841461742146146576671921)
def q11EdgeS003G002082E2LogP3 : Rat := ((244864042041672340826355485250684232438150294932971289687113124779881 : Rat) / 54794536731914116336469972385919180824614357403489301008815992292809348969)
def q11EdgeS003G002082E2LogP4 : Rat := ((15319103568181321362388413030491160226484016611181133934848730917415073650800606806674195041 : Rat) / 208121211815374146112830275007960288928087268225250351701667636729508873353236165685683436469830241)
def q11EdgeS003G002082E2LogP5 : Rat := ((958388713083186754661740080107686242143094879040366404846145405805172007568518624868593632360240959824274573947801 : Rat) / 790488274760284565298755328348759633941800438178126692421364577078914161095403118855512866029069802121770127985230712599449)
def q11EdgeS003G002082E2LogP6 : Rat := ((59958399084985879630422632484655783008272377579056000267976407015425417111189460754144838570070269720346247771559281917990317124702374161 : Rat) / 3002441255665085328712057722234209805550620664489475020826136161820528793969258546350318917262043097187443023092880669640635179809139339649621362961)
theorem q11EdgeS003G002082E2LogH6_exact : hsum (q11EdgeS003G002082E2LogY ^ 2) 6 0 = q11EdgeS003G002082E2LogH6 := by
  have hBridge1 : q11EdgeS003G002082E2LogY = N3.frac (-250123311019) (1948899944533) := rfl
  have hInt2 : (1948899944533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1948899944533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3798210993800730476588089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-250123311019 : Int) * (-250123311019 : Int) * (3798210993800730476588089 : Int) = (62561670715107406818361 : Int) * 1948899944533 * 1948899944533 := rfl
  have hBridge6 : (q11EdgeS003G002082E2LogY * q11EdgeS003G002082E2LogY) = N3.frac (62561670715107406818361) (3798210993800730476588089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082E2LogY ^ 2) = (q11EdgeS003G002082E2LogY * q11EdgeS003G002082E2LogY) := pow_two q11EdgeS003G002082E2LogY
  have hBridge8 : (q11EdgeS003G002082E2LogY ^ 2) = N3.frac (62561670715107406818361) (3798210993800730476588089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G002082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G002082E2LogH5_exact : hsum (q11EdgeS003G002082E2LogY ^ 2) 5 1 = q11EdgeS003G002082E2LogH5 := by
  have hBridge1 : q11EdgeS003G002082E2LogY = N3.frac (-250123311019) (1948899944533) := rfl
  have hInt2 : (1948899944533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1948899944533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3798210993800730476588089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-250123311019 : Int) * (-250123311019 : Int) * (3798210993800730476588089 : Int) = (62561670715107406818361 : Int) * 1948899944533 * 1948899944533 := rfl
  have hBridge6 : (q11EdgeS003G002082E2LogY * q11EdgeS003G002082E2LogY) = N3.frac (62561670715107406818361) (3798210993800730476588089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082E2LogY ^ 2) = (q11EdgeS003G002082E2LogY * q11EdgeS003G002082E2LogY) := pow_two q11EdgeS003G002082E2LogY
  have hBridge8 : (q11EdgeS003G002082E2LogY ^ 2) = N3.frac (62561670715107406818361) (3798210993800730476588089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3798210993800730476588089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (62561670715107406818361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3798210993800730476588089 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G002082E2LogY ^ 2) * q11EdgeS003G002082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G002082E2LogY ^ 2) * q11EdgeS003G002082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G002082E2LogY ^ 2) * q11EdgeS003G002082E2LogH6)) = q11EdgeS003G002082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082E2LogY ^ 2) 5 0 q11EdgeS003G002082E2LogH6 q11EdgeS003G002082E2LogH5 q11EdgeS003G002082E2LogH6_exact hBridge32
theorem q11EdgeS003G002082E2LogH4_exact : hsum (q11EdgeS003G002082E2LogY ^ 2) 4 2 = q11EdgeS003G002082E2LogH4 := by
  have hBridge1 : q11EdgeS003G002082E2LogY = N3.frac (-250123311019) (1948899944533) := rfl
  have hInt2 : (1948899944533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1948899944533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3798210993800730476588089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-250123311019 : Int) * (-250123311019 : Int) * (3798210993800730476588089 : Int) = (62561670715107406818361 : Int) * 1948899944533 * 1948899944533 := rfl
  have hBridge6 : (q11EdgeS003G002082E2LogY * q11EdgeS003G002082E2LogY) = N3.frac (62561670715107406818361) (3798210993800730476588089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082E2LogY ^ 2) = (q11EdgeS003G002082E2LogY * q11EdgeS003G002082E2LogY) := pow_two q11EdgeS003G002082E2LogY
  have hBridge8 : (q11EdgeS003G002082E2LogY ^ 2) = N3.frac (62561670715107406818361) (3798210993800730476588089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082E2LogH4 = N3.frac (42343375968244001903834228) (376022888386272317182220811) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3798210993800730476588089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (41780320931808035242468979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (62561670715107406818361 : Int) * (1 : Int) * (41780320931808035242468979 : Int) = (62561670715107406818361 : Int) * 3798210993800730476588089 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G002082E2LogY ^ 2) * q11EdgeS003G002082E2LogH5) = N3.frac (62561670715107406818361) (41780320931808035242468979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (41780320931808035242468979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (376022888386272317182220811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 41780320931808035242468979 + (62561670715107406818361 : Int) * 9) * (376022888386272317182220811 : Int) = (42343375968244001903834228 : Int) * 9 * 41780320931808035242468979 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G002082E2LogY ^ 2) * q11EdgeS003G002082E2LogH5)) = N3.frac (42343375968244001903834228) (376022888386272317182220811) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (376022888386272317182220811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (376022888386272317182220811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (42343375968244001903834228 : Int) * 376022888386272317182220811 = (42343375968244001903834228 : Int) * 376022888386272317182220811 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G002082E2LogY ^ 2) * q11EdgeS003G002082E2LogH5)) = q11EdgeS003G002082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082E2LogY ^ 2) 4 1 q11EdgeS003G002082E2LogH5 q11EdgeS003G002082E2LogH4 q11EdgeS003G002082E2LogH5_exact hBridge32
theorem q11EdgeS003G002082E2LogH3_exact : hsum (q11EdgeS003G002082E2LogY ^ 2) 3 3 = q11EdgeS003G002082E2LogH3 := by
  have hBridge1 : q11EdgeS003G002082E2LogY = N3.frac (-250123311019) (1948899944533) := rfl
  have hInt2 : (1948899944533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1948899944533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3798210993800730476588089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-250123311019 : Int) * (-250123311019 : Int) * (3798210993800730476588089 : Int) = (62561670715107406818361 : Int) * 1948899944533 * 1948899944533 := rfl
  have hBridge6 : (q11EdgeS003G002082E2LogY * q11EdgeS003G002082E2LogY) = N3.frac (62561670715107406818361) (3798210993800730476588089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082E2LogY ^ 2) = (q11EdgeS003G002082E2LogY * q11EdgeS003G002082E2LogY) := pow_two q11EdgeS003G002082E2LogY
  have hBridge8 : (q11EdgeS003G002082E2LogY ^ 2) = N3.frac (62561670715107406818361) (3798210993800730476588089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082E2LogH3 = N3.frac (1446757774999483446616873956793404393636324845142335) (9997499880126111724270644481132987307279577633641253) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082E2LogH4 = N3.frac (42343375968244001903834228) (376022888386272317182220811) := rfl
  have hInt19 : (3798210993800730476588089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (376022888386272317182220811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1428214268589444532038663497304712472468511090520179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (62561670715107406818361 : Int) * (42343375968244001903834228 : Int) * (1428214268589444532038663497304712472468511090520179 : Int) = (2649072344291273511172922784098845881116250660308 : Int) * 3798210993800730476588089 * 376022888386272317182220811 := rfl
  have hBridge23 : ((q11EdgeS003G002082E2LogY ^ 2) * q11EdgeS003G002082E2LogH4) = N3.frac (2649072344291273511172922784098845881116250660308) (1428214268589444532038663497304712472468511090520179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1428214268589444532038663497304712472468511090520179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9997499880126111724270644481132987307279577633641253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1428214268589444532038663497304712472468511090520179 + (2649072344291273511172922784098845881116250660308 : Int) * 7) * (9997499880126111724270644481132987307279577633641253 : Int) = (1446757774999483446616873956793404393636324845142335 : Int) * 7 * 1428214268589444532038663497304712472468511090520179 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G002082E2LogY ^ 2) * q11EdgeS003G002082E2LogH4)) = N3.frac (1446757774999483446616873956793404393636324845142335) (9997499880126111724270644481132987307279577633641253) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9997499880126111724270644481132987307279577633641253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9997499880126111724270644481132987307279577633641253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1446757774999483446616873956793404393636324845142335 : Int) * 9997499880126111724270644481132987307279577633641253 = (1446757774999483446616873956793404393636324845142335 : Int) * 9997499880126111724270644481132987307279577633641253 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G002082E2LogY ^ 2) * q11EdgeS003G002082E2LogH4)) = q11EdgeS003G002082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082E2LogY ^ 2) 3 2 q11EdgeS003G002082E2LogH4 q11EdgeS003G002082E2LogH3 q11EdgeS003G002082E2LogH4_exact hBridge32
theorem q11EdgeS003G002082E2LogH2_exact : hsum (q11EdgeS003G002082E2LogY ^ 2) 2 4 = q11EdgeS003G002082E2LogH2 := by
  have hBridge1 : q11EdgeS003G002082E2LogY = N3.frac (-250123311019) (1948899944533) := rfl
  have hInt2 : (1948899944533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1948899944533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3798210993800730476588089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-250123311019 : Int) * (-250123311019 : Int) * (3798210993800730476588089 : Int) = (62561670715107406818361 : Int) * 1948899944533 * 1948899944533 := rfl
  have hBridge6 : (q11EdgeS003G002082E2LogY * q11EdgeS003G002082E2LogY) = N3.frac (62561670715107406818361) (3798210993800730476588089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082E2LogY ^ 2) = (q11EdgeS003G002082E2LogY * q11EdgeS003G002082E2LogY) := pow_two q11EdgeS003G002082E2LogY
  have hBridge8 : (q11EdgeS003G002082E2LogY ^ 2) = N3.frac (62561670715107406818361) (3798210993800730476588089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082E2LogH2 = N3.frac (38425171872836678292833140279806930850355474365479476827425249255059560900192) (189863069776082413105868454317209961557288748403090427995547413294584394177585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082E2LogH3 = N3.frac (1446757774999483446616873956793404393636324845142335) (9997499880126111724270644481132987307279577633641253) := rfl
  have hInt19 : (3798210993800730476588089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9997499880126111724270644481132987307279577633641253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37972613955216482621173690863441992311457749680618085599109482658916878835517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (62561670715107406818361 : Int) * (1446757774999483446616873956793404393636324845142335 : Int) * (37972613955216482621173690863441992311457749680618085599109482658916878835517 : Int) = (90511583524039134331889883272987707779544936972278245663153319228536412935 : Int) * 3798210993800730476588089 * 9997499880126111724270644481132987307279577633641253 := rfl
  have hBridge23 : ((q11EdgeS003G002082E2LogY ^ 2) * q11EdgeS003G002082E2LogH3) = N3.frac (90511583524039134331889883272987707779544936972278245663153319228536412935) (37972613955216482621173690863441992311457749680618085599109482658916878835517) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37972613955216482621173690863441992311457749680618085599109482658916878835517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (189863069776082413105868454317209961557288748403090427995547413294584394177585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37972613955216482621173690863441992311457749680618085599109482658916878835517 + (90511583524039134331889883272987707779544936972278245663153319228536412935 : Int) * 5) * (189863069776082413105868454317209961557288748403090427995547413294584394177585 : Int) = (38425171872836678292833140279806930850355474365479476827425249255059560900192 : Int) * 5 * 37972613955216482621173690863441992311457749680618085599109482658916878835517 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G002082E2LogY ^ 2) * q11EdgeS003G002082E2LogH3)) = N3.frac (38425171872836678292833140279806930850355474365479476827425249255059560900192) (189863069776082413105868454317209961557288748403090427995547413294584394177585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (189863069776082413105868454317209961557288748403090427995547413294584394177585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (189863069776082413105868454317209961557288748403090427995547413294584394177585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38425171872836678292833140279806930850355474365479476827425249255059560900192 : Int) * 189863069776082413105868454317209961557288748403090427995547413294584394177585 = (38425171872836678292833140279806930850355474365479476827425249255059560900192 : Int) * 189863069776082413105868454317209961557288748403090427995547413294584394177585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G002082E2LogY ^ 2) * q11EdgeS003G002082E2LogH3)) = q11EdgeS003G002082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082E2LogY ^ 2) 2 3 q11EdgeS003G002082E2LogH3 q11EdgeS003G002082E2LogH2 q11EdgeS003G002082E2LogH3_exact hBridge32
theorem q11EdgeS003G002082E2LogH1_exact : hsum (q11EdgeS003G002082E2LogY ^ 2) 1 5 = q11EdgeS003G002082E2LogH1 := by
  have hBridge1 : q11EdgeS003G002082E2LogY = N3.frac (-250123311019) (1948899944533) := rfl
  have hInt2 : (1948899944533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1948899944533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3798210993800730476588089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-250123311019 : Int) * (-250123311019 : Int) * (3798210993800730476588089 : Int) = (62561670715107406818361 : Int) * 1948899944533 * 1948899944533 := rfl
  have hBridge6 : (q11EdgeS003G002082E2LogY * q11EdgeS003G002082E2LogY) = N3.frac (62561670715107406818361) (3798210993800730476588089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082E2LogY ^ 2) = (q11EdgeS003G002082E2LogY * q11EdgeS003G002082E2LogY) := pow_two q11EdgeS003G002082E2LogY
  have hBridge8 : (q11EdgeS003G002082E2LogY ^ 2) = N3.frac (62561670715107406818361) (3798210993800730476588089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082E2LogH1 = N3.frac (242783942596636954006105418876114034804241623383852899825501426793650860592028115584059492462447953667) (721139998940271416280956902902582401135822384400492468646278361267748246168963314100893107367961785065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082E2LogH2 = N3.frac (38425171872836678292833140279806930850355474365479476827425249255059560900192) (189863069776082413105868454317209961557288748403090427995547413294584394177585) := rfl
  have hInt19 : (3798210993800730476588089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (189863069776082413105868454317209961557288748403090427995547413294584394177585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (721139998940271416280956902902582401135822384400492468646278361267748246168963314100893107367961785065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (62561670715107406818361 : Int) * (38425171872836678292833140279806930850355474365479476827425249255059560900192 : Int) * (721139998940271416280956902902582401135822384400492468646278361267748246168963314100893107367961785065 : Int) = (2403942949879815245786451241919901092300828583688743610075306371068111869040344217095123339794025312 : Int) * 3798210993800730476588089 * 189863069776082413105868454317209961557288748403090427995547413294584394177585 := rfl
  have hBridge23 : ((q11EdgeS003G002082E2LogY ^ 2) * q11EdgeS003G002082E2LogH2) = N3.frac (2403942949879815245786451241919901092300828583688743610075306371068111869040344217095123339794025312) (721139998940271416280956902902582401135822384400492468646278361267748246168963314100893107367961785065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (721139998940271416280956902902582401135822384400492468646278361267748246168963314100893107367961785065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (721139998940271416280956902902582401135822384400492468646278361267748246168963314100893107367961785065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 721139998940271416280956902902582401135822384400492468646278361267748246168963314100893107367961785065 + (2403942949879815245786451241919901092300828583688743610075306371068111869040344217095123339794025312 : Int) * 3) * (721139998940271416280956902902582401135822384400492468646278361267748246168963314100893107367961785065 : Int) = (242783942596636954006105418876114034804241623383852899825501426793650860592028115584059492462447953667 : Int) * 3 * 721139998940271416280956902902582401135822384400492468646278361267748246168963314100893107367961785065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G002082E2LogY ^ 2) * q11EdgeS003G002082E2LogH2)) = N3.frac (242783942596636954006105418876114034804241623383852899825501426793650860592028115584059492462447953667) (721139998940271416280956902902582401135822384400492468646278361267748246168963314100893107367961785065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (721139998940271416280956902902582401135822384400492468646278361267748246168963314100893107367961785065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (721139998940271416280956902902582401135822384400492468646278361267748246168963314100893107367961785065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (242783942596636954006105418876114034804241623383852899825501426793650860592028115584059492462447953667 : Int) * 721139998940271416280956902902582401135822384400492468646278361267748246168963314100893107367961785065 = (242783942596636954006105418876114034804241623383852899825501426793650860592028115584059492462447953667 : Int) * 721139998940271416280956902902582401135822384400492468646278361267748246168963314100893107367961785065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G002082E2LogY ^ 2) * q11EdgeS003G002082E2LogH2)) = q11EdgeS003G002082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082E2LogY ^ 2) 1 4 q11EdgeS003G002082E2LogH2 q11EdgeS003G002082E2LogH1 q11EdgeS003G002082E2LogH2_exact hBridge32
theorem q11EdgeS003G002082E2LogH0_exact : hsum (q11EdgeS003G002082E2LogY ^ 2) 0 6 = q11EdgeS003G002082E2LogH0 := by
  have hBridge1 : q11EdgeS003G002082E2LogY = N3.frac (-250123311019) (1948899944533) := rfl
  have hInt2 : (1948899944533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1948899944533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3798210993800730476588089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-250123311019 : Int) * (-250123311019 : Int) * (3798210993800730476588089 : Int) = (62561670715107406818361 : Int) * 1948899944533 * 1948899944533 := rfl
  have hBridge6 : (q11EdgeS003G002082E2LogY * q11EdgeS003G002082E2LogY) = N3.frac (62561670715107406818361) (3798210993800730476588089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082E2LogY ^ 2) = (q11EdgeS003G002082E2LogY * q11EdgeS003G002082E2LogY) := pow_two q11EdgeS003G002082E2LogY
  have hBridge8 : (q11EdgeS003G002082E2LogY ^ 2) = N3.frac (62561670715107406818361) (3798210993800730476588089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082E2LogH0 = N3.frac (2754230841116032358593941224479765117308561776815544380419144306059856532348950011752155629957867699923407856226702346769970572) (2739041872044386018760187212728452131608338518287208989240028259578437568195571806834352080790726864351933493468824419157090785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082E2LogH1 = N3.frac (242783942596636954006105418876114034804241623383852899825501426793650860592028115584059492462447953667) (721139998940271416280956902902582401135822384400492468646278361267748246168963314100893107367961785065) := rfl
  have hInt19 : (3798210993800730476588089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (721139998940271416280956902902582401135822384400492468646278361267748246168963314100893107367961785065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2739041872044386018760187212728452131608338518287208989240028259578437568195571806834352080790726864351933493468824419157090785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (62561670715107406818361 : Int) * (242783942596636954006105418876114034804241623383852899825501426793650860592028115584059492462447953667 : Int) * (2739041872044386018760187212728452131608338518287208989240028259578437568195571806834352080790726864351933493468824419157090785 : Int) = (15188969071646339833754011751312985700223258528335391179116046481418964153378204917803549167140835571474362757877927612879787 : Int) * 3798210993800730476588089 * 721139998940271416280956902902582401135822384400492468646278361267748246168963314100893107367961785065 := rfl
  have hBridge23 : ((q11EdgeS003G002082E2LogY ^ 2) * q11EdgeS003G002082E2LogH1) = N3.frac (15188969071646339833754011751312985700223258528335391179116046481418964153378204917803549167140835571474362757877927612879787) (2739041872044386018760187212728452131608338518287208989240028259578437568195571806834352080790726864351933493468824419157090785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2739041872044386018760187212728452131608338518287208989240028259578437568195571806834352080790726864351933493468824419157090785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2739041872044386018760187212728452131608338518287208989240028259578437568195571806834352080790726864351933493468824419157090785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2739041872044386018760187212728452131608338518287208989240028259578437568195571806834352080790726864351933493468824419157090785 + (15188969071646339833754011751312985700223258528335391179116046481418964153378204917803549167140835571474362757877927612879787 : Int) * 1) * (2739041872044386018760187212728452131608338518287208989240028259578437568195571806834352080790726864351933493468824419157090785 : Int) = (2754230841116032358593941224479765117308561776815544380419144306059856532348950011752155629957867699923407856226702346769970572 : Int) * 1 * 2739041872044386018760187212728452131608338518287208989240028259578437568195571806834352080790726864351933493468824419157090785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G002082E2LogY ^ 2) * q11EdgeS003G002082E2LogH1)) = N3.frac (2754230841116032358593941224479765117308561776815544380419144306059856532348950011752155629957867699923407856226702346769970572) (2739041872044386018760187212728452131608338518287208989240028259578437568195571806834352080790726864351933493468824419157090785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2739041872044386018760187212728452131608338518287208989240028259578437568195571806834352080790726864351933493468824419157090785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2739041872044386018760187212728452131608338518287208989240028259578437568195571806834352080790726864351933493468824419157090785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2754230841116032358593941224479765117308561776815544380419144306059856532348950011752155629957867699923407856226702346769970572 : Int) * 2739041872044386018760187212728452131608338518287208989240028259578437568195571806834352080790726864351933493468824419157090785 = (2754230841116032358593941224479765117308561776815544380419144306059856532348950011752155629957867699923407856226702346769970572 : Int) * 2739041872044386018760187212728452131608338518287208989240028259578437568195571806834352080790726864351933493468824419157090785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G002082E2LogY ^ 2) * q11EdgeS003G002082E2LogH1)) = q11EdgeS003G002082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082E2LogY ^ 2) 0 5 q11EdgeS003G002082E2LogH1 q11EdgeS003G002082E2LogH0 q11EdgeS003G002082E2LogH1_exact hBridge32
theorem q11EdgeS003G002082E2LogP0_exact : (q11EdgeS003G002082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G002082E2LogP0 := by
  have hBridge1 : q11EdgeS003G002082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G002082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G002082E2LogP1_exact : (q11EdgeS003G002082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G002082E2LogP1 := by
  have hBridge1 : q11EdgeS003G002082E2LogP1 = N3.frac (62561670715107406818361) (3798210993800730476588089) := rfl
  have hBridge2 : q11EdgeS003G002082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G002082E2LogY = N3.frac (-250123311019) (1948899944533) := rfl
  have hInt4 : (1948899944533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1948899944533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3798210993800730476588089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-250123311019 : Int) * (-250123311019 : Int) * (3798210993800730476588089 : Int) = (62561670715107406818361 : Int) * 1948899944533 * 1948899944533 := rfl
  have hBridge8 : (q11EdgeS003G002082E2LogY * q11EdgeS003G002082E2LogY) = N3.frac (62561670715107406818361) (3798210993800730476588089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082E2LogY ^ 2) = (q11EdgeS003G002082E2LogY * q11EdgeS003G002082E2LogY) := pow_two q11EdgeS003G002082E2LogY
  have hBridge10 : (q11EdgeS003G002082E2LogY ^ 2) = N3.frac (62561670715107406818361) (3798210993800730476588089) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3798210993800730476588089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3798210993800730476588089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (62561670715107406818361 : Int) * (3798210993800730476588089 : Int) = (62561670715107406818361 : Int) * 1 * 3798210993800730476588089 := rfl
  have hBridge15 : (q11EdgeS003G002082E2LogP0 * (q11EdgeS003G002082E2LogY ^ 2)) = N3.frac (62561670715107406818361) (3798210993800730476588089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3798210993800730476588089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3798210993800730476588089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62561670715107406818361 : Int) * 3798210993800730476588089 = (62561670715107406818361 : Int) * 3798210993800730476588089 := rfl
  have hBridge19 : (q11EdgeS003G002082E2LogP0 * (q11EdgeS003G002082E2LogY ^ 2)) = q11EdgeS003G002082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082E2LogY ^ 2) 0 q11EdgeS003G002082E2LogP0 q11EdgeS003G002082E2LogP1 q11EdgeS003G002082E2LogP0_exact hBridge19
theorem q11EdgeS003G002082E2LogP2_exact : (q11EdgeS003G002082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G002082E2LogP2 := by
  have hBridge1 : q11EdgeS003G002082E2LogP2 = N3.frac (3913962642665527711230704932220860432846726321) (14426406753428732646855186841461742146146576671921) := rfl
  have hBridge2 : q11EdgeS003G002082E2LogP1 = N3.frac (62561670715107406818361) (3798210993800730476588089) := rfl
  have hBridge3 : q11EdgeS003G002082E2LogY = N3.frac (-250123311019) (1948899944533) := rfl
  have hInt4 : (1948899944533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1948899944533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3798210993800730476588089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-250123311019 : Int) * (-250123311019 : Int) * (3798210993800730476588089 : Int) = (62561670715107406818361 : Int) * 1948899944533 * 1948899944533 := rfl
  have hBridge8 : (q11EdgeS003G002082E2LogY * q11EdgeS003G002082E2LogY) = N3.frac (62561670715107406818361) (3798210993800730476588089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082E2LogY ^ 2) = (q11EdgeS003G002082E2LogY * q11EdgeS003G002082E2LogY) := pow_two q11EdgeS003G002082E2LogY
  have hBridge10 : (q11EdgeS003G002082E2LogY ^ 2) = N3.frac (62561670715107406818361) (3798210993800730476588089) := hBridge9.trans hBridge8
  have hInt11 : (3798210993800730476588089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3798210993800730476588089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14426406753428732646855186841461742146146576671921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (62561670715107406818361 : Int) * (62561670715107406818361 : Int) * (14426406753428732646855186841461742146146576671921 : Int) = (3913962642665527711230704932220860432846726321 : Int) * 3798210993800730476588089 * 3798210993800730476588089 := rfl
  have hBridge15 : (q11EdgeS003G002082E2LogP1 * (q11EdgeS003G002082E2LogY ^ 2)) = N3.frac (3913962642665527711230704932220860432846726321) (14426406753428732646855186841461742146146576671921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14426406753428732646855186841461742146146576671921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14426406753428732646855186841461742146146576671921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3913962642665527711230704932220860432846726321 : Int) * 14426406753428732646855186841461742146146576671921 = (3913962642665527711230704932220860432846726321 : Int) * 14426406753428732646855186841461742146146576671921 := rfl
  have hBridge19 : (q11EdgeS003G002082E2LogP1 * (q11EdgeS003G002082E2LogY ^ 2)) = q11EdgeS003G002082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082E2LogY ^ 2) 1 q11EdgeS003G002082E2LogP1 q11EdgeS003G002082E2LogP2 q11EdgeS003G002082E2LogP1_exact hBridge19
theorem q11EdgeS003G002082E2LogP3_exact : (q11EdgeS003G002082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G002082E2LogP3 := by
  have hBridge1 : q11EdgeS003G002082E2LogP3 = N3.frac (244864042041672340826355485250684232438150294932971289687113124779881) (54794536731914116336469972385919180824614357403489301008815992292809348969) := rfl
  have hBridge2 : q11EdgeS003G002082E2LogP2 = N3.frac (3913962642665527711230704932220860432846726321) (14426406753428732646855186841461742146146576671921) := rfl
  have hBridge3 : q11EdgeS003G002082E2LogY = N3.frac (-250123311019) (1948899944533) := rfl
  have hInt4 : (1948899944533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1948899944533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3798210993800730476588089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-250123311019 : Int) * (-250123311019 : Int) * (3798210993800730476588089 : Int) = (62561670715107406818361 : Int) * 1948899944533 * 1948899944533 := rfl
  have hBridge8 : (q11EdgeS003G002082E2LogY * q11EdgeS003G002082E2LogY) = N3.frac (62561670715107406818361) (3798210993800730476588089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082E2LogY ^ 2) = (q11EdgeS003G002082E2LogY * q11EdgeS003G002082E2LogY) := pow_two q11EdgeS003G002082E2LogY
  have hBridge10 : (q11EdgeS003G002082E2LogY ^ 2) = N3.frac (62561670715107406818361) (3798210993800730476588089) := hBridge9.trans hBridge8
  have hInt11 : (14426406753428732646855186841461742146146576671921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3798210993800730476588089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (54794536731914116336469972385919180824614357403489301008815992292809348969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3913962642665527711230704932220860432846726321 : Int) * (62561670715107406818361 : Int) * (54794536731914116336469972385919180824614357403489301008815992292809348969 : Int) = (244864042041672340826355485250684232438150294932971289687113124779881 : Int) * 14426406753428732646855186841461742146146576671921 * 3798210993800730476588089 := rfl
  have hBridge15 : (q11EdgeS003G002082E2LogP2 * (q11EdgeS003G002082E2LogY ^ 2)) = N3.frac (244864042041672340826355485250684232438150294932971289687113124779881) (54794536731914116336469972385919180824614357403489301008815992292809348969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (54794536731914116336469972385919180824614357403489301008815992292809348969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (54794536731914116336469972385919180824614357403489301008815992292809348969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (244864042041672340826355485250684232438150294932971289687113124779881 : Int) * 54794536731914116336469972385919180824614357403489301008815992292809348969 = (244864042041672340826355485250684232438150294932971289687113124779881 : Int) * 54794536731914116336469972385919180824614357403489301008815992292809348969 := rfl
  have hBridge19 : (q11EdgeS003G002082E2LogP2 * (q11EdgeS003G002082E2LogY ^ 2)) = q11EdgeS003G002082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082E2LogY ^ 2) 2 q11EdgeS003G002082E2LogP2 q11EdgeS003G002082E2LogP3 q11EdgeS003G002082E2LogP2_exact hBridge19
theorem q11EdgeS003G002082E2LogP4_exact : (q11EdgeS003G002082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G002082E2LogP4 := by
  have hBridge1 : q11EdgeS003G002082E2LogP4 = N3.frac (15319103568181321362388413030491160226484016611181133934848730917415073650800606806674195041) (208121211815374146112830275007960288928087268225250351701667636729508873353236165685683436469830241) := rfl
  have hBridge2 : q11EdgeS003G002082E2LogP3 = N3.frac (244864042041672340826355485250684232438150294932971289687113124779881) (54794536731914116336469972385919180824614357403489301008815992292809348969) := rfl
  have hBridge3 : q11EdgeS003G002082E2LogY = N3.frac (-250123311019) (1948899944533) := rfl
  have hInt4 : (1948899944533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1948899944533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3798210993800730476588089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-250123311019 : Int) * (-250123311019 : Int) * (3798210993800730476588089 : Int) = (62561670715107406818361 : Int) * 1948899944533 * 1948899944533 := rfl
  have hBridge8 : (q11EdgeS003G002082E2LogY * q11EdgeS003G002082E2LogY) = N3.frac (62561670715107406818361) (3798210993800730476588089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082E2LogY ^ 2) = (q11EdgeS003G002082E2LogY * q11EdgeS003G002082E2LogY) := pow_two q11EdgeS003G002082E2LogY
  have hBridge10 : (q11EdgeS003G002082E2LogY ^ 2) = N3.frac (62561670715107406818361) (3798210993800730476588089) := hBridge9.trans hBridge8
  have hInt11 : (54794536731914116336469972385919180824614357403489301008815992292809348969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3798210993800730476588089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (208121211815374146112830275007960288928087268225250351701667636729508873353236165685683436469830241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (244864042041672340826355485250684232438150294932971289687113124779881 : Int) * (62561670715107406818361 : Int) * (208121211815374146112830275007960288928087268225250351701667636729508873353236165685683436469830241 : Int) = (15319103568181321362388413030491160226484016611181133934848730917415073650800606806674195041 : Int) * 54794536731914116336469972385919180824614357403489301008815992292809348969 * 3798210993800730476588089 := rfl
  have hBridge15 : (q11EdgeS003G002082E2LogP3 * (q11EdgeS003G002082E2LogY ^ 2)) = N3.frac (15319103568181321362388413030491160226484016611181133934848730917415073650800606806674195041) (208121211815374146112830275007960288928087268225250351701667636729508873353236165685683436469830241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (208121211815374146112830275007960288928087268225250351701667636729508873353236165685683436469830241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (208121211815374146112830275007960288928087268225250351701667636729508873353236165685683436469830241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15319103568181321362388413030491160226484016611181133934848730917415073650800606806674195041 : Int) * 208121211815374146112830275007960288928087268225250351701667636729508873353236165685683436469830241 = (15319103568181321362388413030491160226484016611181133934848730917415073650800606806674195041 : Int) * 208121211815374146112830275007960288928087268225250351701667636729508873353236165685683436469830241 := rfl
  have hBridge19 : (q11EdgeS003G002082E2LogP3 * (q11EdgeS003G002082E2LogY ^ 2)) = q11EdgeS003G002082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082E2LogY ^ 2) 3 q11EdgeS003G002082E2LogP3 q11EdgeS003G002082E2LogP4 q11EdgeS003G002082E2LogP3_exact hBridge19
theorem q11EdgeS003G002082E2LogP5_exact : (q11EdgeS003G002082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G002082E2LogP5 := by
  have hBridge1 : q11EdgeS003G002082E2LogP5 = N3.frac (958388713083186754661740080107686242143094879040366404846145405805172007568518624868593632360240959824274573947801) (790488274760284565298755328348759633941800438178126692421364577078914161095403118855512866029069802121770127985230712599449) := rfl
  have hBridge2 : q11EdgeS003G002082E2LogP4 = N3.frac (15319103568181321362388413030491160226484016611181133934848730917415073650800606806674195041) (208121211815374146112830275007960288928087268225250351701667636729508873353236165685683436469830241) := rfl
  have hBridge3 : q11EdgeS003G002082E2LogY = N3.frac (-250123311019) (1948899944533) := rfl
  have hInt4 : (1948899944533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1948899944533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3798210993800730476588089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-250123311019 : Int) * (-250123311019 : Int) * (3798210993800730476588089 : Int) = (62561670715107406818361 : Int) * 1948899944533 * 1948899944533 := rfl
  have hBridge8 : (q11EdgeS003G002082E2LogY * q11EdgeS003G002082E2LogY) = N3.frac (62561670715107406818361) (3798210993800730476588089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082E2LogY ^ 2) = (q11EdgeS003G002082E2LogY * q11EdgeS003G002082E2LogY) := pow_two q11EdgeS003G002082E2LogY
  have hBridge10 : (q11EdgeS003G002082E2LogY ^ 2) = N3.frac (62561670715107406818361) (3798210993800730476588089) := hBridge9.trans hBridge8
  have hInt11 : (208121211815374146112830275007960288928087268225250351701667636729508873353236165685683436469830241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3798210993800730476588089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (790488274760284565298755328348759633941800438178126692421364577078914161095403118855512866029069802121770127985230712599449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15319103568181321362388413030491160226484016611181133934848730917415073650800606806674195041 : Int) * (62561670715107406818361 : Int) * (790488274760284565298755328348759633941800438178126692421364577078914161095403118855512866029069802121770127985230712599449 : Int) = (958388713083186754661740080107686242143094879040366404846145405805172007568518624868593632360240959824274573947801 : Int) * 208121211815374146112830275007960288928087268225250351701667636729508873353236165685683436469830241 * 3798210993800730476588089 := rfl
  have hBridge15 : (q11EdgeS003G002082E2LogP4 * (q11EdgeS003G002082E2LogY ^ 2)) = N3.frac (958388713083186754661740080107686242143094879040366404846145405805172007568518624868593632360240959824274573947801) (790488274760284565298755328348759633941800438178126692421364577078914161095403118855512866029069802121770127985230712599449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (790488274760284565298755328348759633941800438178126692421364577078914161095403118855512866029069802121770127985230712599449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (790488274760284565298755328348759633941800438178126692421364577078914161095403118855512866029069802121770127985230712599449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (958388713083186754661740080107686242143094879040366404846145405805172007568518624868593632360240959824274573947801 : Int) * 790488274760284565298755328348759633941800438178126692421364577078914161095403118855512866029069802121770127985230712599449 = (958388713083186754661740080107686242143094879040366404846145405805172007568518624868593632360240959824274573947801 : Int) * 790488274760284565298755328348759633941800438178126692421364577078914161095403118855512866029069802121770127985230712599449 := rfl
  have hBridge19 : (q11EdgeS003G002082E2LogP4 * (q11EdgeS003G002082E2LogY ^ 2)) = q11EdgeS003G002082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082E2LogY ^ 2) 4 q11EdgeS003G002082E2LogP4 q11EdgeS003G002082E2LogP5 q11EdgeS003G002082E2LogP4_exact hBridge19
theorem q11EdgeS003G002082E2LogP6_exact : (q11EdgeS003G002082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G002082E2LogP6 := by
  have hBridge1 : q11EdgeS003G002082E2LogP6 = N3.frac (59958399084985879630422632484655783008272377579056000267976407015425417111189460754144838570070269720346247771559281917990317124702374161) (3002441255665085328712057722234209805550620664489475020826136161820528793969258546350318917262043097187443023092880669640635179809139339649621362961) := rfl
  have hBridge2 : q11EdgeS003G002082E2LogP5 = N3.frac (958388713083186754661740080107686242143094879040366404846145405805172007568518624868593632360240959824274573947801) (790488274760284565298755328348759633941800438178126692421364577078914161095403118855512866029069802121770127985230712599449) := rfl
  have hBridge3 : q11EdgeS003G002082E2LogY = N3.frac (-250123311019) (1948899944533) := rfl
  have hInt4 : (1948899944533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1948899944533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3798210993800730476588089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-250123311019 : Int) * (-250123311019 : Int) * (3798210993800730476588089 : Int) = (62561670715107406818361 : Int) * 1948899944533 * 1948899944533 := rfl
  have hBridge8 : (q11EdgeS003G002082E2LogY * q11EdgeS003G002082E2LogY) = N3.frac (62561670715107406818361) (3798210993800730476588089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082E2LogY ^ 2) = (q11EdgeS003G002082E2LogY * q11EdgeS003G002082E2LogY) := pow_two q11EdgeS003G002082E2LogY
  have hBridge10 : (q11EdgeS003G002082E2LogY ^ 2) = N3.frac (62561670715107406818361) (3798210993800730476588089) := hBridge9.trans hBridge8
  have hInt11 : (790488274760284565298755328348759633941800438178126692421364577078914161095403118855512866029069802121770127985230712599449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3798210993800730476588089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3002441255665085328712057722234209805550620664489475020826136161820528793969258546350318917262043097187443023092880669640635179809139339649621362961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (958388713083186754661740080107686242143094879040366404846145405805172007568518624868593632360240959824274573947801 : Int) * (62561670715107406818361 : Int) * (3002441255665085328712057722234209805550620664489475020826136161820528793969258546350318917262043097187443023092880669640635179809139339649621362961 : Int) = (59958399084985879630422632484655783008272377579056000267976407015425417111189460754144838570070269720346247771559281917990317124702374161 : Int) * 790488274760284565298755328348759633941800438178126692421364577078914161095403118855512866029069802121770127985230712599449 * 3798210993800730476588089 := rfl
  have hBridge15 : (q11EdgeS003G002082E2LogP5 * (q11EdgeS003G002082E2LogY ^ 2)) = N3.frac (59958399084985879630422632484655783008272377579056000267976407015425417111189460754144838570070269720346247771559281917990317124702374161) (3002441255665085328712057722234209805550620664489475020826136161820528793969258546350318917262043097187443023092880669640635179809139339649621362961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3002441255665085328712057722234209805550620664489475020826136161820528793969258546350318917262043097187443023092880669640635179809139339649621362961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3002441255665085328712057722234209805550620664489475020826136161820528793969258546350318917262043097187443023092880669640635179809139339649621362961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (59958399084985879630422632484655783008272377579056000267976407015425417111189460754144838570070269720346247771559281917990317124702374161 : Int) * 3002441255665085328712057722234209805550620664489475020826136161820528793969258546350318917262043097187443023092880669640635179809139339649621362961 = (59958399084985879630422632484655783008272377579056000267976407015425417111189460754144838570070269720346247771559281917990317124702374161 : Int) * 3002441255665085328712057722234209805550620664489475020826136161820528793969258546350318917262043097187443023092880669640635179809139339649621362961 := rfl
  have hBridge19 : (q11EdgeS003G002082E2LogP5 * (q11EdgeS003G002082E2LogY ^ 2)) = q11EdgeS003G002082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082E2LogY ^ 2) 5 q11EdgeS003G002082E2LogP5 q11EdgeS003G002082E2LogP6 q11EdgeS003G002082E2LogP5_exact hBridge19
def q11EdgeS003G002082E2LogPositive : QI := ⟨((-1808036132907 : Rat) / 1099511627776), ((-1808036132893 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G002082E2LogPositive_exact : logPos q11EdgeS003G002082E2LogArgument q11EdgeS003G002082E2LogK = q11EdgeS003G002082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G002082E2LogArgument q11EdgeS003G002082E2LogK q11EdgeS003G002082E2LogDown q11EdgeS003G002082E2LogUp q11EdgeS003G002082E2LogY q11EdgeS003G002082E2LogH0 q11EdgeS003G002082E2LogP6 q11EdgeS003G002082E2LogPositive
    q11EdgeS003G002082E2LogDown_exact q11EdgeS003G002082E2LogUp_exact q11EdgeS003G002082E2LogY_exact q11EdgeS003G002082E2LogH0_exact q11EdgeS003G002082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082E2LogDown = N3.frac (849388316757) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G002082E2LogUp = N3.frac (424694158379) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G002082E2LogY = N3.frac (-250123311019) (1948899944533) := rfl
  have hBridge7 : q11EdgeS003G002082E2LogH0 = N3.frac (2754230841116032358593941224479765117308561776815544380419144306059856532348950011752155629957867699923407856226702346769970572) (2739041872044386018760187212728452131608338518287208989240028259578437568195571806834352080790726864351933493468824419157090785) := rfl
  have hBridge8 : q11EdgeS003G002082E2LogP6 = N3.frac (59958399084985879630422632484655783008272377579056000267976407015425417111189460754144838570070269720346247771559281917990317124702374161) (3002441255665085328712057722234209805550620664489475020826136161820528793969258546350318917262043097187443023092880669640635179809139339649621362961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (849388316757 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 849388316756 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G002082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1948899944533 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1948899944532 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-250123311019 : Int) * 1 < (0 : Int) * 1948899944533 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250123311018 rfl
  have hBridge16 : q11EdgeS003G002082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G002082E2LogY) = N3.frac (250123311019) (1948899944533) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-250123311019) (1948899944533))
  have hInt18 : (1948899944533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2739041872044386018760187212728452131608338518287208989240028259578437568195571806834352080790726864351933493468824419157090785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5338118552500868395275769556315176230882436554370229005293270068915769502619153299235687360572040720716236200412696828259970173500145428405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-250123311019 : Int) * (2754230841116032358593941224479765117308561776815544380419144306059856532348950011752155629957867699923407856226702346769970572 : Int) * (5338118552500868395275769556315176230882436554370229005293270068915769502619153299235687360572040720716236200412696828259970173500145428405 : Int) = (-688897337290587334695860498419557986908636417494009670457375284846452421871235258427568127775643616573996705701379506853882539429833332868 : Int) * 1948899944533 * 2739041872044386018760187212728452131608338518287208989240028259578437568195571806834352080790726864351933493468824419157090785 := rfl
  have hBridge22 : (q11EdgeS003G002082E2LogY * q11EdgeS003G002082E2LogH0) = N3.frac (-688897337290587334695860498419557986908636417494009670457375284846452421871235258427568127775643616573996705701379506853882539429833332868) (5338118552500868395275769556315176230882436554370229005293270068915769502619153299235687360572040720716236200412696828259970173500145428405) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5338118552500868395275769556315176230882436554370229005293270068915769502619153299235687360572040720716236200412696828259970173500145428405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5338118552500868395275769556315176230882436554370229005293270068915769502619153299235687360572040720716236200412696828259970173500145428405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-688897337290587334695860498419557986908636417494009670457375284846452421871235258427568127775643616573996705701379506853882539429833332868 : Int) * (5338118552500868395275769556315176230882436554370229005293270068915769502619153299235687360572040720716236200412696828259970173500145428405 : Int) = (-1377794674581174669391720996839115973817272834988019340914750569692904843742470516855136255551287233147993411402759013707765078859666665736 : Int) * 1 * 5338118552500868395275769556315176230882436554370229005293270068915769502619153299235687360572040720716236200412696828259970173500145428405 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G002082E2LogY * q11EdgeS003G002082E2LogH0)) = N3.frac (-1377794674581174669391720996839115973817272834988019340914750569692904843742470516855136255551287233147993411402759013707765078859666665736) (5338118552500868395275769556315176230882436554370229005293270068915769502619153299235687360572040720716236200412696828259970173500145428405) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1948899944533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3002441255665085328712057722234209805550620664489475020826136161820528793969258546350318917262043097187443023092880669640635179809139339649621362961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5851457596629275669151641367190545810872689328547261470850345785608734078867417365889272747438856408334863236009812975169821798972920140569615321929144760642213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (250123311019 : Int) * (59958399084985879630422632484655783008272377579056000267976407015425417111189460754144838570070269720346247771559281917990317124702374161 : Int) * (5851457596629275669151641367190545810872689328547261470850345785608734078867417365889272747438856408334863236009812975169821798972920140569615321929144760642213 : Int) = (14996993302535248184023496879376291158535087347072826215445210197673385134699845997243863751035233297947382683735357933769794941612373740079512180059 : Int) * 1948899944533 * 3002441255665085328712057722234209805550620664489475020826136161820528793969258546350318917262043097187443023092880669640635179809139339649621362961 := rfl
  have hBridge32 : ((-q11EdgeS003G002082E2LogY) * q11EdgeS003G002082E2LogP6) = N3.frac (14996993302535248184023496879376291158535087347072826215445210197673385134699845997243863751035233297947382683735357933769794941612373740079512180059) (5851457596629275669151641367190545810872689328547261470850345785608734078867417365889272747438856408334863236009812975169821798972920140569615321929144760642213) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1948899944533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1948899944533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3798210993800730476588089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-250123311019 : Int) * (-250123311019 : Int) * (3798210993800730476588089 : Int) = (62561670715107406818361 : Int) * 1948899944533 * 1948899944533 := rfl
  have hBridge37 : (q11EdgeS003G002082E2LogY * q11EdgeS003G002082E2LogY) = N3.frac (62561670715107406818361) (3798210993800730476588089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G002082E2LogY ^ 2) = (q11EdgeS003G002082E2LogY * q11EdgeS003G002082E2LogY) := pow_two q11EdgeS003G002082E2LogY
  have hBridge39 : (q11EdgeS003G002082E2LogY ^ 2) = N3.frac (62561670715107406818361) (3798210993800730476588089) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3798210993800730476588089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3798210993800730476588089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3798210993800730476588089 - (62561670715107406818361 : Int) * 1) * (3798210993800730476588089 : Int) = (3735649323085623069769728 : Int) * 1 * 3798210993800730476588089 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G002082E2LogY ^ 2)) = N3.frac (3735649323085623069769728) (3798210993800730476588089) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5851457596629275669151641367190545810872689328547261470850345785608734078867417365889272747438856408334863236009812975169821798972920140569615321929144760642213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3798210993800730476588089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5755076178124292950933300500923752779344579242750641685658415077399616838850237985581605996344782495793020121200252527727938260810810877445633034646255646539776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3735649323085623069769728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (14996993302535248184023496879376291158535087347072826215445210197673385134699845997243863751035233297947382683735357933769794941612373740079512180059 : Int) * 3798210993800730476588089 * (5755076178124292950933300500923752779344579242750641685658415077399616838850237985581605996344782495793020121200252527727938260810810877445633034646255646539776 : Int) = (14996993302535248184023496879376291158535087347072826215445210197673385134699845997243863751035233297947382683735357933769794941612373740079512180059 : Int) * 5851457596629275669151641367190545810872689328547261470850345785608734078867417365889272747438856408334863236009812975169821798972920140569615321929144760642213 * (3735649323085623069769728 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G002082E2LogY) * q11EdgeS003G002082E2LogP6) / ((1 : Rat) - (q11EdgeS003G002082E2LogY ^ 2))) = N3.frac (14996993302535248184023496879376291158535087347072826215445210197673385134699845997243863751035233297947382683735357933769794941612373740079512180059) (5755076178124292950933300500923752779344579242750641685658415077399616838850237985581605996344782495793020121200252527727938260810810877445633034646255646539776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (5755076178124292950933300500923752779344579242750641685658415077399616838850237985581605996344782495793020121200252527727938260810810877445633034646255646539776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2877538089062146475466650250461876389672289621375320842829207538699808419425118992790802998172391247896510060600126263863969130405405438722816517323127823269888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (14996993302535248184023496879376291158535087347072826215445210197673385134699845997243863751035233297947382683735357933769794941612373740079512180059 : Int) * (2877538089062146475466650250461876389672289621375320842829207538699808419425118992790802998172391247896510060600126263863969130405405438722816517323127823269888 : Int) = (14996993302535248184023496879376291158535087347072826215445210197673385134699845997243863751035233297947382683735357933769794941612373740079512180059 : Int) * 1 * 5755076178124292950933300500923752779344579242750641685658415077399616838850237985581605996344782495793020121200252527727938260810810877445633034646255646539776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G002082E2LogY) * q11EdgeS003G002082E2LogP6) / ((1 : Rat) - (q11EdgeS003G002082E2LogY ^ 2)))) = N3.frac (14996993302535248184023496879376291158535087347072826215445210197673385134699845997243863751035233297947382683735357933769794941612373740079512180059) (2877538089062146475466650250461876389672289621375320842829207538699808419425118992790802998172391247896510060600126263863969130405405438722816517323127823269888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS003G002082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS003G002082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS003G002082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS003G002082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((424694158379 : Int) * 1099511627776 - (849388316757 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G002082E2LogUp - q11EdgeS003G002082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (849388316757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (849388316757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (849388316757 : Int) = (1 : Int) * 1099511627776 * (849388316757 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G002082E2LogUp - q11EdgeS003G002082E2LogDown) / q11EdgeS003G002082E2LogDown) = N3.frac (1) (849388316757) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (5338118552500868395275769556315176230882436554370229005293270068915769502619153299235687360572040720716236200412696828259970173500145428405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2877538089062146475466650250461876389672289621375320842829207538699808419425118992790802998172391247896510060600126263863969130405405438722816517323127823269888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (3323556492866779179163981039283467230071494512688495573467734707198278724436012436673377462889111891320469119993145834762884345618243281724853077508212635876720640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1377794674581174669391720996839115973817272834988019340914750569692904843742470516855136255551287233147993411402759013707765078859666665736 : Int) * 2877538089062146475466650250461876389672289621375320842829207538699808419425118992790802998172391247896510060600126263863969130405405438722816517323127823269888 - (14996993302535248184023496879376291158535087347072826215445210197673385134699845997243863751035233297947382683735357933769794941612373740079512180059 : Int) * 5338118552500868395275769556315176230882436554370229005293270068915769502619153299235687360572040720716236200412696828259970173500145428405) * (3323556492866779179163981039283467230071494512688495573467734707198278724436012436673377462889111891320469119993145834762884345618243281724853077508212635876720640 : Int) = (-857826290592345105899087372942768248624285619639678487491789238498389327748348559729265967623863076782309788730930583060078143593245812682328620934092997745908113 : Int) * 5338118552500868395275769556315176230882436554370229005293270068915769502619153299235687360572040720716236200412696828259970173500145428405 * 2877538089062146475466650250461876389672289621375320842829207538699808419425118992790802998172391247896510060600126263863969130405405438722816517323127823269888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G002082E2LogY * q11EdgeS003G002082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G002082E2LogY) * q11EdgeS003G002082E2LogP6) / ((1 : Rat) - (q11EdgeS003G002082E2LogY ^ 2))))) = N3.frac (-857826290592345105899087372942768248624285619639678487491789238498389327748348559729265967623863076782309788730930583060078143593245812682328620934092997745908113) (3323556492866779179163981039283467230071494512688495573467734707198278724436012436673377462889111891320469119993145834762884345618243281724853077508212635876720640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G002082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (3323556492866779179163981039283467230071494512688495573467734707198278724436012436673377462889111891320469119993145834762884345618243281724853077508212635876720640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (316959046637227933803938011101099703795575572270249898287557097167804596370316737811410661972914876110121643065752585865295824586700752422795589209386123264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-857826290592345105899087372942768248624285619639678487491789238498389327748348559729265967623863076782309788730930583060078143593245812682328620934092997745908113 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 3323556492866779179163981039283467230071494512688495573467734707198278724436012436673377462889111891320469119993145834762884345618243281724853077508212635876720640) * (316959046637227933803938011101099703795575572270249898287557097167804596370316737811410661972914876110121643065752585865295824586700752422795589209386123264000000000000000000000 : Int) = (-521207229186721901976826377631043258106398906865995513554875666325783028494390717128952502190445818448058340334789126628142268965445474470529068746034262751998034781632024091329 : Int) * 3323556492866779179163981039283467230071494512688495573467734707198278724436012436673377462889111891320469119993145834762884345618243281724853077508212635876720640 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G002082E2LogY * q11EdgeS003G002082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G002082E2LogY) * q11EdgeS003G002082E2LogP6) / ((1 : Rat) - (q11EdgeS003G002082E2LogY ^ 2))))) + ((q11EdgeS003G002082E2LogK : Rat) * L2.hi)) = N3.frac (-521207229186721901976826377631043258106398906865995513554875666325783028494390717128952502190445818448058340334789126628142268965445474470529068746034262751998034781632024091329) (316959046637227933803938011101099703795575572270249898287557097167804596370316737811410661972914876110121643065752585865295824586700752422795589209386123264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (5338118552500868395275769556315176230882436554370229005293270068915769502619153299235687360572040720716236200412696828259970173500145428405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2877538089062146475466650250461876389672289621375320842829207538699808419425118992790802998172391247896510060600126263863969130405405438722816517323127823269888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (3323556492866779179163981039283467230071494512688495573467734707198278724436012436673377462889111891320469119993145834762884345618243281724853077508212635876720640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1377794674581174669391720996839115973817272834988019340914750569692904843742470516855136255551287233147993411402759013707765078859666665736 : Int) * 2877538089062146475466650250461876389672289621375320842829207538699808419425118992790802998172391247896510060600126263863969130405405438722816517323127823269888 + (14996993302535248184023496879376291158535087347072826215445210197673385134699845997243863751035233297947382683735357933769794941612373740079512180059 : Int) * 5338118552500868395275769556315176230882436554370229005293270068915769502619153299235687360572040720716236200412696828259970173500145428405) * (3323556492866779179163981039283467230071494512688495573467734707198278724436012436673377462889111891320469119993145834762884345618243281724853077508212635876720640 : Int) = (-857826290557702051370230949637673970832926387063462435720051009940710892191723040068109323370229751517418399812672129060649466766237586367204037594509324609971823 : Int) * 5338118552500868395275769556315176230882436554370229005293270068915769502619153299235687360572040720716236200412696828259970173500145428405 * 2877538089062146475466650250461876389672289621375320842829207538699808419425118992790802998172391247896510060600126263863969130405405438722816517323127823269888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G002082E2LogY * q11EdgeS003G002082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G002082E2LogY) * q11EdgeS003G002082E2LogP6) / ((1 : Rat) - (q11EdgeS003G002082E2LogY ^ 2))))) = N3.frac (-857826290557702051370230949637673970832926387063462435720051009940710892191723040068109323370229751517418399812672129060649466766237586367204037594509324609971823) (3323556492866779179163981039283467230071494512688495573467734707198278724436012436673377462889111891320469119993145834762884345618243281724853077508212635876720640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (3323556492866779179163981039283467230071494512688495573467734707198278724436012436673377462889111891320469119993145834762884345618243281724853077508212635876720640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (849388316757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (3323556492866779179163981039283467230071494512688495573467734707198278724436012436673377462889111891320469119993145834762884345618243281724853077508212635876720640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-857826290557702051370230949637673970832926387063462435720051009940710892191723040068109323370229751517418399812672129060649466766237586367204037594509324609971823 : Int) * 849388316757 + (1 : Int) * 3323556492866779179163981039283467230071494512688495573467734707198278724436012436673377462889111891320469119993145834762884345618243281724853077508212635876720640) * (3323556492866779179163981039283467230071494512688495573467734707198278724436012436673377462889111891320469119993145834762884345618243281724853077508212635876720640 : Int) = (-857826290553789169090949953154378494584076277251389200908861239793934963729235335117935721277271410566423204122439552347777558997825511618426468234937120331720303 : Int) * 3323556492866779179163981039283467230071494512688495573467734707198278724436012436673377462889111891320469119993145834762884345618243281724853077508212635876720640 * 849388316757 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G002082E2LogY * q11EdgeS003G002082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G002082E2LogY) * q11EdgeS003G002082E2LogP6) / ((1 : Rat) - (q11EdgeS003G002082E2LogY ^ 2))))) + ((q11EdgeS003G002082E2LogUp - q11EdgeS003G002082E2LogDown) / q11EdgeS003G002082E2LogDown)) = N3.frac (-857826290553789169090949953154378494584076277251389200908861239793934963729235335117935721277271410566423204122439552347777558997825511618426468234937120331720303) (3323556492866779179163981039283467230071494512688495573467734707198278724436012436673377462889111891320469119993145834762884345618243281724853077508212635876720640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G002082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (3323556492866779179163981039283467230071494512688495573467734707198278724436012436673377462889111891320469119993145834762884345618243281724853077508212635876720640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (316959046637227933803938011101099703795575572270249898287557097167804596370316737811410661972914876110121643065752585865295824586700752422795589209386123264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-857826290553789169090949953154378494584076277251389200908861239793934963729235335117935721277271410566423204122439552347777558997825511618426468234937120331720303 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 3323556492866779179163981039283467230071494512688495573467734707198278724436012436673377462889111891320469119993145834762884345618243281724853077508212635876720640) * (316959046637227933803938011101099703795575572270249898287557097167804596370316737811410661972914876110121643065752585865295824586700752422795589209386123264000000000000000000000 : Int) = (-521207229183044921308302156899868473217317208976013650433550079269639138574532862855563944394400163093631637879815023225533252276582998814646431589510332776713695243533076063551 : Int) * 3323556492866779179163981039283467230071494512688495573467734707198278724436012436673377462889111891320469119993145834762884345618243281724853077508212635876720640 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G002082E2LogY * q11EdgeS003G002082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G002082E2LogY) * q11EdgeS003G002082E2LogP6) / ((1 : Rat) - (q11EdgeS003G002082E2LogY ^ 2))))) + ((q11EdgeS003G002082E2LogUp - q11EdgeS003G002082E2LogDown) / q11EdgeS003G002082E2LogDown)) + ((q11EdgeS003G002082E2LogK : Rat) * L2.lo)) = N3.frac (-521207229183044921308302156899868473217317208976013650433550079269639138574532862855563944394400163093631637879815023225533252276582998814646431589510332776713695243533076063551) (316959046637227933803938011101099703795575572270249898287557097167804596370316737811410661972914876110121643065752585865295824586700752422795589209386123264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (316959046637227933803938011101099703795575572270249898287557097167804596370316737811410661972914876110121643065752585865295824586700752422795589209386123264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1808036132907 : Int) * 316959046637227933803938011101099703795575572270249898287557097167804596370316737811410661972914876110121643065752585865295824586700752422795589209386123264000000000000000000000 ≤ (-521207229186721901976826377631043258106398906865995513554875666325783028494390717128952502190445818448058340334789126628142268965445474470529068746034262751998034781632024091329 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 151760849218781219535097995958438253958379010910399256085537706744955279479828950812684379880138321851267856910838700205278820074480071397484430513544029342708485493203922845696 rfl
  have hInt115 : (-521207229186721901976826377631043258106398906865995513554875666325783028494390717128952502190445818448058340334789126628142268965445474470529068746034262751998034781632024091329 : Int) * 1099511627776 < ((-1808036132907 : Int)+1) * 316959046637227933803938011101099703795575572270249898287557097167804596370316737811410661972914876110121643065752585865295824586700752422795589209386123264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 165198197418446714268840015142661449837196561359850642202019390422849316890487786998726282092776554258853786154913885660017004512220681025311158695842093921291514506796077154303 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G002082E2LogY * q11EdgeS003G002082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G002082E2LogY) * q11EdgeS003G002082E2LogP6) / ((1 : Rat) - (q11EdgeS003G002082E2LogY ^ 2))))) + ((q11EdgeS003G002082E2LogK : Rat) * L2.hi))) = N3.frac (-1808036132907) 1099511627776 := root129_rdn_cert (-1808036132907 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (316959046637227933803938011101099703795575572270249898287557097167804596370316737811410661972914876110121643065752585865295824586700752422795589209386123264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1808036132893 : Int)-1) * 316959046637227933803938011101099703795575572270249898287557097167804596370316737811410661972914876110121643065752585865295824586700752422795589209386123264000000000000000000000 < (-521207229183044921308302156899868473217317208976013650433550079269639138574532862855563944394400163093631637879815023225533252276582998814646431589510332776713695243533076063551 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74176243084768703899816493805007361479719455043070981326859751022963065337762260927559308990638755968278277184835308822363438652061899886348115813048040886958800068617567207423 rfl
  have hInt119 : (-521207229183044921308302156899868473217317208976013650433550079269639138574532862855563944394400163093631637879815023225533252276582998814646431589510332776713695243533076063551 : Int) * 1099511627776 ≤ (-1808036132893 : Int) * 316959046637227933803938011101099703795575572270249898287557097167804596370316737811410661972914876110121643065752585865295824586700752422795589209386123264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 242782803552459229904121517296092342315856117227178916960697346144841531032554476883851352982276120141843365880917277042932385934638852536447473396338082377041199931382432792576 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G002082E2LogY * q11EdgeS003G002082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G002082E2LogY) * q11EdgeS003G002082E2LogP6) / ((1 : Rat) - (q11EdgeS003G002082E2LogY ^ 2))))) + ((q11EdgeS003G002082E2LogUp - q11EdgeS003G002082E2LogDown) / q11EdgeS003G002082E2LogDown)) + ((q11EdgeS003G002082E2LogK : Rat) * L2.lo))) = N3.frac (-1808036132893) 1099511627776 := root129_rup_cert (-1808036132893 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G002082E2LogPositive.lo = N3.frac (-1808036132907) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G002082E2LogPositive.hi = N3.frac (-1808036132893) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1808036132907 : Int) * 1099511627776 = (-1808036132907 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G002082E2LogY * q11EdgeS003G002082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G002082E2LogY) * q11EdgeS003G002082E2LogP6) / ((1 : Rat) - (q11EdgeS003G002082E2LogY ^ 2))))) + ((q11EdgeS003G002082E2LogK : Rat) * L2.hi))) = q11EdgeS003G002082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1808036132893 : Int) * 1099511627776 = (-1808036132893 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G002082E2LogY * q11EdgeS003G002082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G002082E2LogY) * q11EdgeS003G002082E2LogP6) / ((1 : Rat) - (q11EdgeS003G002082E2LogY ^ 2))))) + ((q11EdgeS003G002082E2LogUp - q11EdgeS003G002082E2LogDown) / q11EdgeS003G002082E2LogDown)) + ((q11EdgeS003G002082E2LogK : Rat) * L2.lo))) = q11EdgeS003G002082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G002082E2LogValue : QI := ⟨((-1808036132907 : Rat) / 1099511627776), ((-1808036132893 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G002082E2LogValue_exact : logI q11EdgeS003G002082E2LogArgument = q11EdgeS003G002082E2LogValue := by
  refine q11LogI082_exact q11EdgeS003G002082E2LogArgument q11EdgeS003G002082E2LogK q11EdgeS003G002082E2LogPositive q11EdgeS003G002082E2LogValue q11EdgeS003G002082E2LogK_exact q11EdgeS003G002082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082E2LogArgument = N3.frac (4914343435404212745226765521378851298651281) (25445971617497494354832848259288682025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25445971617497494354832848259288682025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25445971617497494354832848259288682024999999 rfl
  have hInt7 : (0 : Int) * 25445971617497494354832848259288682025000000 < (4914343435404212745226765521378851298651281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4914343435404212745226765521378851298651280 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G002082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G002082E2LogPositive.lo = N3.frac (-1808036132907) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G002082E2LogPositive.hi = N3.frac (-1808036132893) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G002082E2LogValue.lo = N3.frac (-1808036132907) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G002082E2LogValue.hi = N3.frac (-1808036132893) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-1808036132907 : Int) * 1099511627776 = (-1808036132907 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G002082E2LogPositive.lo = q11EdgeS003G002082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-1808036132893 : Int) * 1099511627776 = (-1808036132893 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G002082E2LogPositive.hi = q11EdgeS003G002082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G002082E2AtanMagnitude : Rat := ((1936531065120221338409 : Rat) / 1078976769550000000000)
def q11EdgeS003G002082E2AtanReduced : Rat := ((1078976769550000000000 : Rat) / 1936531065120221338409)
def q11EdgeS003G002082E2AtanRatio : Rat := ((221422473979778661591 : Rat) / 4952038899790442676818)
def q11EdgeS003G002082E2AtanDown : Rat := ((6145362287 : Rat) / 137438953472)
def q11EdgeS003G002082E2AtanUp : Rat := ((49162898297 : Rat) / 1099511627776)
def q11EdgeS003G002082E2AtanIndex : Nat := 2
theorem q11EdgeS003G002082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G002082E2AtanArgument = q11EdgeS003G002082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS003G002082E2AtanArgument = N3.frac (1936531065120221338409) (1078976769550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1078976769550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1078976769549999999999 rfl
  have hInt5 : (0 : Int) * 1078976769550000000000 ≤ (1936531065120221338409 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1936531065120221338409 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G002082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G002082E2AtanMagnitude = N3.frac (1936531065120221338409) (1078976769550000000000) := rfl
  have hInt8 : (1078976769550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1078976769550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1936531065120221338409 : Int) * 1078976769550000000000 = (1936531065120221338409 : Int) * 1078976769550000000000 := rfl
  have hBridge11 : q11EdgeS003G002082E2AtanArgument = q11EdgeS003G002082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G002082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS003G002082E2AtanMagnitude = q11EdgeS003G002082E2AtanReduced := by
  have hBridge1 : q11EdgeS003G002082E2AtanMagnitude = N3.frac (1936531065120221338409) (1078976769550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1078976769550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1078976769549999999999 rfl
  have hInt5 : (1 : Int) * 1078976769550000000000 < (1936531065120221338409 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 857554295570221338408 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G002082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1078976769550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1936531065120221338409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1936531065120221338409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1078976769550000000000 * (1936531065120221338409 : Int) = (1078976769550000000000 : Int) * 1 * (1936531065120221338409 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G002082E2AtanMagnitude) = N3.frac (1078976769550000000000) (1936531065120221338409) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G002082E2AtanReduced = N3.frac (1078976769550000000000) (1936531065120221338409) := rfl
  have hInt14 : (1936531065120221338409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1936531065120221338409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1078976769550000000000 : Int) * 1936531065120221338409 = (1078976769550000000000 : Int) * 1936531065120221338409 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G002082E2AtanMagnitude) = q11EdgeS003G002082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G002082E2AtanIndex_exact : atIdx q11EdgeS003G002082E2AtanReduced = q11EdgeS003G002082E2AtanIndex := by
  have hBridge1 : q11EdgeS003G002082E2AtanReduced = N3.frac (1078976769550000000000) (1936531065120221338409) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1936531065120221338409 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1936531065120221338408 rfl
  have hInt12 : (1 : Int) * 1936531065120221338409 ≤ (1078976769550000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6695283091279778661591 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G002082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (1936531065120221338409 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1936531065120221338408 rfl
  have hInt24 : (3 : Int) * 1936531065120221338409 ≤ (1078976769550000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2822220961039335984773 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS003G002082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (1936531065120221338409 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1936531065120221338408 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (1078976769550000000000 : Int) * 8 < (5 : Int) * 1936531065120221338409 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1050841169201106692044 rfl
  have hBridge37 : q11EdgeS003G002082E2AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS003G002082E2AtanIndex]
theorem q11EdgeS003G002082E2AtanRatio_exact : (q11EdgeS003G002082E2AtanReduced - (q11EdgeS003G002082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS003G002082E2AtanReduced * ((q11EdgeS003G002082E2AtanIndex : Rat) / 4)) = q11EdgeS003G002082E2AtanRatio := by
  have hBridge1 : q11EdgeS003G002082E2AtanReduced = N3.frac (1078976769550000000000) (1936531065120221338409) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS003G002082E2AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS003G002082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS003G002082E2AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G002082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1936531065120221338409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3873062130240442676818 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1078976769550000000000 : Int) * 2 - (1 : Int) * 1936531065120221338409) * (3873062130240442676818 : Int) = (221422473979778661591 : Int) * 1936531065120221338409 * 2 := rfl
  have hBridge16 : (q11EdgeS003G002082E2AtanReduced - ((q11EdgeS003G002082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (221422473979778661591) (3873062130240442676818) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1936531065120221338409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1936531065120221338409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1078976769550000000000 : Int) * (1 : Int) * (1936531065120221338409 : Int) = (539488384775000000000 : Int) * 1936531065120221338409 * 2 := rfl
  have hBridge22 : (q11EdgeS003G002082E2AtanReduced * ((q11EdgeS003G002082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (539488384775000000000) (1936531065120221338409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1936531065120221338409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1936531065120221338409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1936531065120221338409 + (539488384775000000000 : Int) * 1) * (1936531065120221338409 : Int) = (2476019449895221338409 : Int) * 1 * 1936531065120221338409 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G002082E2AtanReduced * ((q11EdgeS003G002082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2476019449895221338409) (1936531065120221338409) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3873062130240442676818 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1936531065120221338409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4952038899790442676818 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2476019449895221338409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (221422473979778661591 : Int) * 1936531065120221338409 * (4952038899790442676818 : Int) = (221422473979778661591 : Int) * 3873062130240442676818 * (2476019449895221338409 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G002082E2AtanReduced - ((q11EdgeS003G002082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G002082E2AtanReduced * ((q11EdgeS003G002082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (221422473979778661591) (4952038899790442676818) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G002082E2AtanRatio = N3.frac (221422473979778661591) (4952038899790442676818) := rfl
  have hInt35 : (4952038899790442676818 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4952038899790442676818 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (221422473979778661591 : Int) * 4952038899790442676818 = (221422473979778661591 : Int) * 4952038899790442676818 := rfl
  have hBridge38 : ((q11EdgeS003G002082E2AtanReduced - ((q11EdgeS003G002082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G002082E2AtanReduced * ((q11EdgeS003G002082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G002082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G002082E2AtanDown_exact : rdn q11EdgeS003G002082E2AtanRatio = q11EdgeS003G002082E2AtanDown := by
  have hBridge1 : q11EdgeS003G002082E2AtanRatio = N3.frac (221422473979778661591) (4952038899790442676818) := rfl
  have hInt2 : 0 < (4952038899790442676818 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (49162898296 : Int) * 4952038899790442676818 ≤ (221422473979778661591 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3462172080889729049488 rfl
  have hInt4 : (221422473979778661591 : Int) * 1099511627776 < ((49162898296 : Int)+1) * 4952038899790442676818 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1489866818900713627329 rfl
  have hBridge5 : (rdn q11EdgeS003G002082E2AtanRatio) = N3.frac (49162898296) 1099511627776 := root129_rdn_cert (49162898296 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G002082E2AtanDown = N3.frac (6145362287) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (49162898296 : Int) * 137438953472 = (6145362287 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G002082E2AtanRatio) = q11EdgeS003G002082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G002082E2AtanUp_exact : rup q11EdgeS003G002082E2AtanRatio = q11EdgeS003G002082E2AtanUp := by
  have hBridge1 : q11EdgeS003G002082E2AtanRatio = N3.frac (221422473979778661591) (4952038899790442676818) := rfl
  have hInt2 : 0 < (4952038899790442676818 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((49162898297 : Int)-1) * 4952038899790442676818 < (221422473979778661591 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3462172080889729049487 rfl
  have hInt4 : (221422473979778661591 : Int) * 1099511627776 ≤ (49162898297 : Int) * 4952038899790442676818 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1489866818900713627330 rfl
  have hBridge5 : (rup q11EdgeS003G002082E2AtanRatio) = N3.frac (49162898297) 1099511627776 := root129_rup_cert (49162898297 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G002082E2AtanUp = N3.frac (49162898297) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (49162898297 : Int) * 1099511627776 = (49162898297 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G002082E2AtanRatio) = q11EdgeS003G002082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G002082E2AtanH0 : Rat := ((8327458144509814316414066038271172938714413669163314883443686462320049462504667641034415240375815952909287345475557 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS003G002082E2AtanH1 : Rat := ((146872390654947394503614681919942806371915615878010902546368367980477294364592814291772198587 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS003G002082E2AtanH2 : Rat := ((4664150904815635070590816134105865995262380444427332067507270349727397 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS003G002082E2AtanH3 : Rat := ((35269540779895151406287565822512400307430199295 : Rat) / (693 * 2 ^ 148))
def q11EdgeS003G002082E2AtanH4 : Rat := ((207444235947518052569303 : Rat) / (99 * 2 ^ 74))
def q11EdgeS003G002082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G002082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G002082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G002082E2AtanP1 : Rat := ((37765477638481870369 : Rat) / (1 * 2 ^ 74))
def q11EdgeS003G002082E2AtanP2 : Rat := ((1426231301262674188334000815896520196161 : Rat) / (1 * 2 ^ 148))
def q11EdgeS003G002082E2AtanP3 : Rat := ((53862306315138421827026303264873068858535976200458053453409 : Rat) / (1 * 2 ^ 222))
def q11EdgeS003G002082E2AtanP4 : Rat := ((2034135724701420899802439741599237091812424885045923962703216204554557919137921 : Rat) / (1 * 2 ^ 296))
def q11EdgeS003G002082E2AtanP5 : Rat := ((76820107224848624950572832783020600414086973914306702074658519565638131876154452068437460154162849 : Rat) / (1 * 2 ^ 370))
def q11EdgeS003G002082E2AtanP6 : Rat := ((2901148041585800316920964544631552928726064587203976728392224872050181108941093711352350955172763878697779910933721281 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS003G002082E2AtanH6_exact : hsum (-q11EdgeS003G002082E2AtanDown ^ 2) 6 0 = q11EdgeS003G002082E2AtanH6 := by
  have hBridge1 : q11EdgeS003G002082E2AtanDown = N3.frac (6145362287) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6145362287 : Int) * (6145362287 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (37765477638481870369 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G002082E2AtanDown * q11EdgeS003G002082E2AtanDown) = N3.frac (37765477638481870369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082E2AtanDown ^ 2) = (q11EdgeS003G002082E2AtanDown * q11EdgeS003G002082E2AtanDown) := pow_two q11EdgeS003G002082E2AtanDown
  have hBridge8 : (q11EdgeS003G002082E2AtanDown ^ 2) = N3.frac (37765477638481870369) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082E2AtanDown ^ 2)) = N3.frac (-37765477638481870369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (37765477638481870369) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G002082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G002082E2AtanH5_exact : hsum (-q11EdgeS003G002082E2AtanDown ^ 2) 5 1 = q11EdgeS003G002082E2AtanH5 := by
  have hBridge1 : q11EdgeS003G002082E2AtanDown = N3.frac (6145362287) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6145362287 : Int) * (6145362287 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (37765477638481870369 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G002082E2AtanDown * q11EdgeS003G002082E2AtanDown) = N3.frac (37765477638481870369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082E2AtanDown ^ 2) = (q11EdgeS003G002082E2AtanDown * q11EdgeS003G002082E2AtanDown) := pow_two q11EdgeS003G002082E2AtanDown
  have hBridge8 : (q11EdgeS003G002082E2AtanDown ^ 2) = N3.frac (37765477638481870369) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082E2AtanDown ^ 2)) = N3.frac (-37765477638481870369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (37765477638481870369) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-37765477638481870369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G002082E2AtanDown ^ 2)) * q11EdgeS003G002082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G002082E2AtanDown ^ 2)) * q11EdgeS003G002082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G002082E2AtanDown ^ 2)) * q11EdgeS003G002082E2AtanH6)) = q11EdgeS003G002082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082E2AtanDown ^ 2) 5 0 q11EdgeS003G002082E2AtanH6 q11EdgeS003G002082E2AtanH5 q11EdgeS003G002082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c3ea46e995842124 : q11EdgeS003G002082E2AtanH4 = N3.frac (207444235947518052569303) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS003G002082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082E2AtanH4_exact : hsum (-q11EdgeS003G002082E2AtanDown ^ 2) 4 2 = q11EdgeS003G002082E2AtanH4 := by
  have hBridge1 : q11EdgeS003G002082E2AtanDown = N3.frac (6145362287) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6145362287 : Int) * (6145362287 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (37765477638481870369 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G002082E2AtanDown * q11EdgeS003G002082E2AtanDown) = N3.frac (37765477638481870369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082E2AtanDown ^ 2) = (q11EdgeS003G002082E2AtanDown * q11EdgeS003G002082E2AtanDown) := pow_two q11EdgeS003G002082E2AtanDown
  have hBridge8 : (q11EdgeS003G002082E2AtanDown ^ 2) = N3.frac (37765477638481870369) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082E2AtanDown ^ 2)) = N3.frac (-37765477638481870369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (37765477638481870369) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082E2AtanH4 = N3.frac (207444235947518052569303) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_c3ea46e995842124
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-37765477638481870369 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-37765477638481870369 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G002082E2AtanDown ^ 2)) * q11EdgeS003G002082E2AtanH5) = N3.frac (-37765477638481870369) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-37765477638481870369 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207444235947518052569303 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G002082E2AtanDown ^ 2)) * q11EdgeS003G002082E2AtanH5)) = N3.frac (207444235947518052569303) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207444235947518052569303 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207444235947518052569303 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G002082E2AtanDown ^ 2)) * q11EdgeS003G002082E2AtanH5)) = q11EdgeS003G002082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082E2AtanDown ^ 2) 4 1 q11EdgeS003G002082E2AtanH5 q11EdgeS003G002082E2AtanH4 q11EdgeS003G002082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f8d083a354173d75 : q11EdgeS003G002082E2AtanH3 = N3.frac (35269540779895151406287565822512400307430199295) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS003G002082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082E2AtanH3_exact : hsum (-q11EdgeS003G002082E2AtanDown ^ 2) 3 3 = q11EdgeS003G002082E2AtanH3 := by
  have hBridge1 : q11EdgeS003G002082E2AtanDown = N3.frac (6145362287) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6145362287 : Int) * (6145362287 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (37765477638481870369 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G002082E2AtanDown * q11EdgeS003G002082E2AtanDown) = N3.frac (37765477638481870369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082E2AtanDown ^ 2) = (q11EdgeS003G002082E2AtanDown * q11EdgeS003G002082E2AtanDown) := pow_two q11EdgeS003G002082E2AtanDown
  have hBridge8 : (q11EdgeS003G002082E2AtanDown ^ 2) = N3.frac (37765477638481870369) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082E2AtanDown ^ 2)) = N3.frac (-37765477638481870369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (37765477638481870369) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082E2AtanH3 = N3.frac (35269540779895151406287565822512400307430199295) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_f8d083a354173d75
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082E2AtanH4 = N3.frac (207444235947518052569303) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_c3ea46e995842124
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-37765477638481870369 : Int) * (207444235947518052569303 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-7834230653907949986430274480372045434682807 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G002082E2AtanDown ^ 2)) * q11EdgeS003G002082E2AtanH4) = N3.frac (-7834230653907949986430274480372045434682807) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-7834230653907949986430274480372045434682807 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35269540779895151406287565822512400307430199295 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G002082E2AtanDown ^ 2)) * q11EdgeS003G002082E2AtanH4)) = N3.frac (35269540779895151406287565822512400307430199295) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35269540779895151406287565822512400307430199295 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35269540779895151406287565822512400307430199295 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G002082E2AtanDown ^ 2)) * q11EdgeS003G002082E2AtanH4)) = q11EdgeS003G002082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082E2AtanDown ^ 2) 3 2 q11EdgeS003G002082E2AtanH4 q11EdgeS003G002082E2AtanH3 q11EdgeS003G002082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5044e5a013aa82bd : q11EdgeS003G002082E2AtanH2 = N3.frac (4664150904815635070590816134105865995262380444427332067507270349727397) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS003G002082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082E2AtanH2_exact : hsum (-q11EdgeS003G002082E2AtanDown ^ 2) 2 4 = q11EdgeS003G002082E2AtanH2 := by
  have hBridge1 : q11EdgeS003G002082E2AtanDown = N3.frac (6145362287) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6145362287 : Int) * (6145362287 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (37765477638481870369 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G002082E2AtanDown * q11EdgeS003G002082E2AtanDown) = N3.frac (37765477638481870369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082E2AtanDown ^ 2) = (q11EdgeS003G002082E2AtanDown * q11EdgeS003G002082E2AtanDown) := pow_two q11EdgeS003G002082E2AtanDown
  have hBridge8 : (q11EdgeS003G002082E2AtanDown ^ 2) = N3.frac (37765477638481870369) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082E2AtanDown ^ 2)) = N3.frac (-37765477638481870369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (37765477638481870369) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082E2AtanH2 = N3.frac (4664150904815635070590816134105865995262380444427332067507270349727397) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_5044e5a013aa82bd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082E2AtanH3 = N3.frac (35269540779895151406287565822512400307430199295) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_f8d083a354173d75
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-37765477638481870369 : Int) * (35269540779895151406287565822512400307430199295 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-1331971053642654767048845944057003789050965355564422968786025189855 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G002082E2AtanDown ^ 2)) * q11EdgeS003G002082E2AtanH3) = N3.frac (-1331971053642654767048845944057003789050965355564422968786025189855) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-1331971053642654767048845944057003789050965355564422968786025189855 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4664150904815635070590816134105865995262380444427332067507270349727397 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G002082E2AtanDown ^ 2)) * q11EdgeS003G002082E2AtanH3)) = N3.frac (4664150904815635070590816134105865995262380444427332067507270349727397) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4664150904815635070590816134105865995262380444427332067507270349727397 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4664150904815635070590816134105865995262380444427332067507270349727397 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G002082E2AtanDown ^ 2)) * q11EdgeS003G002082E2AtanH3)) = q11EdgeS003G002082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082E2AtanDown ^ 2) 2 3 q11EdgeS003G002082E2AtanH3 q11EdgeS003G002082E2AtanH2 q11EdgeS003G002082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_cff1123b5561514e : q11EdgeS003G002082E2AtanH1 = N3.frac (146872390654947394503614681919942806371915615878010902546368367980477294364592814291772198587) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS003G002082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082E2AtanH1_exact : hsum (-q11EdgeS003G002082E2AtanDown ^ 2) 1 5 = q11EdgeS003G002082E2AtanH1 := by
  have hBridge1 : q11EdgeS003G002082E2AtanDown = N3.frac (6145362287) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6145362287 : Int) * (6145362287 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (37765477638481870369 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G002082E2AtanDown * q11EdgeS003G002082E2AtanDown) = N3.frac (37765477638481870369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082E2AtanDown ^ 2) = (q11EdgeS003G002082E2AtanDown * q11EdgeS003G002082E2AtanDown) := pow_two q11EdgeS003G002082E2AtanDown
  have hBridge8 : (q11EdgeS003G002082E2AtanDown ^ 2) = N3.frac (37765477638481870369) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082E2AtanDown ^ 2)) = N3.frac (-37765477638481870369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (37765477638481870369) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082E2AtanH1 = N3.frac (146872390654947394503614681919942806371915615878010902546368367980477294364592814291772198587) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_cff1123b5561514e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082E2AtanH2 = N3.frac (4664150904815635070590816134105865995262380444427332067507270349727397) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_5044e5a013aa82bd
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-37765477638481870369 : Int) * (4664150904815635070590816134105865995262380444427332067507270349727397 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-176143886698319848888741212109179628987258789748870546428020707292105712073054185841799493 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G002082E2AtanDown ^ 2)) * q11EdgeS003G002082E2AtanH2) = N3.frac (-176143886698319848888741212109179628987258789748870546428020707292105712073054185841799493) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-176143886698319848888741212109179628987258789748870546428020707292105712073054185841799493 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (146872390654947394503614681919942806371915615878010902546368367980477294364592814291772198587 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G002082E2AtanDown ^ 2)) * q11EdgeS003G002082E2AtanH2)) = N3.frac (146872390654947394503614681919942806371915615878010902546368367980477294364592814291772198587) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (146872390654947394503614681919942806371915615878010902546368367980477294364592814291772198587 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (146872390654947394503614681919942806371915615878010902546368367980477294364592814291772198587 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G002082E2AtanDown ^ 2)) * q11EdgeS003G002082E2AtanH2)) = q11EdgeS003G002082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082E2AtanDown ^ 2) 1 4 q11EdgeS003G002082E2AtanH2 q11EdgeS003G002082E2AtanH1 q11EdgeS003G002082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1fa5d358d99dbf8d : q11EdgeS003G002082E2AtanH0 = N3.frac (8327458144509814316414066038271172938714413669163314883443686462320049462504667641034415240375815952909287345475557) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS003G002082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082E2AtanH0_exact : hsum (-q11EdgeS003G002082E2AtanDown ^ 2) 0 6 = q11EdgeS003G002082E2AtanH0 := by
  have hBridge1 : q11EdgeS003G002082E2AtanDown = N3.frac (6145362287) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6145362287 : Int) * (6145362287 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (37765477638481870369 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G002082E2AtanDown * q11EdgeS003G002082E2AtanDown) = N3.frac (37765477638481870369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082E2AtanDown ^ 2) = (q11EdgeS003G002082E2AtanDown * q11EdgeS003G002082E2AtanDown) := pow_two q11EdgeS003G002082E2AtanDown
  have hBridge8 : (q11EdgeS003G002082E2AtanDown ^ 2) = N3.frac (37765477638481870369) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082E2AtanDown ^ 2)) = N3.frac (-37765477638481870369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (37765477638481870369) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082E2AtanH0 = N3.frac (8327458144509814316414066038271172938714413669163314883443686462320049462504667641034415240375815952909287345475557) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_1fa5d358d99dbf8d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082E2AtanH1 = N3.frac (146872390654947394503614681919942806371915615878010902546368367980477294364592814291772198587) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_cff1123b5561514e
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-37765477638481870369 : Int) * (146872390654947394503614681919942806371915615878010902546368367980477294364592814291772198587 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-5546705984989789454273436032881128338888123571229349005095071231673312045981453725742997733084968440503058968603 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G002082E2AtanDown ^ 2)) * q11EdgeS003G002082E2AtanH1) = N3.frac (-5546705984989789454273436032881128338888123571229349005095071231673312045981453725742997733084968440503058968603) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-5546705984989789454273436032881128338888123571229349005095071231673312045981453725742997733084968440503058968603 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8327458144509814316414066038271172938714413669163314883443686462320049462504667641034415240375815952909287345475557 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G002082E2AtanDown ^ 2)) * q11EdgeS003G002082E2AtanH1)) = N3.frac (8327458144509814316414066038271172938714413669163314883443686462320049462504667641034415240375815952909287345475557) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8327458144509814316414066038271172938714413669163314883443686462320049462504667641034415240375815952909287345475557 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8327458144509814316414066038271172938714413669163314883443686462320049462504667641034415240375815952909287345475557 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G002082E2AtanDown ^ 2)) * q11EdgeS003G002082E2AtanH1)) = q11EdgeS003G002082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082E2AtanDown ^ 2) 0 5 q11EdgeS003G002082E2AtanH1 q11EdgeS003G002082E2AtanH0 q11EdgeS003G002082E2AtanH1_exact hBridge33
theorem q11EdgeS003G002082E2AtanP0_exact : (q11EdgeS003G002082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G002082E2AtanP0 := by
  have hBridge1 : q11EdgeS003G002082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G002082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b07c7f76789abf41 : q11EdgeS003G002082E2AtanP1 = N3.frac (37765477638481870369) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS003G002082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082E2AtanP1_exact : (q11EdgeS003G002082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G002082E2AtanP1 := by
  have hBridge1 : q11EdgeS003G002082E2AtanP1 = N3.frac (37765477638481870369) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_b07c7f76789abf41
  have hBridge2 : q11EdgeS003G002082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G002082E2AtanDown = N3.frac (6145362287) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6145362287 : Int) * (6145362287 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (37765477638481870369 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G002082E2AtanDown * q11EdgeS003G002082E2AtanDown) = N3.frac (37765477638481870369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082E2AtanDown ^ 2) = (q11EdgeS003G002082E2AtanDown * q11EdgeS003G002082E2AtanDown) := pow_two q11EdgeS003G002082E2AtanDown
  have hBridge10 : (q11EdgeS003G002082E2AtanDown ^ 2) = N3.frac (37765477638481870369) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (37765477638481870369 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (37765477638481870369 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082E2AtanP0 * (q11EdgeS003G002082E2AtanDown ^ 2)) = N3.frac (37765477638481870369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (37765477638481870369 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (37765477638481870369 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082E2AtanP0 * (q11EdgeS003G002082E2AtanDown ^ 2)) = q11EdgeS003G002082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082E2AtanDown ^ 2) 0 q11EdgeS003G002082E2AtanP0 q11EdgeS003G002082E2AtanP1 q11EdgeS003G002082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8b31d0e2cbb3a033 : q11EdgeS003G002082E2AtanP2 = N3.frac (1426231301262674188334000815896520196161) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS003G002082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082E2AtanP2_exact : (q11EdgeS003G002082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G002082E2AtanP2 := by
  have hBridge1 : q11EdgeS003G002082E2AtanP2 = N3.frac (1426231301262674188334000815896520196161) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_8b31d0e2cbb3a033
  have hBridge2 : q11EdgeS003G002082E2AtanP1 = N3.frac (37765477638481870369) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_b07c7f76789abf41
  have hBridge3 : q11EdgeS003G002082E2AtanDown = N3.frac (6145362287) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6145362287 : Int) * (6145362287 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (37765477638481870369 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G002082E2AtanDown * q11EdgeS003G002082E2AtanDown) = N3.frac (37765477638481870369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082E2AtanDown ^ 2) = (q11EdgeS003G002082E2AtanDown * q11EdgeS003G002082E2AtanDown) := pow_two q11EdgeS003G002082E2AtanDown
  have hBridge10 : (q11EdgeS003G002082E2AtanDown ^ 2) = N3.frac (37765477638481870369) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (37765477638481870369 : Int) * (37765477638481870369 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (1426231301262674188334000815896520196161 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082E2AtanP1 * (q11EdgeS003G002082E2AtanDown ^ 2)) = N3.frac (1426231301262674188334000815896520196161) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1426231301262674188334000815896520196161 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (1426231301262674188334000815896520196161 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082E2AtanP1 * (q11EdgeS003G002082E2AtanDown ^ 2)) = q11EdgeS003G002082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082E2AtanDown ^ 2) 1 q11EdgeS003G002082E2AtanP1 q11EdgeS003G002082E2AtanP2 q11EdgeS003G002082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a1007bb663c5036e : q11EdgeS003G002082E2AtanP3 = N3.frac (53862306315138421827026303264873068858535976200458053453409) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS003G002082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082E2AtanP3_exact : (q11EdgeS003G002082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G002082E2AtanP3 := by
  have hBridge1 : q11EdgeS003G002082E2AtanP3 = N3.frac (53862306315138421827026303264873068858535976200458053453409) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_a1007bb663c5036e
  have hBridge2 : q11EdgeS003G002082E2AtanP2 = N3.frac (1426231301262674188334000815896520196161) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_8b31d0e2cbb3a033
  have hBridge3 : q11EdgeS003G002082E2AtanDown = N3.frac (6145362287) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6145362287 : Int) * (6145362287 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (37765477638481870369 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G002082E2AtanDown * q11EdgeS003G002082E2AtanDown) = N3.frac (37765477638481870369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082E2AtanDown ^ 2) = (q11EdgeS003G002082E2AtanDown * q11EdgeS003G002082E2AtanDown) := pow_two q11EdgeS003G002082E2AtanDown
  have hBridge10 : (q11EdgeS003G002082E2AtanDown ^ 2) = N3.frac (37765477638481870369) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1426231301262674188334000815896520196161 : Int) * (37765477638481870369 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (53862306315138421827026303264873068858535976200458053453409 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082E2AtanP2 * (q11EdgeS003G002082E2AtanDown ^ 2)) = N3.frac (53862306315138421827026303264873068858535976200458053453409) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (53862306315138421827026303264873068858535976200458053453409 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (53862306315138421827026303264873068858535976200458053453409 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082E2AtanP2 * (q11EdgeS003G002082E2AtanDown ^ 2)) = q11EdgeS003G002082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082E2AtanDown ^ 2) 2 q11EdgeS003G002082E2AtanP2 q11EdgeS003G002082E2AtanP3 q11EdgeS003G002082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_330065ee9f46a799 : q11EdgeS003G002082E2AtanP4 = N3.frac (2034135724701420899802439741599237091812424885045923962703216204554557919137921) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS003G002082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082E2AtanP4_exact : (q11EdgeS003G002082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G002082E2AtanP4 := by
  have hBridge1 : q11EdgeS003G002082E2AtanP4 = N3.frac (2034135724701420899802439741599237091812424885045923962703216204554557919137921) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_330065ee9f46a799
  have hBridge2 : q11EdgeS003G002082E2AtanP3 = N3.frac (53862306315138421827026303264873068858535976200458053453409) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_a1007bb663c5036e
  have hBridge3 : q11EdgeS003G002082E2AtanDown = N3.frac (6145362287) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6145362287 : Int) * (6145362287 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (37765477638481870369 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G002082E2AtanDown * q11EdgeS003G002082E2AtanDown) = N3.frac (37765477638481870369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082E2AtanDown ^ 2) = (q11EdgeS003G002082E2AtanDown * q11EdgeS003G002082E2AtanDown) := pow_two q11EdgeS003G002082E2AtanDown
  have hBridge10 : (q11EdgeS003G002082E2AtanDown ^ 2) = N3.frac (37765477638481870369) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (53862306315138421827026303264873068858535976200458053453409 : Int) * (37765477638481870369 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (2034135724701420899802439741599237091812424885045923962703216204554557919137921 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082E2AtanP3 * (q11EdgeS003G002082E2AtanDown ^ 2)) = N3.frac (2034135724701420899802439741599237091812424885045923962703216204554557919137921) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2034135724701420899802439741599237091812424885045923962703216204554557919137921 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (2034135724701420899802439741599237091812424885045923962703216204554557919137921 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082E2AtanP3 * (q11EdgeS003G002082E2AtanDown ^ 2)) = q11EdgeS003G002082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082E2AtanDown ^ 2) 3 q11EdgeS003G002082E2AtanP3 q11EdgeS003G002082E2AtanP4 q11EdgeS003G002082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_21f5390a9914c442 : q11EdgeS003G002082E2AtanP5 = N3.frac (76820107224848624950572832783020600414086973914306702074658519565638131876154452068437460154162849) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS003G002082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082E2AtanP5_exact : (q11EdgeS003G002082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G002082E2AtanP5 := by
  have hBridge1 : q11EdgeS003G002082E2AtanP5 = N3.frac (76820107224848624950572832783020600414086973914306702074658519565638131876154452068437460154162849) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_21f5390a9914c442
  have hBridge2 : q11EdgeS003G002082E2AtanP4 = N3.frac (2034135724701420899802439741599237091812424885045923962703216204554557919137921) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_330065ee9f46a799
  have hBridge3 : q11EdgeS003G002082E2AtanDown = N3.frac (6145362287) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6145362287 : Int) * (6145362287 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (37765477638481870369 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G002082E2AtanDown * q11EdgeS003G002082E2AtanDown) = N3.frac (37765477638481870369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082E2AtanDown ^ 2) = (q11EdgeS003G002082E2AtanDown * q11EdgeS003G002082E2AtanDown) := pow_two q11EdgeS003G002082E2AtanDown
  have hBridge10 : (q11EdgeS003G002082E2AtanDown ^ 2) = N3.frac (37765477638481870369) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2034135724701420899802439741599237091812424885045923962703216204554557919137921 : Int) * (37765477638481870369 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (76820107224848624950572832783020600414086973914306702074658519565638131876154452068437460154162849 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082E2AtanP4 * (q11EdgeS003G002082E2AtanDown ^ 2)) = N3.frac (76820107224848624950572832783020600414086973914306702074658519565638131876154452068437460154162849) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (76820107224848624950572832783020600414086973914306702074658519565638131876154452068437460154162849 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (76820107224848624950572832783020600414086973914306702074658519565638131876154452068437460154162849 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082E2AtanP4 * (q11EdgeS003G002082E2AtanDown ^ 2)) = q11EdgeS003G002082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082E2AtanDown ^ 2) 4 q11EdgeS003G002082E2AtanP4 q11EdgeS003G002082E2AtanP5 q11EdgeS003G002082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_bae3edeb82d1937f : q11EdgeS003G002082E2AtanP6 = N3.frac (2901148041585800316920964544631552928726064587203976728392224872050181108941093711352350955172763878697779910933721281) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS003G002082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082E2AtanP6_exact : (q11EdgeS003G002082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G002082E2AtanP6 := by
  have hBridge1 : q11EdgeS003G002082E2AtanP6 = N3.frac (2901148041585800316920964544631552928726064587203976728392224872050181108941093711352350955172763878697779910933721281) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_bae3edeb82d1937f
  have hBridge2 : q11EdgeS003G002082E2AtanP5 = N3.frac (76820107224848624950572832783020600414086973914306702074658519565638131876154452068437460154162849) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_21f5390a9914c442
  have hBridge3 : q11EdgeS003G002082E2AtanDown = N3.frac (6145362287) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6145362287 : Int) * (6145362287 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (37765477638481870369 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G002082E2AtanDown * q11EdgeS003G002082E2AtanDown) = N3.frac (37765477638481870369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082E2AtanDown ^ 2) = (q11EdgeS003G002082E2AtanDown * q11EdgeS003G002082E2AtanDown) := pow_two q11EdgeS003G002082E2AtanDown
  have hBridge10 : (q11EdgeS003G002082E2AtanDown ^ 2) = N3.frac (37765477638481870369) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (76820107224848624950572832783020600414086973914306702074658519565638131876154452068437460154162849 : Int) * (37765477638481870369 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (2901148041585800316920964544631552928726064587203976728392224872050181108941093711352350955172763878697779910933721281 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082E2AtanP5 * (q11EdgeS003G002082E2AtanDown ^ 2)) = N3.frac (2901148041585800316920964544631552928726064587203976728392224872050181108941093711352350955172763878697779910933721281) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2901148041585800316920964544631552928726064587203976728392224872050181108941093711352350955172763878697779910933721281 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (2901148041585800316920964544631552928726064587203976728392224872050181108941093711352350955172763878697779910933721281 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082E2AtanP5 * (q11EdgeS003G002082E2AtanDown ^ 2)) = q11EdgeS003G002082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082E2AtanDown ^ 2) 5 q11EdgeS003G002082E2AtanP5 q11EdgeS003G002082E2AtanP6 q11EdgeS003G002082E2AtanP5_exact hBridge19
def q11EdgeS003G002082E2AtanSeries : QI := ⟨((12566750157589000837196785616389003413660742582096210098390812058053431071971460896732114447104487808095996242506708854192650263488166918144081802073 : Rat) / (45045 * 2 ^ 481)), ((12566750157844785728998208031038633461791472065442135432870578887014431827713494487912850944737871295467597511468097702025748213099791272396763155623 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS003G002082E2AtanShifted : QI := ⟨((13633940504381069305484296554743444162657635783126297913760524027592577661320248919182695269062376126424840191988332223632417791070816388346616974878228927407995401 : Rat) / (4295825958251953125 * 2 ^ 481)), ((2726788100881092570738938869159969613099762507763908411009945115341240599530951468438768863336699624319243849512671534286322554297162542899680226749002167501085387 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS003G002082E2AtanPositive : QI := ⟨((5699270302997502749089723100013656683344157788799075068038101141406313527459447932311626697598690088761806009224517197037601163224860562878492302487547774839661877 : Rat) / (859165191650390625 * 2 ^ 481)), ((28496351515011907293793118175700515747890083115322806394247542494922681324967703442355770944633219005713120119699639894291764704269748589442871478174479223943054839 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS003G002082E2AtanValue : QI := ⟨((1168192714941 : Rat) / 1099511627776), ((1168192714943 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_50084d65002cce76 : q11EdgeS003G002082E2AtanSeries.lo = N3.frac (12566750157589000837196785616389003413660742582096210098390812058053431071971460896732114447104487808095996242506708854192650263488166918144081802073) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G002082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bd19263812578c52 : q11EdgeS003G002082E2AtanSeries.hi = N3.frac (12566750157844785728998208031038633461791472065442135432870578887014431827713494487912850944737871295467597511468097702025748213099791272396763155623) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G002082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082E2AtanSeries_exact : atser q11EdgeS003G002082E2AtanRatio = q11EdgeS003G002082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G002082E2AtanRatio q11EdgeS003G002082E2AtanDown q11EdgeS003G002082E2AtanUp q11EdgeS003G002082E2AtanH0 q11EdgeS003G002082E2AtanP6 q11EdgeS003G002082E2AtanSeries
    q11EdgeS003G002082E2AtanDown_exact q11EdgeS003G002082E2AtanUp_exact q11EdgeS003G002082E2AtanH0_exact q11EdgeS003G002082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082E2AtanDown = N3.frac (6145362287) (137438953472) := rfl
  have hBridge5 : q11EdgeS003G002082E2AtanUp = N3.frac (49162898297) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G002082E2AtanH0 = N3.frac (8327458144509814316414066038271172938714413669163314883443686462320049462504667641034415240375815952909287345475557) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_1fa5d358d99dbf8d
  have hBridge7 : q11EdgeS003G002082E2AtanP6 = N3.frac (2901148041585800316920964544631552928726064587203976728392224872050181108941093711352350955172763878697779910933721281) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_bae3edeb82d1937f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (6145362287 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6145362287 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G002082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (6145362287 : Int) * (8327458144509814316414066038271172938714413669163314883443686462320049462504667641034415240375815952909287345475557 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (51175247227841609001463686507919164856830520025793530128620631473794078490850805082682149087303579063861702384931828068118859 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G002082E2AtanDown * q11EdgeS003G002082E2AtanH0) = N3.frac (51175247227841609001463686507919164856830520025793530128620631473794078490850805082682149087303579063861702384931828068118859) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (6145362287 : Int) * (2901148041585800316920964544631552928726064587203976728392224872050181108941093711352350955172763878697779910933721281 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (17828605763765284942318743472242873678437556268129541363087220872720583358406435798277601328707130709705179335278309716826729647 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G002082E2AtanDown * q11EdgeS003G002082E2AtanP6) = N3.frac (17828605763765284942318743472242873678437556268129541363087220872720583358406435798277601328707130709705179335278309716826729647) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (17828605763765284942318743472242873678437556268129541363087220872720583358406435798277601328707130709705179335278309716826729647 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (17828605763765284942318743472242873678437556268129541363087220872720583358406435798277601328707130709705179335278309716826729647 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G002082E2AtanDown * q11EdgeS003G002082E2AtanP6) / (13 : Rat)) = N3.frac (17828605763765284942318743472242873678437556268129541363087220872720583358406435798277601328707130709705179335278309716826729647) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((51175247227841609001463686507919164856830520025793530128620631473794078490850805082682149087303579063861702384931828068118859 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (17828605763765284942318743472242873678437556268129541363087220872720583358406435798277601328707130709705179335278309716826729647 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (12566750157589000837196785616389003413660742582096210098390812058053431071971460896732114447104487808095996242506708854192650263488166918144081802073 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G002082E2AtanDown * q11EdgeS003G002082E2AtanH0) - ((q11EdgeS003G002082E2AtanDown * q11EdgeS003G002082E2AtanP6) / (13 : Rat))) = N3.frac (12566750157589000837196785616389003413660742582096210098390812058053431071971460896732114447104487808095996242506708854192650263488166918144081802073) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((51175247227841609001463686507919164856830520025793530128620631473794078490850805082682149087303579063861702384931828068118859 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (17828605763765284942318743472242873678437556268129541363087220872720583358406435798277601328707130709705179335278309716826729647 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (12566750157589000960749023559282428063929634844739324689963076996191152718165901544685757120861087890159773450447124672449543056966853255753318255783 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G002082E2AtanDown * q11EdgeS003G002082E2AtanH0) + ((q11EdgeS003G002082E2AtanDown * q11EdgeS003G002082E2AtanP6) / (13 : Rat))) = N3.frac (12566750157589000960749023559282428063929634844739324689963076996191152718165901544685757120861087890159773450447124672449543056966853255753318255783) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((49162898297 : Int) * 137438953472 - (6145362287 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS003G002082E2AtanUp - q11EdgeS003G002082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((12566750157589000960749023559282428063929634844739324689963076996191152718165901544685757120861087890159773450447124672449543056966853255753318255783 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (12566750157844785728998208031038633461791472065442135432870578887014431827713494487912850944737871295467597511468097702025748213099791272396763155623 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G002082E2AtanDown * q11EdgeS003G002082E2AtanH0) + ((q11EdgeS003G002082E2AtanDown * q11EdgeS003G002082E2AtanP6) / (13 : Rat))) + (q11EdgeS003G002082E2AtanUp - q11EdgeS003G002082E2AtanDown)) = N3.frac (12566750157844785728998208031038633461791472065442135432870578887014431827713494487912850944737871295467597511468097702025748213099791272396763155623) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G002082E2AtanSeries.lo = N3.frac (12566750157589000837196785616389003413660742582096210098390812058053431071971460896732114447104487808095996242506708854192650263488166918144081802073) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_50084d65002cce76
  have hBridge52 : q11EdgeS003G002082E2AtanSeries.hi = N3.frac (12566750157844785728998208031038633461791472065442135432870578887014431827713494487912850944737871295467597511468097702025748213099791272396763155623) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_bd19263812578c52
  have hInt53 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (12566750157589000837196785616389003413660742582096210098390812058053431071971460896732114447104487808095996242506708854192650263488166918144081802073 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (12566750157589000837196785616389003413660742582096210098390812058053431071971460896732114447104487808095996242506708854192650263488166918144081802073 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G002082E2AtanDown * q11EdgeS003G002082E2AtanH0) - ((q11EdgeS003G002082E2AtanDown * q11EdgeS003G002082E2AtanP6) / (13 : Rat))) = q11EdgeS003G002082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (12566750157844785728998208031038633461791472065442135432870578887014431827713494487912850944737871295467597511468097702025748213099791272396763155623 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (12566750157844785728998208031038633461791472065442135432870578887014431827713494487912850944737871295467597511468097702025748213099791272396763155623 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G002082E2AtanDown * q11EdgeS003G002082E2AtanH0) + ((q11EdgeS003G002082E2AtanDown * q11EdgeS003G002082E2AtanP6) / (13 : Rat))) + (q11EdgeS003G002082E2AtanUp - q11EdgeS003G002082E2AtanDown)) = q11EdgeS003G002082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f5f8c236f198d19c : q11EdgeS003G002082E2AtanShifted.lo = N3.frac (13633940504381069305484296554743444162657635783126297913760524027592577661320248919182695269062376126424840191988332223632417791070816388346616974878228927407995401) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G002082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9e80363214b804d9 : q11EdgeS003G002082E2AtanShifted.hi = N3.frac (2726788100881092570738938869159969613099762507763908411009945115341240599530951468438768863336699624319243849512671534286322554297162542899680226749002167501085387) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G002082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082E2AtanShifted_exact : atanS q11EdgeS003G002082E2AtanReduced = q11EdgeS003G002082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G002082E2AtanReduced q11EdgeS003G002082E2AtanRatio q11EdgeS003G002082E2AtanIndex q11EdgeS003G002082E2AtanSeries q11EdgeS003G002082E2AtanShifted
    q11EdgeS003G002082E2AtanIndex_exact q11EdgeS003G002082E2AtanRatio_exact q11EdgeS003G002082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G002082E2AtanSeries.lo = N3.frac (12566750157589000837196785616389003413660742582096210098390812058053431071971460896732114447104487808095996242506708854192650263488166918144081802073) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_50084d65002cce76
  have hBridge9 : q11EdgeS003G002082E2AtanSeries.hi = N3.frac (12566750157844785728998208031038633461791472065442135432870578887014431827713494487912850944737871295467597511468097702025748213099791272396763155623) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_bd19263812578c52
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (12566750157589000837196785616389003413660742582096210098390812058053431071971460896732114447104487808095996242506708854192650263488166918144081802073 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (13633940504381069305484296554743444162657635783126297913760524027592577661320248919182695269062376126424840191988332223632417791070816388346616974878228927407995401 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS003G002082E2AtanSeries.lo) = N3.frac (13633940504381069305484296554743444162657635783126297913760524027592577661320248919182695269062376126424840191988332223632417791070816388346616974878228927407995401) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (12566750157844785728998208031038633461791472065442135432870578887014431827713494487912850944737871295467597511468097702025748213099791272396763155623 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (2726788100881092570738938869159969613099762507763908411009945115341240599530951468438768863336699624319243849512671534286322554297162542899680226749002167501085387 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS003G002082E2AtanSeries.hi) = N3.frac (2726788100881092570738938869159969613099762507763908411009945115341240599530951468438768863336699624319243849512671534286322554297162542899680226749002167501085387) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G002082E2AtanShifted.lo = N3.frac (13633940504381069305484296554743444162657635783126297913760524027592577661320248919182695269062376126424840191988332223632417791070816388346616974878228927407995401) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f5f8c236f198d19c
  have hBridge21 : q11EdgeS003G002082E2AtanShifted.hi = N3.frac (2726788100881092570738938869159969613099762507763908411009945115341240599530951468438768863336699624319243849512671534286322554297162542899680226749002167501085387) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9e80363214b804d9
  have hInt22 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (13633940504381069305484296554743444162657635783126297913760524027592577661320248919182695269062376126424840191988332223632417791070816388346616974878228927407995401 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (13633940504381069305484296554743444162657635783126297913760524027592577661320248919182695269062376126424840191988332223632417791070816388346616974878228927407995401 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS003G002082E2AtanSeries.lo) = q11EdgeS003G002082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (2726788100881092570738938869159969613099762507763908411009945115341240599530951468438768863336699624319243849512671534286322554297162542899680226749002167501085387 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (2726788100881092570738938869159969613099762507763908411009945115341240599530951468438768863336699624319243849512671534286322554297162542899680226749002167501085387 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS003G002082E2AtanSeries.hi) = q11EdgeS003G002082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G002082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_b71b039bf08a7362 : q11EdgeS003G002082E2AtanPositive.lo = N3.frac (5699270302997502749089723100013656683344157788799075068038101141406313527459447932311626697598690088761806009224517197037601163224860562878492302487547774839661877) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G002082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0724b727af833021 : q11EdgeS003G002082E2AtanPositive.hi = N3.frac (28496351515011907293793118175700515747890083115322806394247542494922681324967703442355770944633219005713120119699639894291764704269748589442871478174479223943054839) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G002082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082E2AtanPositive_exact : atanP q11EdgeS003G002082E2AtanMagnitude = q11EdgeS003G002082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G002082E2AtanMagnitude q11EdgeS003G002082E2AtanReduced q11EdgeS003G002082E2AtanShifted q11EdgeS003G002082E2AtanPositive
    q11EdgeS003G002082E2AtanReduced_exact q11EdgeS003G002082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082E2AtanMagnitude = N3.frac (1936531065120221338409) (1078976769550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1078976769550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1078976769549999999999 rfl
  have hInt7 : (1 : Int) * 1078976769550000000000 < (1936531065120221338409 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 857554295570221338408 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G002082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G002082E2AtanShifted.lo = N3.frac (13633940504381069305484296554743444162657635783126297913760524027592577661320248919182695269062376126424840191988332223632417791070816388346616974878228927407995401) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f5f8c236f198d19c
  have hBridge24 : q11EdgeS003G002082E2AtanShifted.hi = N3.frac (2726788100881092570738938869159969613099762507763908411009945115341240599530951468438768863336699624319243849512671534286322554297162542899680226749002167501085387) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9e80363214b804d9
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) - (2726788100881092570738938869159969613099762507763908411009945115341240599530951468438768863336699624319243849512671534286322554297162542899680226749002167501085387 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (5699270302997502749089723100013656683344157788799075068038101141406313527459447932311626697598690088761806009224517197037601163224860562878492302487547774839661877 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G002082E2AtanShifted.hi) = N3.frac (5699270302997502749089723100013656683344157788799075068038101141406313527459447932311626697598690088761806009224517197037601163224860562878492302487547774839661877) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) - (13633940504381069305484296554743444162657635783126297913760524027592577661320248919182695269062376126424840191988332223632417791070816388346616974878228927407995401 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (28496351515011907293793118175700515747890083115322806394247542494922681324967703442355770944633219005713120119699639894291764704269748589442871478174479223943054839 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G002082E2AtanShifted.lo) = N3.frac (28496351515011907293793118175700515747890083115322806394247542494922681324967703442355770944633219005713120119699639894291764704269748589442871478174479223943054839) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G002082E2AtanPositive.lo = N3.frac (5699270302997502749089723100013656683344157788799075068038101141406313527459447932311626697598690088761806009224517197037601163224860562878492302487547774839661877) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b71b039bf08a7362
  have hBridge46 : q11EdgeS003G002082E2AtanPositive.hi = N3.frac (28496351515011907293793118175700515747890083115322806394247542494922681324967703442355770944633219005713120119699639894291764704269748589442871478174479223943054839) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0724b727af833021
  have hInt47 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (5699270302997502749089723100013656683344157788799075068038101141406313527459447932311626697598690088761806009224517197037601163224860562878492302487547774839661877 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (5699270302997502749089723100013656683344157788799075068038101141406313527459447932311626697598690088761806009224517197037601163224860562878492302487547774839661877 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G002082E2AtanShifted.hi) = q11EdgeS003G002082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (28496351515011907293793118175700515747890083115322806394247542494922681324967703442355770944633219005713120119699639894291764704269748589442871478174479223943054839 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (28496351515011907293793118175700515747890083115322806394247542494922681324967703442355770944633219005713120119699639894291764704269748589442871478174479223943054839 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G002082E2AtanShifted.lo) = q11EdgeS003G002082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G002082E2AtanValue_exact : atanI q11EdgeS003G002082E2AtanArgument = q11EdgeS003G002082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G002082E2AtanArgument q11EdgeS003G002082E2AtanMagnitude q11EdgeS003G002082E2AtanPositive q11EdgeS003G002082E2AtanValue
    q11EdgeS003G002082E2AtanMagnitude_exact q11EdgeS003G002082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082E2AtanArgument = N3.frac (1936531065120221338409) (1078976769550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1078976769550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1078976769549999999999 rfl
  have hInt7 : (0 : Int) * 1078976769550000000000 ≤ (1936531065120221338409 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1936531065120221338409 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G002082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G002082E2AtanPositive.lo = N3.frac (5699270302997502749089723100013656683344157788799075068038101141406313527459447932311626697598690088761806009224517197037601163224860562878492302487547774839661877) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b71b039bf08a7362
  have hBridge10 : q11EdgeS003G002082E2AtanPositive.hi = N3.frac (28496351515011907293793118175700515747890083115322806394247542494922681324967703442355770944633219005713120119699639894291764704269748589442871478174479223943054839) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0724b727af833021
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1168192714941 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) ≤ (5699270302997502749089723100013656683344157788799075068038101141406313527459447932311626697598690088761806009224517197037601163224860562878492302487547774839661877 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4743104801375654484111350881412941308455090655720384672862590855529978493705497048252903638600287713029001840800835597098349263888962692718679084523367785721495552 rfl
  have hInt13 : (5699270302997502749089723100013656683344157788799075068038101141406313527459447932311626697598690088761806009224517197037601163224860562878492302487547774839661877 : Int) * 1099511627776 < ((1168192714941 : Int)+1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 621090581657482649013345743954535202258318895379149380575623455929557867040365621055537081480850739153554468417142358846683010909374893173877715476632214278504447 rfl
  have hBridge14 : (rdn q11EdgeS003G002082E2AtanPositive.lo) = N3.frac (1168192714941) 1099511627776 := root129_rdn_cert (1168192714941 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1168192714943 : Int)-1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) < (28496351515011907293793118175700515747890083115322806394247542494922681324967703442355770944633219005713120119699639894291764704269748589442871478174479223943054839 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 23715537139209273660516371656793059733921150449768220498394739696377903766459783499822865347672445095062378219092168590793578912271315417466380458721459158923608063 rfl
  have hInt17 : (28496351515011907293793118175700515747890083115322806394247542494922681324967703442355770944633219005713120119699639894291764704269748589442871478174479223943054839 : Int) * 1099511627776 ≤ (1168192714943 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3105439775956412005107111470044322819645897305729449768796331860919778037269529846719338252733247165850403326997721188931582461720372511996403541278540841076391936 rfl
  have hBridge18 : (rup q11EdgeS003G002082E2AtanPositive.hi) = N3.frac (1168192714943) 1099511627776 := root129_rup_cert (1168192714943 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G002082E2AtanValue.lo = N3.frac (1168192714941) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G002082E2AtanValue.hi = N3.frac (1168192714943) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1168192714941 : Int) * 1099511627776 = (1168192714941 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G002082E2AtanPositive.lo) = q11EdgeS003G002082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1168192714943 : Int) * 1099511627776 = (1168192714943 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G002082E2AtanPositive.hi) = q11EdgeS003G002082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G002082E2 : EV := ⟨⟨((-519277749135 : Rat) / 1099511627776), ((-519277749131 : Rat) / 1099511627776)⟩, ⟨((-1808036132907 : Rat) / 2199023255552), ((-1808036132893 : Rat) / 2199023255552)⟩, ⟨((1168192714941 : Rat) / 1099511627776), ((1168192714943 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G002082E2AtU_exact : edge q11EdgeS003G002082E2U q11EdgeS003G002082Y = q11EdgeS003G002082E2 := by
  refine q11Edge082_exact q11EdgeS003G002082E2U q11EdgeS003G002082Y q11EdgeS003G002082E2LogArgument q11EdgeS003G002082E2AtanArgument q11EdgeS003G002082E2LogValue q11EdgeS003G002082E2AtanValue q11EdgeS003G002082E2
    q11EdgeS003G002082E2LogArgument_exact q11EdgeS003G002082E2AtanArgument_exact q11EdgeS003G002082E2LogValue_exact q11EdgeS003G002082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082E2U = N3.frac (1936531065120221338409) (5044400025523104205000) := rfl
  have hBridge5 : q11EdgeS003G002082Y = N3.frac (215795353910000000) (1008880005104620841) := rfl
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
  have hInt17 : 0 < (5044400025523104205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5044400025523104204999 rfl
  have hInt18 : (0 : Int) * 5044400025523104205000 ≤ (1936531065120221338409 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1936531065120221338409 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G002082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1008880005104620841 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008880005104620840 rfl
  have hInt22 : (0 : Int) * 1008880005104620841 ≤ (215795353910000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 215795353910000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G002082E2LogValue.lo = N3.frac (-1808036132907) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G002082E2LogValue.hi = N3.frac (-1808036132893) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-1808036132907 : Int) * (2199023255552 : Int) = (-1808036132907 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082E2LogValue.lo) = N3.frac (-1808036132907) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-1808036132893 : Int) * (2199023255552 : Int) = (-1808036132893 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082E2LogValue.hi) = N3.frac (-1808036132893) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G002082E2AtanValue.lo = N3.frac (1168192714941) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G002082E2AtanValue.hi = N3.frac (1168192714943) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-1808036132907 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4007059388459 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082E2LogValue.lo) - (1 : Rat)) = N3.frac (-4007059388459) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11092752966432408500672040796160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1936531065120221338409 : Int) * (-4007059388459 : Int) * (11092752966432408500672040796160000 : Int) = (-7759794985532490021599890028021731 : Int) * 5044400025523104205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G002082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082E2LogValue.lo) - (1 : Rat))) = N3.frac (-7759794985532490021599890028021731) (11092752966432408500672040796160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1008880005104620841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8666213255025319141150031872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (215795353910000000 : Int) * (1168192714941 : Int) * (8666213255025319141150031872 : Int) = (1969457502779506560697734375 : Int) * 1008880005104620841 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G002082Y * q11EdgeS003G002082E2AtanValue.lo) = N3.frac (1969457502779506560697734375) (8666213255025319141150031872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11092752966432408500672040796160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8666213255025319141150031872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11092752966432408500672040796160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-7759794985532490021599890028021731 : Int) * 8666213255025319141150031872 + (1969457502779506560697734375 : Int) * 11092752966432408500672040796160000) * (11092752966432408500672040796160000 : Int) = (-5238889381974721623906790028021731 : Int) * 11092752966432408500672040796160000 * 8666213255025319141150031872 := rfl
  have hBridge57 : ((q11EdgeS003G002082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082E2AtanValue.lo)) = N3.frac (-5238889381974721623906790028021731) (11092752966432408500672040796160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-1808036132893 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4007059388445 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082E2LogValue.hi) - (1 : Rat)) = N3.frac (-4007059388445) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2218550593286481700134408159232000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1936531065120221338409 : Int) * (-4007059388445 : Int) * (2218550593286481700134408159232000 : Int) = (-1551958997101075717337641385856801 : Int) * 5044400025523104205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G002082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082E2LogValue.hi) - (1 : Rat))) = N3.frac (-1551958997101075717337641385856801) (2218550593286481700134408159232000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1008880005104620841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8666213255025319141150031872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (215795353910000000 : Int) * (1168192714943 : Int) * (8666213255025319141150031872 : Int) = (1969457502782878363102578125 : Int) * 1008880005104620841 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G002082Y * q11EdgeS003G002082E2AtanValue.hi) = N3.frac (1969457502782878363102578125) (8666213255025319141150031872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2218550593286481700134408159232000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8666213255025319141150031872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2218550593286481700134408159232000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1551958997101075717337641385856801 : Int) * 8666213255025319141150031872 + (1969457502782878363102578125 : Int) * 2218550593286481700134408159232000) * (2218550593286481700134408159232000 : Int) = (-1047777876388658856383381385856801 : Int) * 2218550593286481700134408159232000 * 8666213255025319141150031872 := rfl
  have hBridge77 : ((q11EdgeS003G002082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082E2AtanValue.hi)) = N3.frac (-1047777876388658856383381385856801) (2218550593286481700134408159232000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11092752966432408500672040796160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-519277749135 : Int) * 11092752966432408500672040796160000 ≤ (-5238889381974721623906790028021731 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6186491359596699247640046410399744 rfl
  have hInt80 : (-5238889381974721623906790028021731 : Int) * 1099511627776 < ((-519277749135 : Int)+1) * 11092752966432408500672040796160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4906261606835709253031994385760255 rfl
  have hBridge81 : (rdn ((q11EdgeS003G002082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082E2AtanValue.lo))) = N3.frac (-519277749135) 1099511627776 := root129_rdn_cert (-519277749135 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2218550593286481700134408159232000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-519277749131 : Int)-1) * 2218550593286481700134408159232000 < (-1047777876388658856383381385856801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1492592081653774912538393836519423 rfl
  have hInt84 : (-1047777876388658856383381385856801 : Int) * 1099511627776 ≤ (-519277749131 : Int) * 2218550593286481700134408159232000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 725958511632706787596014322712576 rfl
  have hBridge85 : (rup ((q11EdgeS003G002082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082E2AtanValue.hi))) = N3.frac (-519277749131) 1099511627776 := root129_rup_cert (-519277749131 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G002082E2.g.lo = N3.frac (-519277749135) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-519277749135 : Int) * 1099511627776 = (-519277749135 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G002082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082E2AtanValue.lo))) = q11EdgeS003G002082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G002082E2.g.hi = N3.frac (-519277749131) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-519277749131 : Int) * 1099511627776 = (-519277749131 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G002082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082E2AtanValue.hi))) = q11EdgeS003G002082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G002082E2.l.lo = N3.frac (-1808036132907) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-1808036132907 : Int) * 2199023255552 = (-1808036132907 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082E2LogValue.lo) = q11EdgeS003G002082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G002082E2.l.hi = N3.frac (-1808036132893) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-1808036132893 : Int) * 2199023255552 = (-1808036132893 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082E2LogValue.hi) = q11EdgeS003G002082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G002082E2.a.lo = N3.frac (1168192714941) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1168192714941 : Int) * 1099511627776 = (1168192714941 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G002082E2AtanValue.lo = q11EdgeS003G002082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G002082E2.a.hi = N3.frac (1168192714943) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1168192714943 : Int) * 1099511627776 = (1168192714943 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G002082E2AtanValue.hi = q11EdgeS003G002082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G002082E2_exact : edge (q11EdgeS003G002082X - 2) q11EdgeS003G002082Y = q11EdgeS003G002082E2 := by
  rw [q11EdgeS003G002082E2U_exact]
  exact q11EdgeS003G002082E2AtU_exact

end Li2Lean.P0.Q11Data
end
