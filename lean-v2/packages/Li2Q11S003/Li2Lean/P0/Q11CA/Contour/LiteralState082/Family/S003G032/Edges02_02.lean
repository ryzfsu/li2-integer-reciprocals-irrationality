/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G032.Coordinates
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
def q11EdgeS003G032082P02U : Rat := ((2349802498802746576181 : Rat) / 1301057368805372845000)
def q11EdgeS003G032082P02LogArgument : Rat := ((5856259218069951495167149265846318036544761 : Rat) / 1692750276922759972597369339463394025000000)
def q11EdgeS003G032082P02AtanArgument : Rat := ((2349802498802746576181 : Rat) / 578521766825000000000)
theorem q11EdgeS003G032082P02U_exact : q11EdgeS003G032082X - pinnedEdge 2 = q11EdgeS003G032082P02U := by
  have hBridge1 : q11EdgeS003G032082X = N3.frac (3000331183205432998681) (1301057368805372845000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3000331183205432998681 : Int) * 32 - (16 : Int) * 1301057368805372845000) * (1301057368805372845000 : Int) = (2349802498802746576181 : Int) * 1301057368805372845000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G032082X - pinnedEdge 2) = N3.frac (2349802498802746576181) (1301057368805372845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G032082P02U = N3.frac (2349802498802746576181) (1301057368805372845000) := rfl
  have hInt9 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2349802498802746576181 : Int) * 1301057368805372845000 = (2349802498802746576181 : Int) * 1301057368805372845000 := rfl
  have hBridge12 : (q11EdgeS003G032082X - pinnedEdge 2) = q11EdgeS003G032082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G032082P02LogArgument_exact : q11EdgeS003G032082P02U ^ 2 + q11EdgeS003G032082Y ^ 2 = q11EdgeS003G032082P02LogArgument := by
  have hBridge1 : q11EdgeS003G032082P02U = N3.frac (2349802498802746576181) (1301057368805372845000) := rfl
  have hInt2 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1692750276922759972597369339463394025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2349802498802746576181 : Int) * (2349802498802746576181 : Int) * (1692750276922759972597369339463394025000000 : Int) = (5521571783379631824586524265846318036544761 : Int) * 1301057368805372845000 * 1301057368805372845000 := rfl
  have hBridge6 : (q11EdgeS003G032082P02U * q11EdgeS003G032082P02U) = N3.frac (5521571783379631824586524265846318036544761) (1692750276922759972597369339463394025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P02U ^ 2) = (q11EdgeS003G032082P02U * q11EdgeS003G032082P02U) := pow_two q11EdgeS003G032082P02U
  have hBridge8 : (q11EdgeS003G032082P02U ^ 2) = N3.frac (5521571783379631824586524265846318036544761) (1692750276922759972597369339463394025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082Y = N3.frac (115704353365000000) (260211473761074569) := rfl
  have hInt10 : (260211473761074569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (260211473761074569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (67710011076910398903894773578535761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (115704353365000000 : Int) * (115704353365000000 : Int) * (67710011076910398903894773578535761 : Int) = (13387497387612786823225000000000000 : Int) * 260211473761074569 * 260211473761074569 := rfl
  have hBridge14 : (q11EdgeS003G032082Y * q11EdgeS003G032082Y) = N3.frac (13387497387612786823225000000000000) (67710011076910398903894773578535761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G032082Y ^ 2) = (q11EdgeS003G032082Y * q11EdgeS003G032082Y) := pow_two q11EdgeS003G032082Y
  have hBridge16 : (q11EdgeS003G032082Y ^ 2) = N3.frac (13387497387612786823225000000000000) (67710011076910398903894773578535761) := hBridge15.trans hBridge14
  have hInt17 : (1692750276922759972597369339463394025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (67710011076910398903894773578535761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1692750276922759972597369339463394025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((5521571783379631824586524265846318036544761 : Int) * 67710011076910398903894773578535761 + (13387497387612786823225000000000000 : Int) * 1692750276922759972597369339463394025000000) * (1692750276922759972597369339463394025000000 : Int) = (5856259218069951495167149265846318036544761 : Int) * 1692750276922759972597369339463394025000000 * 67710011076910398903894773578535761 := rfl
  have hBridge21 : ((q11EdgeS003G032082P02U ^ 2) + (q11EdgeS003G032082Y ^ 2)) = N3.frac (5856259218069951495167149265846318036544761) (1692750276922759972597369339463394025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G032082P02LogArgument = N3.frac (5856259218069951495167149265846318036544761) (1692750276922759972597369339463394025000000) := rfl
  have hInt23 : (1692750276922759972597369339463394025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1692750276922759972597369339463394025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5856259218069951495167149265846318036544761 : Int) * 1692750276922759972597369339463394025000000 = (5856259218069951495167149265846318036544761 : Int) * 1692750276922759972597369339463394025000000 := rfl
  have hBridge26 : ((q11EdgeS003G032082P02U ^ 2) + (q11EdgeS003G032082Y ^ 2)) = q11EdgeS003G032082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G032082P02AtanArgument_exact : q11EdgeS003G032082P02U / q11EdgeS003G032082Y = q11EdgeS003G032082P02AtanArgument := by
  have hBridge1 : q11EdgeS003G032082P02U = N3.frac (2349802498802746576181) (1301057368805372845000) := rfl
  have hBridge2 : q11EdgeS003G032082Y = N3.frac (115704353365000000) (260211473761074569) := rfl
  have hInt3 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (260211473761074569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (578521766825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (115704353365000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2349802498802746576181 : Int) * 260211473761074569 * (578521766825000000000 : Int) = (2349802498802746576181 : Int) * 1301057368805372845000 * (115704353365000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G032082P02U / q11EdgeS003G032082Y) = N3.frac (2349802498802746576181) (578521766825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G032082P02AtanArgument = N3.frac (2349802498802746576181) (578521766825000000000) := rfl
  have hInt10 : (578521766825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (578521766825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2349802498802746576181 : Int) * 578521766825000000000 = (2349802498802746576181 : Int) * 578521766825000000000 := rfl
  have hBridge13 : (q11EdgeS003G032082P02U / q11EdgeS003G032082Y) = q11EdgeS003G032082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G032082P02LogK : Int := 2
def q11EdgeS003G032082P02LogDown : Rat := ((475485456517 : Rat) / 549755813888)
def q11EdgeS003G032082P02LogUp : Rat := ((950970913035 : Rat) / 1099511627776)
def q11EdgeS003G032082P02LogY : Rat := ((-74270357371 : Rat) / 1025241270405)
theorem q11EdgeS003G032082P02LogK_exact : logRed q11EdgeS003G032082P02LogArgument = q11EdgeS003G032082P02LogK := by
  have hBridge1 : q11EdgeS003G032082P02LogArgument = N3.frac (5856259218069951495167149265846318036544761) (1692750276922759972597369339463394025000000) := rfl
  have hInt2 : (1692750276922759972597369339463394025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-654453146493043133607574333464715464103159 : Int) * 5856259218069951495167149265846318036544761 + (2264153977225815875863946904550516311372081 : Int) * 1692750276922759972597369339463394025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G032082P02LogArgument.num = (5856259218069951495167149265846318036544761 : Int) ∧ q11EdgeS003G032082P02LogArgument.den = (1692750276922759972597369339463394025000000 : Nat) := N3.canonical hInt2 (-654453146493043133607574333464715464103159) (2264153977225815875863946904550516311372081) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 5856259218069951495167149265846318036544761 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (5856259218069951495167149265846318036544761 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 5856259218069951495167149265846318036544761 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1692750276922759972597369339463394025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1692750276922759972597369339463394025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1692750276922759972597369339463394025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1692750276922759972597369339463394025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6771001107691039890389477357853576100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5856259218069951495167149265846318036544761 : Int) * 1 * (6771001107691039890389477357853576100000000 : Int) = (5856259218069951495167149265846318036544761 : Int) * 1692750276922759972597369339463394025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G032082P02LogArgument / pow2z (2 : Int)) = N3.frac (5856259218069951495167149265846318036544761) (6771001107691039890389477357853576100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (6771001107691039890389477357853576100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6771001107691039890389477357853576099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (5856259218069951495167149265846318036544761 : Int) * 3 ≤ (4 : Int) * 6771001107691039890389477357853576100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9515226776554305076056461633875350290365717 rfl
  have hBridge42 : (q11EdgeS003G032082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (6771001107691039890389477357853576100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6771001107691039890389477357853576099999999 rfl
  have hInt45 : (2 : Int) * 6771001107691039890389477357853576100000000 ≤ (5856259218069951495167149265846318036544761 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4026775438827774704722493081831801909634283 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G032082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G032082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G032082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5856259218069951495167149265846318036544761 : Int) - (Nat.log2 1692750276922759972597369339463394025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G032082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G032082P02LogDown_exact : rdn (q11EdgeS003G032082P02LogArgument / pow2z q11EdgeS003G032082P02LogK) = q11EdgeS003G032082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G032082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G032082P02LogK]
  have hBridge8 : pow2z q11EdgeS003G032082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082P02LogArgument = N3.frac (5856259218069951495167149265846318036544761) (1692750276922759972597369339463394025000000) := rfl
  have hInt10 : (1692750276922759972597369339463394025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6771001107691039890389477357853576100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5856259218069951495167149265846318036544761 : Int) * 1 * (6771001107691039890389477357853576100000000 : Int) = (5856259218069951495167149265846318036544761 : Int) * 1692750276922759972597369339463394025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082P02LogArgument / pow2z q11EdgeS003G032082P02LogK) = N3.frac (5856259218069951495167149265846318036544761) (6771001107691039890389477357853576100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6771001107691039890389477357853576100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (950970913034 : Int) * 6771001107691039890389477357853576100000000 ≤ (5856259218069951495167149265846318036544761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3123757340000721628163292318517534394881536 rfl
  have hInt18 : (5856259218069951495167149265846318036544761 : Int) * 1099511627776 < ((950970913034 : Int)+1) * 6771001107691039890389477357853576100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3647243767690318262226185039336041705118463 rfl
  have hBridge19 : (rdn (q11EdgeS003G032082P02LogArgument / pow2z q11EdgeS003G032082P02LogK)) = N3.frac (950970913034) 1099511627776 := root129_rdn_cert (950970913034 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G032082P02LogDown = N3.frac (475485456517) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (950970913034 : Int) * 549755813888 = (475485456517 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G032082P02LogArgument / pow2z q11EdgeS003G032082P02LogK)) = q11EdgeS003G032082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G032082P02LogUp_exact : rup (q11EdgeS003G032082P02LogArgument / pow2z q11EdgeS003G032082P02LogK) = q11EdgeS003G032082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G032082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G032082P02LogK]
  have hBridge8 : pow2z q11EdgeS003G032082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082P02LogArgument = N3.frac (5856259218069951495167149265846318036544761) (1692750276922759972597369339463394025000000) := rfl
  have hInt10 : (1692750276922759972597369339463394025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6771001107691039890389477357853576100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5856259218069951495167149265846318036544761 : Int) * 1 * (6771001107691039890389477357853576100000000 : Int) = (5856259218069951495167149265846318036544761 : Int) * 1692750276922759972597369339463394025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082P02LogArgument / pow2z q11EdgeS003G032082P02LogK) = N3.frac (5856259218069951495167149265846318036544761) (6771001107691039890389477357853576100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6771001107691039890389477357853576100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((950970913035 : Int)-1) * 6771001107691039890389477357853576100000000 < (5856259218069951495167149265846318036544761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3123757340000721628163292318517534394881535 rfl
  have hInt18 : (5856259218069951495167149265846318036544761 : Int) * 1099511627776 ≤ (950970913035 : Int) * 6771001107691039890389477357853576100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3647243767690318262226185039336041705118464 rfl
  have hBridge19 : (rup (q11EdgeS003G032082P02LogArgument / pow2z q11EdgeS003G032082P02LogK)) = N3.frac (950970913035) 1099511627776 := root129_rup_cert (950970913035 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G032082P02LogUp = N3.frac (950970913035) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (950970913035 : Int) * 1099511627776 = (950970913035 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G032082P02LogArgument / pow2z q11EdgeS003G032082P02LogK)) = q11EdgeS003G032082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G032082P02LogY_exact : logCoordinate q11EdgeS003G032082P02LogDown = q11EdgeS003G032082P02LogY := by
  have hBridge1 : q11EdgeS003G032082P02LogDown = N3.frac (475485456517) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((475485456517 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-74270357371 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G032082P02LogDown - (1 : Rat)) = N3.frac (-74270357371) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((475485456517 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1025241270405 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G032082P02LogDown + (1 : Rat)) = N3.frac (1025241270405) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1025241270405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1025241270405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-74270357371 : Int) * 549755813888 * (1025241270405 : Int) = (-74270357371 : Int) * 549755813888 * (1025241270405 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G032082P02LogDown - (1 : Rat)) / (q11EdgeS003G032082P02LogDown + (1 : Rat))) = N3.frac (-74270357371) (1025241270405) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G032082P02LogDown = ((q11EdgeS003G032082P02LogDown - (1 : Rat)) / (q11EdgeS003G032082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G032082P02LogDown = N3.frac (-74270357371) (1025241270405) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G032082P02LogY = N3.frac (-74270357371) (1025241270405) := rfl
  have hInt23 : (1025241270405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1025241270405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-74270357371 : Int) * 1025241270405 = (-74270357371 : Int) * 1025241270405 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G032082P02LogDown = q11EdgeS003G032082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G032082P02LogH0 : Rat := ((4712959028081345269498229462940066724296180426677824143342961707722902739291627221583871639737078910720197780109445266892 : Rat) / 4704703206751987028695184819558287947196392793337966725123169661986947510312774132802453422474170489240827366395869140625)
def q11EdgeS003G032082P02LogH1 : Rat := ((1496681044001328068893235212432602949402535088460963337919621648982425723874571191491093799433587 : Rat) / 4475896869225894292464072915767179222954719171745678267725534657439638285052279629036151334765625)
def q11EdgeS003G032082P02LogH2 : Rat := ((854849061398577290801516132663973744307295378137458123570772464506331232 : Rat) / 4258218192211302144334266482438700144600774189912134666236972558673390625)
def q11EdgeS003G032082P02LogH3 : Rat := ((4067732221585458527335277495060286192533464327789 : Rat) / 28357881987863368540689097961436285300138106149375)
def q11EdgeS003G032082P02LogH4 : Rat := ((430072631919051337177372 : Rat) / 3854105429319413872501425)
def q11EdgeS003G032082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G032082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G032082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G032082P02LogP1 : Rat := ((5516085984016054031641 : Rat) / 1051119662541658328864025)
def q11EdgeS003G032082P02LogP2 : Rat := ((30427204583058359093843482971419930229152881 : Rat) / 1104852544981689683403471349146868258446939200625)
def q11EdgeS003G032082P02LogP3 : Rat := ((167839076733397257756712576217834253079212935335916736732200307721 : Rat) / 1161332234239446039363890858846918221254756597248763999882810697820015625)
def q11EdgeS003G032082P02LogP4 : Rat := ((925814778739287612064311710089176150624099049565375929422767373155535293147702870600161 : Rat) / 1220699146152516625217474431572867060805832501385184982106963997483537714105167171555314000390625)
def q11EdgeS003G032082P02LogP5 : Rat := ((5106873924798708646804365068043855748085324072789033324018740890024758972823796463924599192614505513353694201 : Rat) / 1283100874568723735098686768970442167417198034546718197760864453269167502812574763491578206129319224338407463562509765625)
def q11EdgeS003G032082P02LogP6 : Rat := ((28169955678719212703512480865027656559670582132164784025361001304894858654497018558146355126748179607777513741785127938727092213841 : Rat) / 1348692558283583563691173025840794374501007432443392614779755149633653514990479947512284619258694954615746289102386316420431690586706875244140625)
theorem q11EdgeS003G032082P02LogH6_exact : hsum (q11EdgeS003G032082P02LogY ^ 2) 6 0 = q11EdgeS003G032082P02LogH6 := by
  have hBridge1 : q11EdgeS003G032082P02LogY = N3.frac (-74270357371) (1025241270405) := rfl
  have hInt2 : (1025241270405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1025241270405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1051119662541658328864025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-74270357371 : Int) * (-74270357371 : Int) * (1051119662541658328864025 : Int) = (5516085984016054031641 : Int) * 1025241270405 * 1025241270405 := rfl
  have hBridge6 : (q11EdgeS003G032082P02LogY * q11EdgeS003G032082P02LogY) = N3.frac (5516085984016054031641) (1051119662541658328864025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P02LogY ^ 2) = (q11EdgeS003G032082P02LogY * q11EdgeS003G032082P02LogY) := pow_two q11EdgeS003G032082P02LogY
  have hBridge8 : (q11EdgeS003G032082P02LogY ^ 2) = N3.frac (5516085984016054031641) (1051119662541658328864025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G032082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G032082P02LogH5_exact : hsum (q11EdgeS003G032082P02LogY ^ 2) 5 1 = q11EdgeS003G032082P02LogH5 := by
  have hBridge1 : q11EdgeS003G032082P02LogY = N3.frac (-74270357371) (1025241270405) := rfl
  have hInt2 : (1025241270405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1025241270405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1051119662541658328864025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-74270357371 : Int) * (-74270357371 : Int) * (1051119662541658328864025 : Int) = (5516085984016054031641 : Int) * 1025241270405 * 1025241270405 := rfl
  have hBridge6 : (q11EdgeS003G032082P02LogY * q11EdgeS003G032082P02LogY) = N3.frac (5516085984016054031641) (1051119662541658328864025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P02LogY ^ 2) = (q11EdgeS003G032082P02LogY * q11EdgeS003G032082P02LogY) := pow_two q11EdgeS003G032082P02LogY
  have hBridge8 : (q11EdgeS003G032082P02LogY ^ 2) = N3.frac (5516085984016054031641) (1051119662541658328864025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1051119662541658328864025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5516085984016054031641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1051119662541658328864025 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G032082P02LogY ^ 2) * q11EdgeS003G032082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G032082P02LogY ^ 2) * q11EdgeS003G032082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G032082P02LogY ^ 2) * q11EdgeS003G032082P02LogH6)) = q11EdgeS003G032082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082P02LogY ^ 2) 5 0 q11EdgeS003G032082P02LogH6 q11EdgeS003G032082P02LogH5 q11EdgeS003G032082P02LogH6_exact hBridge32
theorem q11EdgeS003G032082P02LogH4_exact : hsum (q11EdgeS003G032082P02LogY ^ 2) 4 2 = q11EdgeS003G032082P02LogH4 := by
  have hBridge1 : q11EdgeS003G032082P02LogY = N3.frac (-74270357371) (1025241270405) := rfl
  have hInt2 : (1025241270405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1025241270405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1051119662541658328864025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-74270357371 : Int) * (-74270357371 : Int) * (1051119662541658328864025 : Int) = (5516085984016054031641 : Int) * 1025241270405 * 1025241270405 := rfl
  have hBridge6 : (q11EdgeS003G032082P02LogY * q11EdgeS003G032082P02LogY) = N3.frac (5516085984016054031641) (1051119662541658328864025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P02LogY ^ 2) = (q11EdgeS003G032082P02LogY * q11EdgeS003G032082P02LogY) := pow_two q11EdgeS003G032082P02LogY
  have hBridge8 : (q11EdgeS003G032082P02LogY ^ 2) = N3.frac (5516085984016054031641) (1051119662541658328864025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082P02LogH4 = N3.frac (430072631919051337177372) (3854105429319413872501425) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1051119662541658328864025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11562316287958241617504275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5516085984016054031641 : Int) * (1 : Int) * (11562316287958241617504275 : Int) = (5516085984016054031641 : Int) * 1051119662541658328864025 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G032082P02LogY ^ 2) * q11EdgeS003G032082P02LogH5) = N3.frac (5516085984016054031641) (11562316287958241617504275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11562316287958241617504275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3854105429319413872501425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11562316287958241617504275 + (5516085984016054031641 : Int) * 9) * (3854105429319413872501425 : Int) = (430072631919051337177372 : Int) * 9 * 11562316287958241617504275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G032082P02LogY ^ 2) * q11EdgeS003G032082P02LogH5)) = N3.frac (430072631919051337177372) (3854105429319413872501425) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3854105429319413872501425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3854105429319413872501425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (430072631919051337177372 : Int) * 3854105429319413872501425 = (430072631919051337177372 : Int) * 3854105429319413872501425 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G032082P02LogY ^ 2) * q11EdgeS003G032082P02LogH5)) = q11EdgeS003G032082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082P02LogY ^ 2) 4 1 q11EdgeS003G032082P02LogH5 q11EdgeS003G032082P02LogH4 q11EdgeS003G032082P02LogH5_exact hBridge32
theorem q11EdgeS003G032082P02LogH3_exact : hsum (q11EdgeS003G032082P02LogY ^ 2) 3 3 = q11EdgeS003G032082P02LogH3 := by
  have hBridge1 : q11EdgeS003G032082P02LogY = N3.frac (-74270357371) (1025241270405) := rfl
  have hInt2 : (1025241270405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1025241270405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1051119662541658328864025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-74270357371 : Int) * (-74270357371 : Int) * (1051119662541658328864025 : Int) = (5516085984016054031641 : Int) * 1025241270405 * 1025241270405 := rfl
  have hBridge6 : (q11EdgeS003G032082P02LogY * q11EdgeS003G032082P02LogY) = N3.frac (5516085984016054031641) (1051119662541658328864025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P02LogY ^ 2) = (q11EdgeS003G032082P02LogY * q11EdgeS003G032082P02LogY) := pow_two q11EdgeS003G032082P02LogY
  have hBridge8 : (q11EdgeS003G032082P02LogY ^ 2) = N3.frac (5516085984016054031641) (1051119662541658328864025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082P02LogH3 = N3.frac (4067732221585458527335277495060286192533464327789) (28357881987863368540689097961436285300138106149375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082P02LogH4 = N3.frac (430072631919051337177372) (3854105429319413872501425) := rfl
  have hInt19 : (1051119662541658328864025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3854105429319413872501425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4051125998266195505812728280205183614305443735625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5516085984016054031641 : Int) * (430072631919051337177372 : Int) * (4051125998266195505812728280205183614305443735625 : Int) = (2372317617037574503221316407871796889717227452 : Int) * 1051119662541658328864025 * 3854105429319413872501425 := rfl
  have hBridge23 : ((q11EdgeS003G032082P02LogY ^ 2) * q11EdgeS003G032082P02LogH4) = N3.frac (2372317617037574503221316407871796889717227452) (4051125998266195505812728280205183614305443735625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4051125998266195505812728280205183614305443735625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (28357881987863368540689097961436285300138106149375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4051125998266195505812728280205183614305443735625 + (2372317617037574503221316407871796889717227452 : Int) * 7) * (28357881987863368540689097961436285300138106149375 : Int) = (4067732221585458527335277495060286192533464327789 : Int) * 7 * 4051125998266195505812728280205183614305443735625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G032082P02LogY ^ 2) * q11EdgeS003G032082P02LogH4)) = N3.frac (4067732221585458527335277495060286192533464327789) (28357881987863368540689097961436285300138106149375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (28357881987863368540689097961436285300138106149375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (28357881987863368540689097961436285300138106149375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4067732221585458527335277495060286192533464327789 : Int) * 28357881987863368540689097961436285300138106149375 = (4067732221585458527335277495060286192533464327789 : Int) * 28357881987863368540689097961436285300138106149375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G032082P02LogY ^ 2) * q11EdgeS003G032082P02LogH4)) = q11EdgeS003G032082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082P02LogY ^ 2) 3 2 q11EdgeS003G032082P02LogH4 q11EdgeS003G032082P02LogH3 q11EdgeS003G032082P02LogH4_exact hBridge32
theorem q11EdgeS003G032082P02LogH2_exact : hsum (q11EdgeS003G032082P02LogY ^ 2) 2 4 = q11EdgeS003G032082P02LogH2 := by
  have hBridge1 : q11EdgeS003G032082P02LogY = N3.frac (-74270357371) (1025241270405) := rfl
  have hInt2 : (1025241270405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1025241270405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1051119662541658328864025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-74270357371 : Int) * (-74270357371 : Int) * (1051119662541658328864025 : Int) = (5516085984016054031641 : Int) * 1025241270405 * 1025241270405 := rfl
  have hBridge6 : (q11EdgeS003G032082P02LogY * q11EdgeS003G032082P02LogY) = N3.frac (5516085984016054031641) (1051119662541658328864025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P02LogY ^ 2) = (q11EdgeS003G032082P02LogY * q11EdgeS003G032082P02LogY) := pow_two q11EdgeS003G032082P02LogY
  have hBridge8 : (q11EdgeS003G032082P02LogY ^ 2) = N3.frac (5516085984016054031641) (1051119662541658328864025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082P02LogH2 = N3.frac (854849061398577290801516132663973744307295378137458123570772464506331232) (4258218192211302144334266482438700144600774189912134666236972558673390625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082P02LogH3 = N3.frac (4067732221585458527335277495060286192533464327789) (28357881987863368540689097961436285300138106149375) := rfl
  have hInt19 : (1051119662541658328864025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (28357881987863368540689097961436285300138106149375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4258218192211302144334266482438700144600774189912134666236972558673390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5516085984016054031641 : Int) * (4067732221585458527335277495060286192533464327789 : Int) * (4258218192211302144334266482438700144600774189912134666236972558673390625 : Int) = (3205422956316861934662836176233715387140540155031190323377952771653107 : Int) * 1051119662541658328864025 * 28357881987863368540689097961436285300138106149375 := rfl
  have hBridge23 : ((q11EdgeS003G032082P02LogY ^ 2) * q11EdgeS003G032082P02LogH3) = N3.frac (3205422956316861934662836176233715387140540155031190323377952771653107) (4258218192211302144334266482438700144600774189912134666236972558673390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4258218192211302144334266482438700144600774189912134666236972558673390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4258218192211302144334266482438700144600774189912134666236972558673390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4258218192211302144334266482438700144600774189912134666236972558673390625 + (3205422956316861934662836176233715387140540155031190323377952771653107 : Int) * 5) * (4258218192211302144334266482438700144600774189912134666236972558673390625 : Int) = (854849061398577290801516132663973744307295378137458123570772464506331232 : Int) * 5 * 4258218192211302144334266482438700144600774189912134666236972558673390625 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G032082P02LogY ^ 2) * q11EdgeS003G032082P02LogH3)) = N3.frac (854849061398577290801516132663973744307295378137458123570772464506331232) (4258218192211302144334266482438700144600774189912134666236972558673390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4258218192211302144334266482438700144600774189912134666236972558673390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4258218192211302144334266482438700144600774189912134666236972558673390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (854849061398577290801516132663973744307295378137458123570772464506331232 : Int) * 4258218192211302144334266482438700144600774189912134666236972558673390625 = (854849061398577290801516132663973744307295378137458123570772464506331232 : Int) * 4258218192211302144334266482438700144600774189912134666236972558673390625 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G032082P02LogY ^ 2) * q11EdgeS003G032082P02LogH3)) = q11EdgeS003G032082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082P02LogY ^ 2) 2 3 q11EdgeS003G032082P02LogH3 q11EdgeS003G032082P02LogH2 q11EdgeS003G032082P02LogH3_exact hBridge32
theorem q11EdgeS003G032082P02LogH1_exact : hsum (q11EdgeS003G032082P02LogY ^ 2) 1 5 = q11EdgeS003G032082P02LogH1 := by
  have hBridge1 : q11EdgeS003G032082P02LogY = N3.frac (-74270357371) (1025241270405) := rfl
  have hInt2 : (1025241270405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1025241270405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1051119662541658328864025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-74270357371 : Int) * (-74270357371 : Int) * (1051119662541658328864025 : Int) = (5516085984016054031641 : Int) * 1025241270405 * 1025241270405 := rfl
  have hBridge6 : (q11EdgeS003G032082P02LogY * q11EdgeS003G032082P02LogY) = N3.frac (5516085984016054031641) (1051119662541658328864025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P02LogY ^ 2) = (q11EdgeS003G032082P02LogY * q11EdgeS003G032082P02LogY) := pow_two q11EdgeS003G032082P02LogY
  have hBridge8 : (q11EdgeS003G032082P02LogY ^ 2) = N3.frac (5516085984016054031641) (1051119662541658328864025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082P02LogH1 = N3.frac (1496681044001328068893235212432602949402535088460963337919621648982425723874571191491093799433587) (4475896869225894292464072915767179222954719171745678267725534657439638285052279629036151334765625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082P02LogH2 = N3.frac (854849061398577290801516132663973744307295378137458123570772464506331232) (4258218192211302144334266482438700144600774189912134666236972558673390625) := rfl
  have hInt19 : (1051119662541658328864025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4258218192211302144334266482438700144600774189912134666236972558673390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4475896869225894292464072915767179222954719171745678267725534657439638285052279629036151334765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5516085984016054031641 : Int) * (854849061398577290801516132663973744307295378137458123570772464506331232 : Int) * (4475896869225894292464072915767179222954719171745678267725534657439638285052279629036151334765625 : Int) = (4715420926029971405210907176876541750962031212403915344443429835879628857144648479043354511712 : Int) * 1051119662541658328864025 * 4258218192211302144334266482438700144600774189912134666236972558673390625 := rfl
  have hBridge23 : ((q11EdgeS003G032082P02LogY ^ 2) * q11EdgeS003G032082P02LogH2) = N3.frac (4715420926029971405210907176876541750962031212403915344443429835879628857144648479043354511712) (4475896869225894292464072915767179222954719171745678267725534657439638285052279629036151334765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4475896869225894292464072915767179222954719171745678267725534657439638285052279629036151334765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4475896869225894292464072915767179222954719171745678267725534657439638285052279629036151334765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4475896869225894292464072915767179222954719171745678267725534657439638285052279629036151334765625 + (4715420926029971405210907176876541750962031212403915344443429835879628857144648479043354511712 : Int) * 3) * (4475896869225894292464072915767179222954719171745678267725534657439638285052279629036151334765625 : Int) = (1496681044001328068893235212432602949402535088460963337919621648982425723874571191491093799433587 : Int) * 3 * 4475896869225894292464072915767179222954719171745678267725534657439638285052279629036151334765625 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G032082P02LogY ^ 2) * q11EdgeS003G032082P02LogH2)) = N3.frac (1496681044001328068893235212432602949402535088460963337919621648982425723874571191491093799433587) (4475896869225894292464072915767179222954719171745678267725534657439638285052279629036151334765625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4475896869225894292464072915767179222954719171745678267725534657439638285052279629036151334765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4475896869225894292464072915767179222954719171745678267725534657439638285052279629036151334765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1496681044001328068893235212432602949402535088460963337919621648982425723874571191491093799433587 : Int) * 4475896869225894292464072915767179222954719171745678267725534657439638285052279629036151334765625 = (1496681044001328068893235212432602949402535088460963337919621648982425723874571191491093799433587 : Int) * 4475896869225894292464072915767179222954719171745678267725534657439638285052279629036151334765625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G032082P02LogY ^ 2) * q11EdgeS003G032082P02LogH2)) = q11EdgeS003G032082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082P02LogY ^ 2) 1 4 q11EdgeS003G032082P02LogH2 q11EdgeS003G032082P02LogH1 q11EdgeS003G032082P02LogH2_exact hBridge32
theorem q11EdgeS003G032082P02LogH0_exact : hsum (q11EdgeS003G032082P02LogY ^ 2) 0 6 = q11EdgeS003G032082P02LogH0 := by
  have hBridge1 : q11EdgeS003G032082P02LogY = N3.frac (-74270357371) (1025241270405) := rfl
  have hInt2 : (1025241270405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1025241270405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1051119662541658328864025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-74270357371 : Int) * (-74270357371 : Int) * (1051119662541658328864025 : Int) = (5516085984016054031641 : Int) * 1025241270405 * 1025241270405 := rfl
  have hBridge6 : (q11EdgeS003G032082P02LogY * q11EdgeS003G032082P02LogY) = N3.frac (5516085984016054031641) (1051119662541658328864025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P02LogY ^ 2) = (q11EdgeS003G032082P02LogY * q11EdgeS003G032082P02LogY) := pow_two q11EdgeS003G032082P02LogY
  have hBridge8 : (q11EdgeS003G032082P02LogY ^ 2) = N3.frac (5516085984016054031641) (1051119662541658328864025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082P02LogH0 = N3.frac (4712959028081345269498229462940066724296180426677824143342961707722902739291627221583871639737078910720197780109445266892) (4704703206751987028695184819558287947196392793337966725123169661986947510312774132802453422474170489240827366395869140625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082P02LogH1 = N3.frac (1496681044001328068893235212432602949402535088460963337919621648982425723874571191491093799433587) (4475896869225894292464072915767179222954719171745678267725534657439638285052279629036151334765625) := rfl
  have hInt19 : (1051119662541658328864025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4475896869225894292464072915767179222954719171745678267725534657439638285052279629036151334765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4704703206751987028695184819558287947196392793337966725123169661986947510312774132802453422474170489240827366395869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5516085984016054031641 : Int) * (1496681044001328068893235212432602949402535088460963337919621648982425723874571191491093799433587 : Int) * (4704703206751987028695184819558287947196392793337966725123169661986947510312774132802453422474170489240827366395869140625 : Int) = (8255821329358240803044643381778777099787633339857418219792045735955228978853088781418217262908421479370413713576126267 : Int) * 1051119662541658328864025 * 4475896869225894292464072915767179222954719171745678267725534657439638285052279629036151334765625 := rfl
  have hBridge23 : ((q11EdgeS003G032082P02LogY ^ 2) * q11EdgeS003G032082P02LogH1) = N3.frac (8255821329358240803044643381778777099787633339857418219792045735955228978853088781418217262908421479370413713576126267) (4704703206751987028695184819558287947196392793337966725123169661986947510312774132802453422474170489240827366395869140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4704703206751987028695184819558287947196392793337966725123169661986947510312774132802453422474170489240827366395869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4704703206751987028695184819558287947196392793337966725123169661986947510312774132802453422474170489240827366395869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4704703206751987028695184819558287947196392793337966725123169661986947510312774132802453422474170489240827366395869140625 + (8255821329358240803044643381778777099787633339857418219792045735955228978853088781418217262908421479370413713576126267 : Int) * 1) * (4704703206751987028695184819558287947196392793337966725123169661986947510312774132802453422474170489240827366395869140625 : Int) = (4712959028081345269498229462940066724296180426677824143342961707722902739291627221583871639737078910720197780109445266892 : Int) * 1 * 4704703206751987028695184819558287947196392793337966725123169661986947510312774132802453422474170489240827366395869140625 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G032082P02LogY ^ 2) * q11EdgeS003G032082P02LogH1)) = N3.frac (4712959028081345269498229462940066724296180426677824143342961707722902739291627221583871639737078910720197780109445266892) (4704703206751987028695184819558287947196392793337966725123169661986947510312774132802453422474170489240827366395869140625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4704703206751987028695184819558287947196392793337966725123169661986947510312774132802453422474170489240827366395869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4704703206751987028695184819558287947196392793337966725123169661986947510312774132802453422474170489240827366395869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4712959028081345269498229462940066724296180426677824143342961707722902739291627221583871639737078910720197780109445266892 : Int) * 4704703206751987028695184819558287947196392793337966725123169661986947510312774132802453422474170489240827366395869140625 = (4712959028081345269498229462940066724296180426677824143342961707722902739291627221583871639737078910720197780109445266892 : Int) * 4704703206751987028695184819558287947196392793337966725123169661986947510312774132802453422474170489240827366395869140625 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G032082P02LogY ^ 2) * q11EdgeS003G032082P02LogH1)) = q11EdgeS003G032082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082P02LogY ^ 2) 0 5 q11EdgeS003G032082P02LogH1 q11EdgeS003G032082P02LogH0 q11EdgeS003G032082P02LogH1_exact hBridge32
theorem q11EdgeS003G032082P02LogP0_exact : (q11EdgeS003G032082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G032082P02LogP0 := by
  have hBridge1 : q11EdgeS003G032082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G032082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G032082P02LogP1_exact : (q11EdgeS003G032082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G032082P02LogP1 := by
  have hBridge1 : q11EdgeS003G032082P02LogP1 = N3.frac (5516085984016054031641) (1051119662541658328864025) := rfl
  have hBridge2 : q11EdgeS003G032082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G032082P02LogY = N3.frac (-74270357371) (1025241270405) := rfl
  have hInt4 : (1025241270405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1025241270405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1051119662541658328864025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-74270357371 : Int) * (-74270357371 : Int) * (1051119662541658328864025 : Int) = (5516085984016054031641 : Int) * 1025241270405 * 1025241270405 := rfl
  have hBridge8 : (q11EdgeS003G032082P02LogY * q11EdgeS003G032082P02LogY) = N3.frac (5516085984016054031641) (1051119662541658328864025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P02LogY ^ 2) = (q11EdgeS003G032082P02LogY * q11EdgeS003G032082P02LogY) := pow_two q11EdgeS003G032082P02LogY
  have hBridge10 : (q11EdgeS003G032082P02LogY ^ 2) = N3.frac (5516085984016054031641) (1051119662541658328864025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1051119662541658328864025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1051119662541658328864025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (5516085984016054031641 : Int) * (1051119662541658328864025 : Int) = (5516085984016054031641 : Int) * 1 * 1051119662541658328864025 := rfl
  have hBridge15 : (q11EdgeS003G032082P02LogP0 * (q11EdgeS003G032082P02LogY ^ 2)) = N3.frac (5516085984016054031641) (1051119662541658328864025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1051119662541658328864025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1051119662541658328864025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5516085984016054031641 : Int) * 1051119662541658328864025 = (5516085984016054031641 : Int) * 1051119662541658328864025 := rfl
  have hBridge19 : (q11EdgeS003G032082P02LogP0 * (q11EdgeS003G032082P02LogY ^ 2)) = q11EdgeS003G032082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P02LogY ^ 2) 0 q11EdgeS003G032082P02LogP0 q11EdgeS003G032082P02LogP1 q11EdgeS003G032082P02LogP0_exact hBridge19
theorem q11EdgeS003G032082P02LogP2_exact : (q11EdgeS003G032082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G032082P02LogP2 := by
  have hBridge1 : q11EdgeS003G032082P02LogP2 = N3.frac (30427204583058359093843482971419930229152881) (1104852544981689683403471349146868258446939200625) := rfl
  have hBridge2 : q11EdgeS003G032082P02LogP1 = N3.frac (5516085984016054031641) (1051119662541658328864025) := rfl
  have hBridge3 : q11EdgeS003G032082P02LogY = N3.frac (-74270357371) (1025241270405) := rfl
  have hInt4 : (1025241270405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1025241270405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1051119662541658328864025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-74270357371 : Int) * (-74270357371 : Int) * (1051119662541658328864025 : Int) = (5516085984016054031641 : Int) * 1025241270405 * 1025241270405 := rfl
  have hBridge8 : (q11EdgeS003G032082P02LogY * q11EdgeS003G032082P02LogY) = N3.frac (5516085984016054031641) (1051119662541658328864025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P02LogY ^ 2) = (q11EdgeS003G032082P02LogY * q11EdgeS003G032082P02LogY) := pow_two q11EdgeS003G032082P02LogY
  have hBridge10 : (q11EdgeS003G032082P02LogY ^ 2) = N3.frac (5516085984016054031641) (1051119662541658328864025) := hBridge9.trans hBridge8
  have hInt11 : (1051119662541658328864025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1051119662541658328864025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1104852544981689683403471349146868258446939200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5516085984016054031641 : Int) * (5516085984016054031641 : Int) * (1104852544981689683403471349146868258446939200625 : Int) = (30427204583058359093843482971419930229152881 : Int) * 1051119662541658328864025 * 1051119662541658328864025 := rfl
  have hBridge15 : (q11EdgeS003G032082P02LogP1 * (q11EdgeS003G032082P02LogY ^ 2)) = N3.frac (30427204583058359093843482971419930229152881) (1104852544981689683403471349146868258446939200625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1104852544981689683403471349146868258446939200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1104852544981689683403471349146868258446939200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30427204583058359093843482971419930229152881 : Int) * 1104852544981689683403471349146868258446939200625 = (30427204583058359093843482971419930229152881 : Int) * 1104852544981689683403471349146868258446939200625 := rfl
  have hBridge19 : (q11EdgeS003G032082P02LogP1 * (q11EdgeS003G032082P02LogY ^ 2)) = q11EdgeS003G032082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P02LogY ^ 2) 1 q11EdgeS003G032082P02LogP1 q11EdgeS003G032082P02LogP2 q11EdgeS003G032082P02LogP1_exact hBridge19
theorem q11EdgeS003G032082P02LogP3_exact : (q11EdgeS003G032082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G032082P02LogP3 := by
  have hBridge1 : q11EdgeS003G032082P02LogP3 = N3.frac (167839076733397257756712576217834253079212935335916736732200307721) (1161332234239446039363890858846918221254756597248763999882810697820015625) := rfl
  have hBridge2 : q11EdgeS003G032082P02LogP2 = N3.frac (30427204583058359093843482971419930229152881) (1104852544981689683403471349146868258446939200625) := rfl
  have hBridge3 : q11EdgeS003G032082P02LogY = N3.frac (-74270357371) (1025241270405) := rfl
  have hInt4 : (1025241270405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1025241270405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1051119662541658328864025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-74270357371 : Int) * (-74270357371 : Int) * (1051119662541658328864025 : Int) = (5516085984016054031641 : Int) * 1025241270405 * 1025241270405 := rfl
  have hBridge8 : (q11EdgeS003G032082P02LogY * q11EdgeS003G032082P02LogY) = N3.frac (5516085984016054031641) (1051119662541658328864025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P02LogY ^ 2) = (q11EdgeS003G032082P02LogY * q11EdgeS003G032082P02LogY) := pow_two q11EdgeS003G032082P02LogY
  have hBridge10 : (q11EdgeS003G032082P02LogY ^ 2) = N3.frac (5516085984016054031641) (1051119662541658328864025) := hBridge9.trans hBridge8
  have hInt11 : (1104852544981689683403471349146868258446939200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1051119662541658328864025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1161332234239446039363890858846918221254756597248763999882810697820015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30427204583058359093843482971419930229152881 : Int) * (5516085984016054031641 : Int) * (1161332234239446039363890858846918221254756597248763999882810697820015625 : Int) = (167839076733397257756712576217834253079212935335916736732200307721 : Int) * 1104852544981689683403471349146868258446939200625 * 1051119662541658328864025 := rfl
  have hBridge15 : (q11EdgeS003G032082P02LogP2 * (q11EdgeS003G032082P02LogY ^ 2)) = N3.frac (167839076733397257756712576217834253079212935335916736732200307721) (1161332234239446039363890858846918221254756597248763999882810697820015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1161332234239446039363890858846918221254756597248763999882810697820015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1161332234239446039363890858846918221254756597248763999882810697820015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (167839076733397257756712576217834253079212935335916736732200307721 : Int) * 1161332234239446039363890858846918221254756597248763999882810697820015625 = (167839076733397257756712576217834253079212935335916736732200307721 : Int) * 1161332234239446039363890858846918221254756597248763999882810697820015625 := rfl
  have hBridge19 : (q11EdgeS003G032082P02LogP2 * (q11EdgeS003G032082P02LogY ^ 2)) = q11EdgeS003G032082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P02LogY ^ 2) 2 q11EdgeS003G032082P02LogP2 q11EdgeS003G032082P02LogP3 q11EdgeS003G032082P02LogP2_exact hBridge19
theorem q11EdgeS003G032082P02LogP4_exact : (q11EdgeS003G032082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G032082P02LogP4 := by
  have hBridge1 : q11EdgeS003G032082P02LogP4 = N3.frac (925814778739287612064311710089176150624099049565375929422767373155535293147702870600161) (1220699146152516625217474431572867060805832501385184982106963997483537714105167171555314000390625) := rfl
  have hBridge2 : q11EdgeS003G032082P02LogP3 = N3.frac (167839076733397257756712576217834253079212935335916736732200307721) (1161332234239446039363890858846918221254756597248763999882810697820015625) := rfl
  have hBridge3 : q11EdgeS003G032082P02LogY = N3.frac (-74270357371) (1025241270405) := rfl
  have hInt4 : (1025241270405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1025241270405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1051119662541658328864025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-74270357371 : Int) * (-74270357371 : Int) * (1051119662541658328864025 : Int) = (5516085984016054031641 : Int) * 1025241270405 * 1025241270405 := rfl
  have hBridge8 : (q11EdgeS003G032082P02LogY * q11EdgeS003G032082P02LogY) = N3.frac (5516085984016054031641) (1051119662541658328864025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P02LogY ^ 2) = (q11EdgeS003G032082P02LogY * q11EdgeS003G032082P02LogY) := pow_two q11EdgeS003G032082P02LogY
  have hBridge10 : (q11EdgeS003G032082P02LogY ^ 2) = N3.frac (5516085984016054031641) (1051119662541658328864025) := hBridge9.trans hBridge8
  have hInt11 : (1161332234239446039363890858846918221254756597248763999882810697820015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1051119662541658328864025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1220699146152516625217474431572867060805832501385184982106963997483537714105167171555314000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (167839076733397257756712576217834253079212935335916736732200307721 : Int) * (5516085984016054031641 : Int) * (1220699146152516625217474431572867060805832501385184982106963997483537714105167171555314000390625 : Int) = (925814778739287612064311710089176150624099049565375929422767373155535293147702870600161 : Int) * 1161332234239446039363890858846918221254756597248763999882810697820015625 * 1051119662541658328864025 := rfl
  have hBridge15 : (q11EdgeS003G032082P02LogP3 * (q11EdgeS003G032082P02LogY ^ 2)) = N3.frac (925814778739287612064311710089176150624099049565375929422767373155535293147702870600161) (1220699146152516625217474431572867060805832501385184982106963997483537714105167171555314000390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1220699146152516625217474431572867060805832501385184982106963997483537714105167171555314000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1220699146152516625217474431572867060805832501385184982106963997483537714105167171555314000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (925814778739287612064311710089176150624099049565375929422767373155535293147702870600161 : Int) * 1220699146152516625217474431572867060805832501385184982106963997483537714105167171555314000390625 = (925814778739287612064311710089176150624099049565375929422767373155535293147702870600161 : Int) * 1220699146152516625217474431572867060805832501385184982106963997483537714105167171555314000390625 := rfl
  have hBridge19 : (q11EdgeS003G032082P02LogP3 * (q11EdgeS003G032082P02LogY ^ 2)) = q11EdgeS003G032082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P02LogY ^ 2) 3 q11EdgeS003G032082P02LogP3 q11EdgeS003G032082P02LogP4 q11EdgeS003G032082P02LogP3_exact hBridge19
theorem q11EdgeS003G032082P02LogP5_exact : (q11EdgeS003G032082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G032082P02LogP5 := by
  have hBridge1 : q11EdgeS003G032082P02LogP5 = N3.frac (5106873924798708646804365068043855748085324072789033324018740890024758972823796463924599192614505513353694201) (1283100874568723735098686768970442167417198034546718197760864453269167502812574763491578206129319224338407463562509765625) := rfl
  have hBridge2 : q11EdgeS003G032082P02LogP4 = N3.frac (925814778739287612064311710089176150624099049565375929422767373155535293147702870600161) (1220699146152516625217474431572867060805832501385184982106963997483537714105167171555314000390625) := rfl
  have hBridge3 : q11EdgeS003G032082P02LogY = N3.frac (-74270357371) (1025241270405) := rfl
  have hInt4 : (1025241270405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1025241270405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1051119662541658328864025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-74270357371 : Int) * (-74270357371 : Int) * (1051119662541658328864025 : Int) = (5516085984016054031641 : Int) * 1025241270405 * 1025241270405 := rfl
  have hBridge8 : (q11EdgeS003G032082P02LogY * q11EdgeS003G032082P02LogY) = N3.frac (5516085984016054031641) (1051119662541658328864025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P02LogY ^ 2) = (q11EdgeS003G032082P02LogY * q11EdgeS003G032082P02LogY) := pow_two q11EdgeS003G032082P02LogY
  have hBridge10 : (q11EdgeS003G032082P02LogY ^ 2) = N3.frac (5516085984016054031641) (1051119662541658328864025) := hBridge9.trans hBridge8
  have hInt11 : (1220699146152516625217474431572867060805832501385184982106963997483537714105167171555314000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1051119662541658328864025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1283100874568723735098686768970442167417198034546718197760864453269167502812574763491578206129319224338407463562509765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (925814778739287612064311710089176150624099049565375929422767373155535293147702870600161 : Int) * (5516085984016054031641 : Int) * (1283100874568723735098686768970442167417198034546718197760864453269167502812574763491578206129319224338407463562509765625 : Int) = (5106873924798708646804365068043855748085324072789033324018740890024758972823796463924599192614505513353694201 : Int) * 1220699146152516625217474431572867060805832501385184982106963997483537714105167171555314000390625 * 1051119662541658328864025 := rfl
  have hBridge15 : (q11EdgeS003G032082P02LogP4 * (q11EdgeS003G032082P02LogY ^ 2)) = N3.frac (5106873924798708646804365068043855748085324072789033324018740890024758972823796463924599192614505513353694201) (1283100874568723735098686768970442167417198034546718197760864453269167502812574763491578206129319224338407463562509765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1283100874568723735098686768970442167417198034546718197760864453269167502812574763491578206129319224338407463562509765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1283100874568723735098686768970442167417198034546718197760864453269167502812574763491578206129319224338407463562509765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5106873924798708646804365068043855748085324072789033324018740890024758972823796463924599192614505513353694201 : Int) * 1283100874568723735098686768970442167417198034546718197760864453269167502812574763491578206129319224338407463562509765625 = (5106873924798708646804365068043855748085324072789033324018740890024758972823796463924599192614505513353694201 : Int) * 1283100874568723735098686768970442167417198034546718197760864453269167502812574763491578206129319224338407463562509765625 := rfl
  have hBridge19 : (q11EdgeS003G032082P02LogP4 * (q11EdgeS003G032082P02LogY ^ 2)) = q11EdgeS003G032082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P02LogY ^ 2) 4 q11EdgeS003G032082P02LogP4 q11EdgeS003G032082P02LogP5 q11EdgeS003G032082P02LogP4_exact hBridge19
theorem q11EdgeS003G032082P02LogP6_exact : (q11EdgeS003G032082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G032082P02LogP6 := by
  have hBridge1 : q11EdgeS003G032082P02LogP6 = N3.frac (28169955678719212703512480865027656559670582132164784025361001304894858654497018558146355126748179607777513741785127938727092213841) (1348692558283583563691173025840794374501007432443392614779755149633653514990479947512284619258694954615746289102386316420431690586706875244140625) := rfl
  have hBridge2 : q11EdgeS003G032082P02LogP5 = N3.frac (5106873924798708646804365068043855748085324072789033324018740890024758972823796463924599192614505513353694201) (1283100874568723735098686768970442167417198034546718197760864453269167502812574763491578206129319224338407463562509765625) := rfl
  have hBridge3 : q11EdgeS003G032082P02LogY = N3.frac (-74270357371) (1025241270405) := rfl
  have hInt4 : (1025241270405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1025241270405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1051119662541658328864025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-74270357371 : Int) * (-74270357371 : Int) * (1051119662541658328864025 : Int) = (5516085984016054031641 : Int) * 1025241270405 * 1025241270405 := rfl
  have hBridge8 : (q11EdgeS003G032082P02LogY * q11EdgeS003G032082P02LogY) = N3.frac (5516085984016054031641) (1051119662541658328864025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P02LogY ^ 2) = (q11EdgeS003G032082P02LogY * q11EdgeS003G032082P02LogY) := pow_two q11EdgeS003G032082P02LogY
  have hBridge10 : (q11EdgeS003G032082P02LogY ^ 2) = N3.frac (5516085984016054031641) (1051119662541658328864025) := hBridge9.trans hBridge8
  have hInt11 : (1283100874568723735098686768970442167417198034546718197760864453269167502812574763491578206129319224338407463562509765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1051119662541658328864025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1348692558283583563691173025840794374501007432443392614779755149633653514990479947512284619258694954615746289102386316420431690586706875244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5106873924798708646804365068043855748085324072789033324018740890024758972823796463924599192614505513353694201 : Int) * (5516085984016054031641 : Int) * (1348692558283583563691173025840794374501007432443392614779755149633653514990479947512284619258694954615746289102386316420431690586706875244140625 : Int) = (28169955678719212703512480865027656559670582132164784025361001304894858654497018558146355126748179607777513741785127938727092213841 : Int) * 1283100874568723735098686768970442167417198034546718197760864453269167502812574763491578206129319224338407463562509765625 * 1051119662541658328864025 := rfl
  have hBridge15 : (q11EdgeS003G032082P02LogP5 * (q11EdgeS003G032082P02LogY ^ 2)) = N3.frac (28169955678719212703512480865027656559670582132164784025361001304894858654497018558146355126748179607777513741785127938727092213841) (1348692558283583563691173025840794374501007432443392614779755149633653514990479947512284619258694954615746289102386316420431690586706875244140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1348692558283583563691173025840794374501007432443392614779755149633653514990479947512284619258694954615746289102386316420431690586706875244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1348692558283583563691173025840794374501007432443392614779755149633653514990479947512284619258694954615746289102386316420431690586706875244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28169955678719212703512480865027656559670582132164784025361001304894858654497018558146355126748179607777513741785127938727092213841 : Int) * 1348692558283583563691173025840794374501007432443392614779755149633653514990479947512284619258694954615746289102386316420431690586706875244140625 = (28169955678719212703512480865027656559670582132164784025361001304894858654497018558146355126748179607777513741785127938727092213841 : Int) * 1348692558283583563691173025840794374501007432443392614779755149633653514990479947512284619258694954615746289102386316420431690586706875244140625 := rfl
  have hBridge19 : (q11EdgeS003G032082P02LogP5 * (q11EdgeS003G032082P02LogY ^ 2)) = q11EdgeS003G032082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P02LogY ^ 2) 5 q11EdgeS003G032082P02LogP5 q11EdgeS003G032082P02LogP6 q11EdgeS003G032082P02LogP5_exact hBridge19
def q11EdgeS003G032082P02LogPositive : QI := ⟨((682332975477 : Rat) / 549755813888), ((341166487739 : Rat) / 274877906944)⟩
theorem q11EdgeS003G032082P02LogPositive_exact : logPos q11EdgeS003G032082P02LogArgument q11EdgeS003G032082P02LogK = q11EdgeS003G032082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G032082P02LogArgument q11EdgeS003G032082P02LogK q11EdgeS003G032082P02LogDown q11EdgeS003G032082P02LogUp q11EdgeS003G032082P02LogY q11EdgeS003G032082P02LogH0 q11EdgeS003G032082P02LogP6 q11EdgeS003G032082P02LogPositive
    q11EdgeS003G032082P02LogDown_exact q11EdgeS003G032082P02LogUp_exact q11EdgeS003G032082P02LogY_exact q11EdgeS003G032082P02LogH0_exact q11EdgeS003G032082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082P02LogDown = N3.frac (475485456517) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G032082P02LogUp = N3.frac (950970913035) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G032082P02LogY = N3.frac (-74270357371) (1025241270405) := rfl
  have hBridge7 : q11EdgeS003G032082P02LogH0 = N3.frac (4712959028081345269498229462940066724296180426677824143342961707722902739291627221583871639737078910720197780109445266892) (4704703206751987028695184819558287947196392793337966725123169661986947510312774132802453422474170489240827366395869140625) := rfl
  have hBridge8 : q11EdgeS003G032082P02LogP6 = N3.frac (28169955678719212703512480865027656559670582132164784025361001304894858654497018558146355126748179607777513741785127938727092213841) (1348692558283583563691173025840794374501007432443392614779755149633653514990479947512284619258694954615746289102386316420431690586706875244140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (475485456517 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 475485456516 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G032082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1025241270405 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1025241270404 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-74270357371 : Int) * 1 < (0 : Int) * 1025241270405 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74270357370 rfl
  have hBridge16 : q11EdgeS003G032082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G032082P02LogY) = N3.frac (74270357371) (1025241270405) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-74270357371) (1025241270405))
  have hInt18 : (1025241270405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4704703206751987028695184819558287947196392793337966725123169661986947510312774132802453422474170489240827366395869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4823455892568884555057532473910209825930429305475203625784895894355852502001120390814209529758258730687826233116991283878510595703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-74270357371 : Int) * (4712959028081345269498229462940066724296180426677824143342961707722902739291627221583871639737078910720197780109445266892 : Int) * (4823455892568884555057532473910209825930429305475203625784895894355852502001120390814209529758258730687826233116991283878510595703125 : Int) = (-350033151290482337624073808064320155968062648739657261406773696650148437088663997135145951333064615178816492116529375464633314460932 : Int) * 1025241270405 * 4704703206751987028695184819558287947196392793337966725123169661986947510312774132802453422474170489240827366395869140625 := rfl
  have hBridge22 : (q11EdgeS003G032082P02LogY * q11EdgeS003G032082P02LogH0) = N3.frac (-350033151290482337624073808064320155968062648739657261406773696650148437088663997135145951333064615178816492116529375464633314460932) (4823455892568884555057532473910209825930429305475203625784895894355852502001120390814209529758258730687826233116991283878510595703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4823455892568884555057532473910209825930429305475203625784895894355852502001120390814209529758258730687826233116991283878510595703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4823455892568884555057532473910209825930429305475203625784895894355852502001120390814209529758258730687826233116991283878510595703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-350033151290482337624073808064320155968062648739657261406773696650148437088663997135145951333064615178816492116529375464633314460932 : Int) * (4823455892568884555057532473910209825930429305475203625784895894355852502001120390814209529758258730687826233116991283878510595703125 : Int) = (-700066302580964675248147616128640311936125297479314522813547393300296874177327994270291902666129230357632984233058750929266628921864 : Int) * 1 * 4823455892568884555057532473910209825930429305475203625784895894355852502001120390814209529758258730687826233116991283878510595703125 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G032082P02LogY * q11EdgeS003G032082P02LogH0)) = N3.frac (-700066302580964675248147616128640311936125297479314522813547393300296874177327994270291902666129230357632984233058750929266628921864) (4823455892568884555057532473910209825930429305475203625784895894355852502001120390814209529758258730687826233116991283878510595703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1025241270405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1348692558283583563691173025840794374501007432443392614779755149633653514990479947512284619258694954615746289102386316420431690586706875244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1382735271840430719094715464097683917787790197990611057624990948885247800050433372868172402392726144612611544056494954163971698555637236580650578907470703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (74270357371 : Int) * (28169955678719212703512480865027656559670582132164784025361001304894858654497018558146355126748179607777513741785127938727092213841 : Int) * (1382735271840430719094715464097683917787790197990611057624990948885247800050433372868172402392726144612611544056494954163971698555637236580650578907470703125 : Int) = (2092192675383706787053635020804403268485386520991485663424593494200938483850025784567548938584665300593330556660244867502217729561642622572011 : Int) * 1025241270405 * 1348692558283583563691173025840794374501007432443392614779755149633653514990479947512284619258694954615746289102386316420431690586706875244140625 := rfl
  have hBridge32 : ((-q11EdgeS003G032082P02LogY) * q11EdgeS003G032082P02LogP6) = N3.frac (2092192675383706787053635020804403268485386520991485663424593494200938483850025784567548938584665300593330556660244867502217729561642622572011) (1382735271840430719094715464097683917787790197990611057624990948885247800050433372868172402392726144612611544056494954163971698555637236580650578907470703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1025241270405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1025241270405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1051119662541658328864025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-74270357371 : Int) * (-74270357371 : Int) * (1051119662541658328864025 : Int) = (5516085984016054031641 : Int) * 1025241270405 * 1025241270405 := rfl
  have hBridge37 : (q11EdgeS003G032082P02LogY * q11EdgeS003G032082P02LogY) = N3.frac (5516085984016054031641) (1051119662541658328864025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G032082P02LogY ^ 2) = (q11EdgeS003G032082P02LogY * q11EdgeS003G032082P02LogY) := pow_two q11EdgeS003G032082P02LogY
  have hBridge39 : (q11EdgeS003G032082P02LogY ^ 2) = N3.frac (5516085984016054031641) (1051119662541658328864025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1051119662541658328864025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1051119662541658328864025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1051119662541658328864025 - (5516085984016054031641 : Int) * 1) * (1051119662541658328864025 : Int) = (1045603576557642274832384 : Int) * 1 * 1051119662541658328864025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G032082P02LogY ^ 2)) = N3.frac (1045603576557642274832384) (1051119662541658328864025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1382735271840430719094715464097683917787790197990611057624990948885247800050433372868172402392726144612611544056494954163971698555637236580650578907470703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1051119662541658328864025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1375478927083107390977755864107943938534637799708818404517516533117437418776758575052868533700623323658574482661767405314891956516760980600704204800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1045603576557642274832384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2092192675383706787053635020804403268485386520991485663424593494200938483850025784567548938584665300593330556660244867502217729561642622572011 : Int) * 1051119662541658328864025 * (1375478927083107390977755864107943938534637799708818404517516533117437418776758575052868533700623323658574482661767405314891956516760980600704204800000000000 : Int) = (2092192675383706787053635020804403268485386520991485663424593494200938483850025784567548938584665300593330556660244867502217729561642622572011 : Int) * 1382735271840430719094715464097683917787790197990611057624990948885247800050433372868172402392726144612611544056494954163971698555637236580650578907470703125 * (1045603576557642274832384 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G032082P02LogY) * q11EdgeS003G032082P02LogP6) / ((1 : Rat) - (q11EdgeS003G032082P02LogY ^ 2))) = N3.frac (2092192675383706787053635020804403268485386520991485663424593494200938483850025784567548938584665300593330556660244867502217729561642622572011) (1375478927083107390977755864107943938534637799708818404517516533117437418776758575052868533700623323658574482661767405314891956516760980600704204800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1375478927083107390977755864107943938534637799708818404517516533117437418776758575052868533700623323658574482661767405314891956516760980600704204800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (687739463541553695488877932053971969267318899854409202258758266558718709388379287526434266850311661829287241330883702657445978258380490300352102400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2092192675383706787053635020804403268485386520991485663424593494200938483850025784567548938584665300593330556660244867502217729561642622572011 : Int) * (687739463541553695488877932053971969267318899854409202258758266558718709388379287526434266850311661829287241330883702657445978258380490300352102400000000000 : Int) = (2092192675383706787053635020804403268485386520991485663424593494200938483850025784567548938584665300593330556660244867502217729561642622572011 : Int) * 1 * 1375478927083107390977755864107943938534637799708818404517516533117437418776758575052868533700623323658574482661767405314891956516760980600704204800000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G032082P02LogY) * q11EdgeS003G032082P02LogP6) / ((1 : Rat) - (q11EdgeS003G032082P02LogY ^ 2)))) = N3.frac (2092192675383706787053635020804403268485386520991485663424593494200938483850025784567548938584665300593330556660244867502217729561642622572011) (687739463541553695488877932053971969267318899854409202258758266558718709388379287526434266850311661829287241330883702657445978258380490300352102400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G032082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G032082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G032082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G032082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((950970913035 : Int) * 549755813888 - (475485456517 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G032082P02LogUp - q11EdgeS003G032082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (950970913034 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (475485456517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (950970913034 : Int) = (1 : Int) * 1099511627776 * (475485456517 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G032082P02LogUp - q11EdgeS003G032082P02LogDown) / q11EdgeS003G032082P02LogDown) = N3.frac (1) (950970913034) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (4823455892568884555057532473910209825930429305475203625784895894355852502001120390814209529758258730687826233116991283878510595703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (687739463541553695488877932053971969267318899854409202258758266558718709388379287526434266850311661829287241330883702657445978258380490300352102400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1513026819791418130075531450518738332388101579679700244969268186429181160654434432558155387070685656024431930927944145846381152168437078660774625280000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-700066302580964675248147616128640311936125297479314522813547393300296874177327994270291902666129230357632984233058750929266628921864 : Int) * 687739463541553695488877932053971969267318899854409202258758266558718709388379287526434266850311661829287241330883702657445978258380490300352102400000000000 - (2092192675383706787053635020804403268485386520991485663424593494200938483850025784567548938584665300593330556660244867502217729561642622572011 : Int) * 4823455892568884555057532473910209825930429305475203625784895894355852502001120390814209529758258730687826233116991283878510595703125) * (1513026819791418130075531450518738332388101579679700244969268186429181160654434432558155387070685656024431930927944145846381152168437078660774625280000000000 : Int) = (-219597548941846980666051954542906669206718647689646900488899143396538146005432628909705299839380305538448414997555740704286106153652181206046960491939511557 : Int) * 4823455892568884555057532473910209825930429305475203625784895894355852502001120390814209529758258730687826233116991283878510595703125 * 687739463541553695488877932053971969267318899854409202258758266558718709388379287526434266850311661829287241330883702657445978258380490300352102400000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G032082P02LogY * q11EdgeS003G032082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G032082P02LogY) * q11EdgeS003G032082P02LogP6) / ((1 : Rat) - (q11EdgeS003G032082P02LogY ^ 2))))) = N3.frac (-219597548941846980666051954542906669206718647689646900488899143396538146005432628909705299839380305538448414997555740704286106153652181206046960491939511557) (1513026819791418130075531450518738332388101579679700244969268186429181160654434432558155387070685656024431930927944145846381152168437078660774625280000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G032082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1513026819791418130075531450518738332388101579679700244969268186429181160654434432558155387070685656024431930927944145846381152168437078660774625280000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (73878262685127838382594309107360270136137772445297863523890048165487361360079806277253681009310823048067965377341022746405329695724466731483136000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-219597548941846980666051954542906669206718647689646900488899143396538146005432628909705299839380305538448414997555740704286106153652181206046960491939511557 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1513026819791418130075531450518738332388101579679700244969268186429181160654434432558155387070685656024431930927944145846381152168437078660774625280000000000) * (73878262685127838382594309107360270136137772445297863523890048165487361360079806277253681009310823048067965377341022746405329695724466731483136000000000000000000000 : Int) = (91694482400300629442776070205399090751053292221603536070730868341011688527360757063313224334187422600646609124885309102918673089015881355351864101017770522930842799 : Int) * 1513026819791418130075531450518738332388101579679700244969268186429181160654434432558155387070685656024431930927944145846381152168437078660774625280000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G032082P02LogY * q11EdgeS003G032082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G032082P02LogY) * q11EdgeS003G032082P02LogP6) / ((1 : Rat) - (q11EdgeS003G032082P02LogY ^ 2))))) + ((q11EdgeS003G032082P02LogK : Rat) * L2.lo)) = N3.frac (91694482400300629442776070205399090751053292221603536070730868341011688527360757063313224334187422600646609124885309102918673089015881355351864101017770522930842799) (73878262685127838382594309107360270136137772445297863523890048165487361360079806277253681009310823048067965377341022746405329695724466731483136000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (4823455892568884555057532473910209825930429305475203625784895894355852502001120390814209529758258730687826233116991283878510595703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (687739463541553695488877932053971969267318899854409202258758266558718709388379287526434266850311661829287241330883702657445978258380490300352102400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (7565134098957090650377657252593691661940507898398501224846340932145905803272172162790776935353428280122159654639720729231905760842185393303873126400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-700066302580964675248147616128640311936125297479314522813547393300296874177327994270291902666129230357632984233058750929266628921864 : Int) * 687739463541553695488877932053971969267318899854409202258758266558718709388379287526434266850311661829287241330883702657445978258380490300352102400000000000 + (2092192675383706787053635020804403268485386520991485663424593494200938483850025784567548938584665300593330556660244867502217729561642622572011 : Int) * 4823455892568884555057532473910209825930429305475203625784895894355852502001120390814209529758258730687826233116991283878510595703125) * (7565134098957090650377657252593691661940507898398501224846340932145905803272172162790776935353428280122159654639720729231905760842185393303873126400000000000 : Int) = (-1097987744709188875091401331165218166063135541576327823941033904298095388970290723901881798629641041615593212351165650249184005381175857240184446322000973543 : Int) * 4823455892568884555057532473910209825930429305475203625784895894355852502001120390814209529758258730687826233116991283878510595703125 * 687739463541553695488877932053971969267318899854409202258758266558718709388379287526434266850311661829287241330883702657445978258380490300352102400000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G032082P02LogY * q11EdgeS003G032082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G032082P02LogY) * q11EdgeS003G032082P02LogP6) / ((1 : Rat) - (q11EdgeS003G032082P02LogY ^ 2))))) = N3.frac (-1097987744709188875091401331165218166063135541576327823941033904298095388970290723901881798629641041615593212351165650249184005381175857240184446322000973543) (7565134098957090650377657252593691661940507898398501224846340932145905803272172162790776935353428280122159654639720729231905760842185393303873126400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (7565134098957090650377657252593691661940507898398501224846340932145905803272172162790776935353428280122159654639720729231905760842185393303873126400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (950970913034 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (7565134098957090650377657252593691661940507898398501224846340932145905803272172162790776935353428280122159654639720729231905760842185393303873126400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1097987744709188875091401331165218166063135541576327823941033904298095388970290723901881798629641041615593212351165650249184005381175857240184446322000973543 : Int) * 950970913034 + (1 : Int) * 7565134098957090650377657252593691661940507898398501224846340932145905803272172162790776935353428280122159654639720729231905760842185393303873126400000000000) * (7565134098957090650377657252593691661940507898398501224846340932145905803272172162790776935353428280122159654639720729231905760842185393303873126400000000000 : Int) = (-1097987744701233706331485101306208266527557048990266110031943602866407676894633869828680677362221226418510360498028747110661759094004559302622436722000973543 : Int) * 7565134098957090650377657252593691661940507898398501224846340932145905803272172162790776935353428280122159654639720729231905760842185393303873126400000000000 * 950970913034 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G032082P02LogY * q11EdgeS003G032082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G032082P02LogY) * q11EdgeS003G032082P02LogP6) / ((1 : Rat) - (q11EdgeS003G032082P02LogY ^ 2))))) + ((q11EdgeS003G032082P02LogUp - q11EdgeS003G032082P02LogDown) / q11EdgeS003G032082P02LogDown)) = N3.frac (-1097987744701233706331485101306208266527557048990266110031943602866407676894633869828680677362221226418510360498028747110661759094004559302622436722000973543) (7565134098957090650377657252593691661940507898398501224846340932145905803272172162790776935353428280122159654639720729231905760842185393303873126400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G032082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (7565134098957090650377657252593691661940507898398501224846340932145905803272172162790776935353428280122159654639720729231905760842185393303873126400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (73878262685127838382594309107360270136137772445297863523890048165487361360079806277253681009310823048067965377341022746405329695724466731483136000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1097987744701233706331485101306208266527557048990266110031943602866407676894633869828680677362221226418510360498028747110661759094004559302622436722000973543 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 7565134098957090650377657252593691661940507898398501224846340932145905803272172162790776935353428280122159654639720729231905760842185393303873126400000000000) * (73878262685127838382594309107360270136137772445297863523890048165487361360079806277253681009310823048067965377341022746405329695724466731483136000000000000000000000 : Int) = (91694482400378766132364985631241271032369615502493729193156973125319110945155893358080193410761882030327402761217895167088722805651973036856514269566412661882090321 : Int) * 7565134098957090650377657252593691661940507898398501224846340932145905803272172162790776935353428280122159654639720729231905760842185393303873126400000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G032082P02LogY * q11EdgeS003G032082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G032082P02LogY) * q11EdgeS003G032082P02LogP6) / ((1 : Rat) - (q11EdgeS003G032082P02LogY ^ 2))))) + ((q11EdgeS003G032082P02LogUp - q11EdgeS003G032082P02LogDown) / q11EdgeS003G032082P02LogDown)) + ((q11EdgeS003G032082P02LogK : Rat) * L2.hi)) = N3.frac (91694482400378766132364985631241271032369615502493729193156973125319110945155893358080193410761882030327402761217895167088722805651973036856514269566412661882090321) (73878262685127838382594309107360270136137772445297863523890048165487361360079806277253681009310823048067965377341022746405329695724466731483136000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (73878262685127838382594309107360270136137772445297863523890048165487361360079806277253681009310823048067965377341022746405329695724466731483136000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1364665950954 : Int) * 73878262685127838382594309107360270136137772445297863523890048165487361360079806277253681009310823048067965377341022746405329695724466731483136000000000000000000000 ≤ (91694482400300629442776070205399090751053292221603536070730868341011688527360757063313224334187422600646609124885309102918673089015881355351864101017770522930842799 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2933670942624676214383009390171442277436386432906042544033158039186665186719605361341966846873564944426830880846526300132994854247226691876021970121700204057985024 rfl
  have hInt115 : (91694482400300629442776070205399090751053292221603536070730868341011688527360757063313224334187422600646609124885309102918673089015881355351864101017770522930842799 : Int) * 1099511627776 < ((1364665950954 : Int)+1) * 73878262685127838382594309107360270136137772445297863523890048165487361360079806277253681009310823048067965377341022746405329695724466731483136000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70944591742503162168211299717188827858701386012391820979856890126300696173360200915911714162437258103641134496494496446272334841477240039607114029878299795942014975 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G032082P02LogY * q11EdgeS003G032082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G032082P02LogY) * q11EdgeS003G032082P02LogP6) / ((1 : Rat) - (q11EdgeS003G032082P02LogY ^ 2))))) + ((q11EdgeS003G032082P02LogK : Rat) * L2.lo))) = N3.frac (1364665950954) 1099511627776 := root129_rdn_cert (1364665950954 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (73878262685127838382594309107360270136137772445297863523890048165487361360079806277253681009310823048067965377341022746405329695724466731483136000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1364665950956 : Int)-1) * 73878262685127838382594309107360270136137772445297863523890048165487361360079806277253681009310823048067965377341022746405329695724466731483136000000000000000000000 < (91694482400378766132364985631241271032369615502493729193156973125319110945155893358080193410761882030327402761217895167088722805651973036856514269566412661882090321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14967607016433269985920557073771382672319728341334700689138513262463160181647319066327763433164761063942743830730057959124376920473619694743163602914236624164356095 rfl
  have hInt119 : (91694482400378766132364985631241271032369615502493729193156973125319110945155893358080193410761882030327402761217895167088722805651973036856514269566412661882090321 : Int) * 1099511627776 ≤ (1364665950956 : Int) * 73878262685127838382594309107360270136137772445297863523890048165487361360079806277253681009310823048067965377341022746405329695724466731483136000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58910655668694568396673752033588887463818044103963162834751534903024201178432487210925917576146061984125221546610964787280952775250847036739972397085763375835643904 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G032082P02LogY * q11EdgeS003G032082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G032082P02LogY) * q11EdgeS003G032082P02LogP6) / ((1 : Rat) - (q11EdgeS003G032082P02LogY ^ 2))))) + ((q11EdgeS003G032082P02LogUp - q11EdgeS003G032082P02LogDown) / q11EdgeS003G032082P02LogDown)) + ((q11EdgeS003G032082P02LogK : Rat) * L2.hi))) = N3.frac (1364665950956) 1099511627776 := root129_rup_cert (1364665950956 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G032082P02LogPositive.lo = N3.frac (682332975477) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G032082P02LogPositive.hi = N3.frac (341166487739) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1364665950954 : Int) * 549755813888 = (682332975477 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G032082P02LogY * q11EdgeS003G032082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G032082P02LogY) * q11EdgeS003G032082P02LogP6) / ((1 : Rat) - (q11EdgeS003G032082P02LogY ^ 2))))) + ((q11EdgeS003G032082P02LogK : Rat) * L2.lo))) = q11EdgeS003G032082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1364665950956 : Int) * 274877906944 = (341166487739 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G032082P02LogY * q11EdgeS003G032082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G032082P02LogY) * q11EdgeS003G032082P02LogP6) / ((1 : Rat) - (q11EdgeS003G032082P02LogY ^ 2))))) + ((q11EdgeS003G032082P02LogUp - q11EdgeS003G032082P02LogDown) / q11EdgeS003G032082P02LogDown)) + ((q11EdgeS003G032082P02LogK : Rat) * L2.hi))) = q11EdgeS003G032082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G032082P02LogValue : QI := ⟨((682332975477 : Rat) / 549755813888), ((341166487739 : Rat) / 274877906944)⟩
theorem q11EdgeS003G032082P02LogValue_exact : logI q11EdgeS003G032082P02LogArgument = q11EdgeS003G032082P02LogValue := by
  refine q11LogI082_exact q11EdgeS003G032082P02LogArgument q11EdgeS003G032082P02LogK q11EdgeS003G032082P02LogPositive q11EdgeS003G032082P02LogValue q11EdgeS003G032082P02LogK_exact q11EdgeS003G032082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082P02LogArgument = N3.frac (5856259218069951495167149265846318036544761) (1692750276922759972597369339463394025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1692750276922759972597369339463394025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1692750276922759972597369339463394024999999 rfl
  have hInt7 : (0 : Int) * 1692750276922759972597369339463394025000000 < (5856259218069951495167149265846318036544761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5856259218069951495167149265846318036544760 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G032082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G032082P02LogPositive.lo = N3.frac (682332975477) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G032082P02LogPositive.hi = N3.frac (341166487739) (274877906944) := rfl
  have hBridge11 : q11EdgeS003G032082P02LogValue.lo = N3.frac (682332975477) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G032082P02LogValue.hi = N3.frac (341166487739) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (682332975477 : Int) * 549755813888 = (682332975477 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G032082P02LogPositive.lo = q11EdgeS003G032082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (341166487739 : Int) * 274877906944 = (341166487739 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS003G032082P02LogPositive.hi = q11EdgeS003G032082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G032082P02AtanMagnitude : Rat := ((2349802498802746576181 : Rat) / 578521766825000000000)
def q11EdgeS003G032082P02AtanReduced : Rat := ((578521766825000000000 : Rat) / 2349802498802746576181)
def q11EdgeS003G032082P02AtanRatio : Rat := ((-35715431502746576181 : Rat) / 9977731762035986304724)
def q11EdgeS003G032082P02AtanDown : Rat := ((-983929343 : Rat) / 274877906944)
def q11EdgeS003G032082P02AtanUp : Rat := ((-3935717371 : Rat) / 1099511627776)
def q11EdgeS003G032082P02AtanIndex : Nat := 1
theorem q11EdgeS003G032082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G032082P02AtanArgument = q11EdgeS003G032082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS003G032082P02AtanArgument = N3.frac (2349802498802746576181) (578521766825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (578521766825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 578521766824999999999 rfl
  have hInt5 : (0 : Int) * 578521766825000000000 ≤ (2349802498802746576181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2349802498802746576181 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G032082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G032082P02AtanMagnitude = N3.frac (2349802498802746576181) (578521766825000000000) := rfl
  have hInt8 : (578521766825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (578521766825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2349802498802746576181 : Int) * 578521766825000000000 = (2349802498802746576181 : Int) * 578521766825000000000 := rfl
  have hBridge11 : q11EdgeS003G032082P02AtanArgument = q11EdgeS003G032082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G032082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS003G032082P02AtanMagnitude = q11EdgeS003G032082P02AtanReduced := by
  have hBridge1 : q11EdgeS003G032082P02AtanMagnitude = N3.frac (2349802498802746576181) (578521766825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (578521766825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 578521766824999999999 rfl
  have hInt5 : (1 : Int) * 578521766825000000000 < (2349802498802746576181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1771280731977746576180 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G032082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (578521766825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2349802498802746576181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2349802498802746576181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 578521766825000000000 * (2349802498802746576181 : Int) = (578521766825000000000 : Int) * 1 * (2349802498802746576181 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G032082P02AtanMagnitude) = N3.frac (578521766825000000000) (2349802498802746576181) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G032082P02AtanReduced = N3.frac (578521766825000000000) (2349802498802746576181) := rfl
  have hInt14 : (2349802498802746576181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2349802498802746576181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (578521766825000000000 : Int) * 2349802498802746576181 = (578521766825000000000 : Int) * 2349802498802746576181 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G032082P02AtanMagnitude) = q11EdgeS003G032082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G032082P02AtanIndex_exact : atIdx q11EdgeS003G032082P02AtanReduced = q11EdgeS003G032082P02AtanIndex := by
  have hBridge1 : q11EdgeS003G032082P02AtanReduced = N3.frac (578521766825000000000) (2349802498802746576181) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2349802498802746576181 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2349802498802746576180 rfl
  have hInt12 : (1 : Int) * 2349802498802746576181 ≤ (578521766825000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2278371635797253423819 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G032082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (2349802498802746576181 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2349802498802746576180 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (578521766825000000000 : Int) * 8 < (3 : Int) * 2349802498802746576181 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2421233361808239728542 rfl
  have hBridge25 : q11EdgeS003G032082P02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G032082P02AtanIndex]
theorem q11EdgeS003G032082P02AtanRatio_exact : (q11EdgeS003G032082P02AtanReduced - (q11EdgeS003G032082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS003G032082P02AtanReduced * ((q11EdgeS003G032082P02AtanIndex : Rat) / 4)) = q11EdgeS003G032082P02AtanRatio := by
  have hBridge1 : q11EdgeS003G032082P02AtanReduced = N3.frac (578521766825000000000) (2349802498802746576181) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G032082P02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G032082P02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G032082P02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G032082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2349802498802746576181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9399209995210986304724 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((578521766825000000000 : Int) * 4 - (1 : Int) * 2349802498802746576181) * (9399209995210986304724 : Int) = (-35715431502746576181 : Int) * 2349802498802746576181 * 4 := rfl
  have hBridge16 : (q11EdgeS003G032082P02AtanReduced - ((q11EdgeS003G032082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-35715431502746576181) (9399209995210986304724) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2349802498802746576181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2349802498802746576181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (578521766825000000000 : Int) * (1 : Int) * (2349802498802746576181 : Int) = (144630441706250000000 : Int) * 2349802498802746576181 * 4 := rfl
  have hBridge22 : (q11EdgeS003G032082P02AtanReduced * ((q11EdgeS003G032082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (144630441706250000000) (2349802498802746576181) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2349802498802746576181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2349802498802746576181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2349802498802746576181 + (144630441706250000000 : Int) * 1) * (2349802498802746576181 : Int) = (2494432940508996576181 : Int) * 1 * 2349802498802746576181 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G032082P02AtanReduced * ((q11EdgeS003G032082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2494432940508996576181) (2349802498802746576181) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9399209995210986304724 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2349802498802746576181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9977731762035986304724 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2494432940508996576181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-35715431502746576181 : Int) * 2349802498802746576181 * (9977731762035986304724 : Int) = (-35715431502746576181 : Int) * 9399209995210986304724 * (2494432940508996576181 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G032082P02AtanReduced - ((q11EdgeS003G032082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G032082P02AtanReduced * ((q11EdgeS003G032082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-35715431502746576181) (9977731762035986304724) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G032082P02AtanRatio = N3.frac (-35715431502746576181) (9977731762035986304724) := rfl
  have hInt35 : (9977731762035986304724 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9977731762035986304724 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-35715431502746576181 : Int) * 9977731762035986304724 = (-35715431502746576181 : Int) * 9977731762035986304724 := rfl
  have hBridge38 : ((q11EdgeS003G032082P02AtanReduced - ((q11EdgeS003G032082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G032082P02AtanReduced * ((q11EdgeS003G032082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G032082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G032082P02AtanDown_exact : rdn q11EdgeS003G032082P02AtanRatio = q11EdgeS003G032082P02AtanDown := by
  have hBridge1 : q11EdgeS003G032082P02AtanRatio = N3.frac (-35715431502746576181) (9977731762035986304724) := rfl
  have hInt2 : 0 < (9977731762035986304724 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-3935717372 : Int) * 9977731762035986304724 ≤ (-35715431502746576181 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 694083597074232861872 rfl
  have hInt4 : (-35715431502746576181 : Int) * 1099511627776 < ((-3935717372 : Int)+1) * 9977731762035986304724 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9283648164961753442851 rfl
  have hBridge5 : (rdn q11EdgeS003G032082P02AtanRatio) = N3.frac (-3935717372) 1099511627776 := root129_rdn_cert (-3935717372 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G032082P02AtanDown = N3.frac (-983929343) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-3935717372 : Int) * 274877906944 = (-983929343 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G032082P02AtanRatio) = q11EdgeS003G032082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G032082P02AtanUp_exact : rup q11EdgeS003G032082P02AtanRatio = q11EdgeS003G032082P02AtanUp := by
  have hBridge1 : q11EdgeS003G032082P02AtanRatio = N3.frac (-35715431502746576181) (9977731762035986304724) := rfl
  have hInt2 : 0 < (9977731762035986304724 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-3935717371 : Int)-1) * 9977731762035986304724 < (-35715431502746576181 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 694083597074232861871 rfl
  have hInt4 : (-35715431502746576181 : Int) * 1099511627776 ≤ (-3935717371 : Int) * 9977731762035986304724 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9283648164961753442852 rfl
  have hBridge5 : (rup q11EdgeS003G032082P02AtanRatio) = N3.frac (-3935717371) 1099511627776 := root129_rup_cert (-3935717371 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G032082P02AtanUp = N3.frac (-3935717371) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-3935717371 : Int) * 1099511627776 = (-3935717371 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G032082P02AtanRatio) = q11EdgeS003G032082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G032082P02AtanH0 : Rat := ((8532960522981011794115531101837152383474142053012217921694947663054408643182808150548954898943190554789236388072946373 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS003G032082P02AtanH1 : Rat := ((37644135444281003882989388358407682883462074595493339870319974398804412340256512120404768903483 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS003G032082P02AtanH2 : Rat := ((298929152822112065605044311801450419377211247498452900046221406848672453 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS003G032082P02AtanH3 : Rat := ((565184453909254587489633505051553687966436837439 : Rat) / (693 * 2 ^ 152))
def q11EdgeS003G032082P02AtanH4 : Rat := ((831127787932489409905655 : Rat) / (99 * 2 ^ 76))
def q11EdgeS003G032082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G032082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G032082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G032082P02AtanP1 : Rat := ((968116952016411649 : Rat) / (1 * 2 ^ 76))
def q11EdgeS003G032082P02AtanP2 : Rat := ((937250432781547095214617038222899201 : Rat) / (1 * 2 ^ 152))
def q11EdgeS003G032082P02AtanP3 : Rat := ((907368032260534080791537677495252545576089157449192449 : Rat) / (1 * 2 ^ 228))
def q11EdgeS003G032082P02AtanP4 : Rat := ((878438373749197329847305765616351247426691803134311566632057329806438401 : Rat) / (1 * 2 ^ 304))
def q11EdgeS003G032082P02AtanP5 : Rat := ((850431080928326353676414923829719576841098537227252779610389668909673331796534256977333249 : Rat) / (1 * 2 ^ 380))
def q11EdgeS003G032082P02AtanP6 : Rat := ((823316745968353616381371096619327465054389197655651130297325299650362181293917200454585857752124842238617601 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS003G032082P02AtanH6_exact : hsum (-q11EdgeS003G032082P02AtanDown ^ 2) 6 0 = q11EdgeS003G032082P02AtanH6 := by
  have hBridge1 : q11EdgeS003G032082P02AtanDown = N3.frac (-983929343) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-983929343 : Int) * (-983929343 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (968116952016411649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G032082P02AtanDown * q11EdgeS003G032082P02AtanDown) = N3.frac (968116952016411649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P02AtanDown ^ 2) = (q11EdgeS003G032082P02AtanDown * q11EdgeS003G032082P02AtanDown) := pow_two q11EdgeS003G032082P02AtanDown
  have hBridge8 : (q11EdgeS003G032082P02AtanDown ^ 2) = N3.frac (968116952016411649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082P02AtanDown ^ 2)) = N3.frac (-968116952016411649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (968116952016411649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G032082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G032082P02AtanH5_exact : hsum (-q11EdgeS003G032082P02AtanDown ^ 2) 5 1 = q11EdgeS003G032082P02AtanH5 := by
  have hBridge1 : q11EdgeS003G032082P02AtanDown = N3.frac (-983929343) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-983929343 : Int) * (-983929343 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (968116952016411649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G032082P02AtanDown * q11EdgeS003G032082P02AtanDown) = N3.frac (968116952016411649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P02AtanDown ^ 2) = (q11EdgeS003G032082P02AtanDown * q11EdgeS003G032082P02AtanDown) := pow_two q11EdgeS003G032082P02AtanDown
  have hBridge8 : (q11EdgeS003G032082P02AtanDown ^ 2) = N3.frac (968116952016411649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082P02AtanDown ^ 2)) = N3.frac (-968116952016411649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (968116952016411649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-968116952016411649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G032082P02AtanDown ^ 2)) * q11EdgeS003G032082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G032082P02AtanDown ^ 2)) * q11EdgeS003G032082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G032082P02AtanDown ^ 2)) * q11EdgeS003G032082P02AtanH6)) = q11EdgeS003G032082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082P02AtanDown ^ 2) 5 0 q11EdgeS003G032082P02AtanH6 q11EdgeS003G032082P02AtanH5 q11EdgeS003G032082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_37f9b202ec49d442 : q11EdgeS003G032082P02AtanH4 = N3.frac (831127787932489409905655) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G032082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P02AtanH4_exact : hsum (-q11EdgeS003G032082P02AtanDown ^ 2) 4 2 = q11EdgeS003G032082P02AtanH4 := by
  have hBridge1 : q11EdgeS003G032082P02AtanDown = N3.frac (-983929343) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-983929343 : Int) * (-983929343 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (968116952016411649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G032082P02AtanDown * q11EdgeS003G032082P02AtanDown) = N3.frac (968116952016411649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P02AtanDown ^ 2) = (q11EdgeS003G032082P02AtanDown * q11EdgeS003G032082P02AtanDown) := pow_two q11EdgeS003G032082P02AtanDown
  have hBridge8 : (q11EdgeS003G032082P02AtanDown ^ 2) = N3.frac (968116952016411649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082P02AtanDown ^ 2)) = N3.frac (-968116952016411649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (968116952016411649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082P02AtanH4 = N3.frac (831127787932489409905655) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_37f9b202ec49d442
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-968116952016411649 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-968116952016411649 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G032082P02AtanDown ^ 2)) * q11EdgeS003G032082P02AtanH5) = N3.frac (-968116952016411649) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-968116952016411649 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (831127787932489409905655 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G032082P02AtanDown ^ 2)) * q11EdgeS003G032082P02AtanH5)) = N3.frac (831127787932489409905655) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (831127787932489409905655 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (831127787932489409905655 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G032082P02AtanDown ^ 2)) * q11EdgeS003G032082P02AtanH5)) = q11EdgeS003G032082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082P02AtanDown ^ 2) 4 1 q11EdgeS003G032082P02AtanH5 q11EdgeS003G032082P02AtanH4 q11EdgeS003G032082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ea68600abf293c4b : q11EdgeS003G032082P02AtanH3 = N3.frac (565184453909254587489633505051553687966436837439) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G032082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P02AtanH3_exact : hsum (-q11EdgeS003G032082P02AtanDown ^ 2) 3 3 = q11EdgeS003G032082P02AtanH3 := by
  have hBridge1 : q11EdgeS003G032082P02AtanDown = N3.frac (-983929343) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-983929343 : Int) * (-983929343 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (968116952016411649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G032082P02AtanDown * q11EdgeS003G032082P02AtanDown) = N3.frac (968116952016411649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P02AtanDown ^ 2) = (q11EdgeS003G032082P02AtanDown * q11EdgeS003G032082P02AtanDown) := pow_two q11EdgeS003G032082P02AtanDown
  have hBridge8 : (q11EdgeS003G032082P02AtanDown ^ 2) = N3.frac (968116952016411649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082P02AtanDown ^ 2)) = N3.frac (-968116952016411649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (968116952016411649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082P02AtanH3 = N3.frac (565184453909254587489633505051553687966436837439) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_ea68600abf293c4b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082P02AtanH4 = N3.frac (831127787932489409905655) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_37f9b202ec49d442
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-968116952016411649 : Int) * (831127787932489409905655 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-804628900789344206819835778055148732975095 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G032082P02AtanDown ^ 2)) * q11EdgeS003G032082P02AtanH4) = N3.frac (-804628900789344206819835778055148732975095) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-804628900789344206819835778055148732975095 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (565184453909254587489633505051553687966436837439 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G032082P02AtanDown ^ 2)) * q11EdgeS003G032082P02AtanH4)) = N3.frac (565184453909254587489633505051553687966436837439) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (565184453909254587489633505051553687966436837439 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (565184453909254587489633505051553687966436837439 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G032082P02AtanDown ^ 2)) * q11EdgeS003G032082P02AtanH4)) = q11EdgeS003G032082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082P02AtanDown ^ 2) 3 2 q11EdgeS003G032082P02AtanH4 q11EdgeS003G032082P02AtanH3 q11EdgeS003G032082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_95b5a79b8f9cd27a : q11EdgeS003G032082P02AtanH2 = N3.frac (298929152822112065605044311801450419377211247498452900046221406848672453) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G032082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P02AtanH2_exact : hsum (-q11EdgeS003G032082P02AtanDown ^ 2) 2 4 = q11EdgeS003G032082P02AtanH2 := by
  have hBridge1 : q11EdgeS003G032082P02AtanDown = N3.frac (-983929343) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-983929343 : Int) * (-983929343 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (968116952016411649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G032082P02AtanDown * q11EdgeS003G032082P02AtanDown) = N3.frac (968116952016411649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P02AtanDown ^ 2) = (q11EdgeS003G032082P02AtanDown * q11EdgeS003G032082P02AtanDown) := pow_two q11EdgeS003G032082P02AtanDown
  have hBridge8 : (q11EdgeS003G032082P02AtanDown ^ 2) = N3.frac (968116952016411649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082P02AtanDown ^ 2)) = N3.frac (-968116952016411649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (968116952016411649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082P02AtanH2 = N3.frac (298929152822112065605044311801450419377211247498452900046221406848672453) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_95b5a79b8f9cd27a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082P02AtanH3 = N3.frac (565184453909254587489633505051553687966436837439) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_ea68600abf293c4b
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-968116952016411649 : Int) * (565184453909254587489633505051553687966436837439 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-547164650845687644710296684649106415481971735393524851084718926911 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G032082P02AtanDown ^ 2)) * q11EdgeS003G032082P02AtanH3) = N3.frac (-547164650845687644710296684649106415481971735393524851084718926911) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-547164650845687644710296684649106415481971735393524851084718926911 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298929152822112065605044311801450419377211247498452900046221406848672453 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G032082P02AtanDown ^ 2)) * q11EdgeS003G032082P02AtanH3)) = N3.frac (298929152822112065605044311801450419377211247498452900046221406848672453) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298929152822112065605044311801450419377211247498452900046221406848672453 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298929152822112065605044311801450419377211247498452900046221406848672453 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G032082P02AtanDown ^ 2)) * q11EdgeS003G032082P02AtanH3)) = q11EdgeS003G032082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082P02AtanDown ^ 2) 2 3 q11EdgeS003G032082P02AtanH3 q11EdgeS003G032082P02AtanH2 q11EdgeS003G032082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_eba43dfbaacc233e : q11EdgeS003G032082P02AtanH1 = N3.frac (37644135444281003882989388358407682883462074595493339870319974398804412340256512120404768903483) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G032082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P02AtanH1_exact : hsum (-q11EdgeS003G032082P02AtanDown ^ 2) 1 5 = q11EdgeS003G032082P02AtanH1 := by
  have hBridge1 : q11EdgeS003G032082P02AtanDown = N3.frac (-983929343) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-983929343 : Int) * (-983929343 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (968116952016411649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G032082P02AtanDown * q11EdgeS003G032082P02AtanDown) = N3.frac (968116952016411649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P02AtanDown ^ 2) = (q11EdgeS003G032082P02AtanDown * q11EdgeS003G032082P02AtanDown) := pow_two q11EdgeS003G032082P02AtanDown
  have hBridge8 : (q11EdgeS003G032082P02AtanDown ^ 2) = N3.frac (968116952016411649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082P02AtanDown ^ 2)) = N3.frac (-968116952016411649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (968116952016411649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082P02AtanH1 = N3.frac (37644135444281003882989388358407682883462074595493339870319974398804412340256512120404768903483) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_eba43dfbaacc233e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082P02AtanH2 = N3.frac (298929152822112065605044311801450419377211247498452900046221406848672453) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_95b5a79b8f9cd27a
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-968116952016411649 : Int) * (298929152822112065605044311801450419377211247498452900046221406848672453 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-289398380298991251487963397625532769061319453162041435901105264554079369950209864414604997 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G032082P02AtanDown ^ 2)) * q11EdgeS003G032082P02AtanH2) = N3.frac (-289398380298991251487963397625532769061319453162041435901105264554079369950209864414604997) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-289398380298991251487963397625532769061319453162041435901105264554079369950209864414604997 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37644135444281003882989388358407682883462074595493339870319974398804412340256512120404768903483 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G032082P02AtanDown ^ 2)) * q11EdgeS003G032082P02AtanH2)) = N3.frac (37644135444281003882989388358407682883462074595493339870319974398804412340256512120404768903483) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37644135444281003882989388358407682883462074595493339870319974398804412340256512120404768903483 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37644135444281003882989388358407682883462074595493339870319974398804412340256512120404768903483 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G032082P02AtanDown ^ 2)) * q11EdgeS003G032082P02AtanH2)) = q11EdgeS003G032082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082P02AtanDown ^ 2) 1 4 q11EdgeS003G032082P02AtanH2 q11EdgeS003G032082P02AtanH1 q11EdgeS003G032082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_26978f2151bae0bc : q11EdgeS003G032082P02AtanH0 = N3.frac (8532960522981011794115531101837152383474142053012217921694947663054408643182808150548954898943190554789236388072946373) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G032082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P02AtanH0_exact : hsum (-q11EdgeS003G032082P02AtanDown ^ 2) 0 6 = q11EdgeS003G032082P02AtanH0 := by
  have hBridge1 : q11EdgeS003G032082P02AtanDown = N3.frac (-983929343) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-983929343 : Int) * (-983929343 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (968116952016411649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G032082P02AtanDown * q11EdgeS003G032082P02AtanDown) = N3.frac (968116952016411649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P02AtanDown ^ 2) = (q11EdgeS003G032082P02AtanDown * q11EdgeS003G032082P02AtanDown) := pow_two q11EdgeS003G032082P02AtanDown
  have hBridge8 : (q11EdgeS003G032082P02AtanDown ^ 2) = N3.frac (968116952016411649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082P02AtanDown ^ 2)) = N3.frac (-968116952016411649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (968116952016411649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082P02AtanH0 = N3.frac (8532960522981011794115531101837152383474142053012217921694947663054408643182808150548954898943190554789236388072946373) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_26978f2151bae0bc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082P02AtanH1 = N3.frac (37644135444281003882989388358407682883462074595493339870319974398804412340256512120404768903483) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_eba43dfbaacc233e
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-968116952016411649 : Int) * (37644135444281003882989388358407682883462074595493339870319974398804412340256512120404768903483 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-36443925667610293648519850198981188438982747955372332604627302555477957056522485447136880323988672948986077873467 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G032082P02AtanDown ^ 2)) * q11EdgeS003G032082P02AtanH1) = N3.frac (-36443925667610293648519850198981188438982747955372332604627302555477957056522485447136880323988672948986077873467) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-36443925667610293648519850198981188438982747955372332604627302555477957056522485447136880323988672948986077873467 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8532960522981011794115531101837152383474142053012217921694947663054408643182808150548954898943190554789236388072946373 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G032082P02AtanDown ^ 2)) * q11EdgeS003G032082P02AtanH1)) = N3.frac (8532960522981011794115531101837152383474142053012217921694947663054408643182808150548954898943190554789236388072946373) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8532960522981011794115531101837152383474142053012217921694947663054408643182808150548954898943190554789236388072946373 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8532960522981011794115531101837152383474142053012217921694947663054408643182808150548954898943190554789236388072946373 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G032082P02AtanDown ^ 2)) * q11EdgeS003G032082P02AtanH1)) = q11EdgeS003G032082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082P02AtanDown ^ 2) 0 5 q11EdgeS003G032082P02AtanH1 q11EdgeS003G032082P02AtanH0 q11EdgeS003G032082P02AtanH1_exact hBridge33
theorem q11EdgeS003G032082P02AtanP0_exact : (q11EdgeS003G032082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G032082P02AtanP0 := by
  have hBridge1 : q11EdgeS003G032082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G032082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6c4ce2cb62f15b12 : q11EdgeS003G032082P02AtanP1 = N3.frac (968116952016411649) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G032082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P02AtanP1_exact : (q11EdgeS003G032082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G032082P02AtanP1 := by
  have hBridge1 : q11EdgeS003G032082P02AtanP1 = N3.frac (968116952016411649) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_6c4ce2cb62f15b12
  have hBridge2 : q11EdgeS003G032082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G032082P02AtanDown = N3.frac (-983929343) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-983929343 : Int) * (-983929343 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (968116952016411649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G032082P02AtanDown * q11EdgeS003G032082P02AtanDown) = N3.frac (968116952016411649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P02AtanDown ^ 2) = (q11EdgeS003G032082P02AtanDown * q11EdgeS003G032082P02AtanDown) := pow_two q11EdgeS003G032082P02AtanDown
  have hBridge10 : (q11EdgeS003G032082P02AtanDown ^ 2) = N3.frac (968116952016411649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (968116952016411649 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (968116952016411649 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082P02AtanP0 * (q11EdgeS003G032082P02AtanDown ^ 2)) = N3.frac (968116952016411649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (968116952016411649 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (968116952016411649 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082P02AtanP0 * (q11EdgeS003G032082P02AtanDown ^ 2)) = q11EdgeS003G032082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P02AtanDown ^ 2) 0 q11EdgeS003G032082P02AtanP0 q11EdgeS003G032082P02AtanP1 q11EdgeS003G032082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_97c59debee8153bf : q11EdgeS003G032082P02AtanP2 = N3.frac (937250432781547095214617038222899201) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G032082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P02AtanP2_exact : (q11EdgeS003G032082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G032082P02AtanP2 := by
  have hBridge1 : q11EdgeS003G032082P02AtanP2 = N3.frac (937250432781547095214617038222899201) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_97c59debee8153bf
  have hBridge2 : q11EdgeS003G032082P02AtanP1 = N3.frac (968116952016411649) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_6c4ce2cb62f15b12
  have hBridge3 : q11EdgeS003G032082P02AtanDown = N3.frac (-983929343) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-983929343 : Int) * (-983929343 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (968116952016411649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G032082P02AtanDown * q11EdgeS003G032082P02AtanDown) = N3.frac (968116952016411649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P02AtanDown ^ 2) = (q11EdgeS003G032082P02AtanDown * q11EdgeS003G032082P02AtanDown) := pow_two q11EdgeS003G032082P02AtanDown
  have hBridge10 : (q11EdgeS003G032082P02AtanDown ^ 2) = N3.frac (968116952016411649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (968116952016411649 : Int) * (968116952016411649 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (937250432781547095214617038222899201 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082P02AtanP1 * (q11EdgeS003G032082P02AtanDown ^ 2)) = N3.frac (937250432781547095214617038222899201) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (937250432781547095214617038222899201 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (937250432781547095214617038222899201 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082P02AtanP1 * (q11EdgeS003G032082P02AtanDown ^ 2)) = q11EdgeS003G032082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P02AtanDown ^ 2) 1 q11EdgeS003G032082P02AtanP1 q11EdgeS003G032082P02AtanP2 q11EdgeS003G032082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4b1e39e0f04dd163 : q11EdgeS003G032082P02AtanP3 = N3.frac (907368032260534080791537677495252545576089157449192449) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G032082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P02AtanP3_exact : (q11EdgeS003G032082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G032082P02AtanP3 := by
  have hBridge1 : q11EdgeS003G032082P02AtanP3 = N3.frac (907368032260534080791537677495252545576089157449192449) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_4b1e39e0f04dd163
  have hBridge2 : q11EdgeS003G032082P02AtanP2 = N3.frac (937250432781547095214617038222899201) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_97c59debee8153bf
  have hBridge3 : q11EdgeS003G032082P02AtanDown = N3.frac (-983929343) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-983929343 : Int) * (-983929343 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (968116952016411649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G032082P02AtanDown * q11EdgeS003G032082P02AtanDown) = N3.frac (968116952016411649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P02AtanDown ^ 2) = (q11EdgeS003G032082P02AtanDown * q11EdgeS003G032082P02AtanDown) := pow_two q11EdgeS003G032082P02AtanDown
  have hBridge10 : (q11EdgeS003G032082P02AtanDown ^ 2) = N3.frac (968116952016411649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (937250432781547095214617038222899201 : Int) * (968116952016411649 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (907368032260534080791537677495252545576089157449192449 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082P02AtanP2 * (q11EdgeS003G032082P02AtanDown ^ 2)) = N3.frac (907368032260534080791537677495252545576089157449192449) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (907368032260534080791537677495252545576089157449192449 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (907368032260534080791537677495252545576089157449192449 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082P02AtanP2 * (q11EdgeS003G032082P02AtanDown ^ 2)) = q11EdgeS003G032082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P02AtanDown ^ 2) 2 q11EdgeS003G032082P02AtanP2 q11EdgeS003G032082P02AtanP3 q11EdgeS003G032082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_616bf6bd224cef5f : q11EdgeS003G032082P02AtanP4 = N3.frac (878438373749197329847305765616351247426691803134311566632057329806438401) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G032082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P02AtanP4_exact : (q11EdgeS003G032082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G032082P02AtanP4 := by
  have hBridge1 : q11EdgeS003G032082P02AtanP4 = N3.frac (878438373749197329847305765616351247426691803134311566632057329806438401) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_616bf6bd224cef5f
  have hBridge2 : q11EdgeS003G032082P02AtanP3 = N3.frac (907368032260534080791537677495252545576089157449192449) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_4b1e39e0f04dd163
  have hBridge3 : q11EdgeS003G032082P02AtanDown = N3.frac (-983929343) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-983929343 : Int) * (-983929343 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (968116952016411649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G032082P02AtanDown * q11EdgeS003G032082P02AtanDown) = N3.frac (968116952016411649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P02AtanDown ^ 2) = (q11EdgeS003G032082P02AtanDown * q11EdgeS003G032082P02AtanDown) := pow_two q11EdgeS003G032082P02AtanDown
  have hBridge10 : (q11EdgeS003G032082P02AtanDown ^ 2) = N3.frac (968116952016411649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (907368032260534080791537677495252545576089157449192449 : Int) * (968116952016411649 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (878438373749197329847305765616351247426691803134311566632057329806438401 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082P02AtanP3 * (q11EdgeS003G032082P02AtanDown ^ 2)) = N3.frac (878438373749197329847305765616351247426691803134311566632057329806438401) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (878438373749197329847305765616351247426691803134311566632057329806438401 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (878438373749197329847305765616351247426691803134311566632057329806438401 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082P02AtanP3 * (q11EdgeS003G032082P02AtanDown ^ 2)) = q11EdgeS003G032082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P02AtanDown ^ 2) 3 q11EdgeS003G032082P02AtanP3 q11EdgeS003G032082P02AtanP4 q11EdgeS003G032082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a284636d6f66a223 : q11EdgeS003G032082P02AtanP5 = N3.frac (850431080928326353676414923829719576841098537227252779610389668909673331796534256977333249) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G032082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P02AtanP5_exact : (q11EdgeS003G032082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G032082P02AtanP5 := by
  have hBridge1 : q11EdgeS003G032082P02AtanP5 = N3.frac (850431080928326353676414923829719576841098537227252779610389668909673331796534256977333249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_a284636d6f66a223
  have hBridge2 : q11EdgeS003G032082P02AtanP4 = N3.frac (878438373749197329847305765616351247426691803134311566632057329806438401) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_616bf6bd224cef5f
  have hBridge3 : q11EdgeS003G032082P02AtanDown = N3.frac (-983929343) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-983929343 : Int) * (-983929343 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (968116952016411649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G032082P02AtanDown * q11EdgeS003G032082P02AtanDown) = N3.frac (968116952016411649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P02AtanDown ^ 2) = (q11EdgeS003G032082P02AtanDown * q11EdgeS003G032082P02AtanDown) := pow_two q11EdgeS003G032082P02AtanDown
  have hBridge10 : (q11EdgeS003G032082P02AtanDown ^ 2) = N3.frac (968116952016411649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (878438373749197329847305765616351247426691803134311566632057329806438401 : Int) * (968116952016411649 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (850431080928326353676414923829719576841098537227252779610389668909673331796534256977333249 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082P02AtanP4 * (q11EdgeS003G032082P02AtanDown ^ 2)) = N3.frac (850431080928326353676414923829719576841098537227252779610389668909673331796534256977333249) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (850431080928326353676414923829719576841098537227252779610389668909673331796534256977333249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (850431080928326353676414923829719576841098537227252779610389668909673331796534256977333249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082P02AtanP4 * (q11EdgeS003G032082P02AtanDown ^ 2)) = q11EdgeS003G032082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P02AtanDown ^ 2) 4 q11EdgeS003G032082P02AtanP4 q11EdgeS003G032082P02AtanP5 q11EdgeS003G032082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_07f549f9079540c0 : q11EdgeS003G032082P02AtanP6 = N3.frac (823316745968353616381371096619327465054389197655651130297325299650362181293917200454585857752124842238617601) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS003G032082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P02AtanP6_exact : (q11EdgeS003G032082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G032082P02AtanP6 := by
  have hBridge1 : q11EdgeS003G032082P02AtanP6 = N3.frac (823316745968353616381371096619327465054389197655651130297325299650362181293917200454585857752124842238617601) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_07f549f9079540c0
  have hBridge2 : q11EdgeS003G032082P02AtanP5 = N3.frac (850431080928326353676414923829719576841098537227252779610389668909673331796534256977333249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_a284636d6f66a223
  have hBridge3 : q11EdgeS003G032082P02AtanDown = N3.frac (-983929343) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-983929343 : Int) * (-983929343 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (968116952016411649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G032082P02AtanDown * q11EdgeS003G032082P02AtanDown) = N3.frac (968116952016411649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P02AtanDown ^ 2) = (q11EdgeS003G032082P02AtanDown * q11EdgeS003G032082P02AtanDown) := pow_two q11EdgeS003G032082P02AtanDown
  have hBridge10 : (q11EdgeS003G032082P02AtanDown ^ 2) = N3.frac (968116952016411649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (850431080928326353676414923829719576841098537227252779610389668909673331796534256977333249 : Int) * (968116952016411649 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (823316745968353616381371096619327465054389197655651130297325299650362181293917200454585857752124842238617601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082P02AtanP5 * (q11EdgeS003G032082P02AtanDown ^ 2)) = N3.frac (823316745968353616381371096619327465054389197655651130297325299650362181293917200454585857752124842238617601) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (823316745968353616381371096619327465054389197655651130297325299650362181293917200454585857752124842238617601 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (823316745968353616381371096619327465054389197655651130297325299650362181293917200454585857752124842238617601 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082P02AtanP5 * (q11EdgeS003G032082P02AtanDown ^ 2)) = q11EdgeS003G032082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P02AtanDown ^ 2) 5 q11EdgeS003G032082P02AtanP5 q11EdgeS003G032082P02AtanP6 q11EdgeS003G032082P02AtanP5_exact hBridge19
def q11EdgeS003G032082P02AtanSeries : QI := ⟨((-8246822964017759015949153161126826680746452815055623507699407526957141417731840430485124432901805833944353307897337425329493754273859257828451482774647 : Rat) / (45045 * 2 ^ 494)), ((-8246822961922370194451833968494378168913037430355372372052438635683854705403925779407658190793372322856743284085814384888239997438387721344266311914377 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS003G032082P02AtanShifted : QI := ⟨((53039607099336181841427844305045312877678467816334523468711229369960510965768915583281446273658190313843121514396225213802035054780674432566031565567322814002681840441 : Rat) / (4295825958251953125 * 2 ^ 494)), ((53039607099536013692061954559383458321217531216972648531153954210258075914079672649621801153176098522450319580126526027873278492622986984797892074452223763987730562247 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS003G032082P02AtanPositive : QI := ⟨((292091745123331250608120039697968274781125444130247154770654020466121741127447086805114401022737464125349482633748724407154636977079079427876054723076861874289277371193 : Rat) / (4295825958251953125 * 2 ^ 494)), ((292091745123531082459852737166751606709528445399760539022490851582484490649901990162441668948936125008631049358951642376232867947049233865485457841840462361865121725639 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS003G032082P02AtanValue : QI := ⟨((1461687638075 : Rat) / 1099511627776), ((1461687638077 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f5b64c56fc244588 : q11EdgeS003G032082P02AtanSeries.lo = N3.frac (-8246822964017759015949153161126826680746452815055623507699407526957141417731840430485124432901805833944353307897337425329493754273859257828451482774647) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G032082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4954af1e3ba4f1c8 : q11EdgeS003G032082P02AtanSeries.hi = N3.frac (-8246822961922370194451833968494378168913037430355372372052438635683854705403925779407658190793372322856743284085814384888239997438387721344266311914377) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G032082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P02AtanSeries_exact : atser q11EdgeS003G032082P02AtanRatio = q11EdgeS003G032082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G032082P02AtanRatio q11EdgeS003G032082P02AtanDown q11EdgeS003G032082P02AtanUp q11EdgeS003G032082P02AtanH0 q11EdgeS003G032082P02AtanP6 q11EdgeS003G032082P02AtanSeries
    q11EdgeS003G032082P02AtanDown_exact q11EdgeS003G032082P02AtanUp_exact q11EdgeS003G032082P02AtanH0_exact q11EdgeS003G032082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082P02AtanDown = N3.frac (-983929343) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G032082P02AtanUp = N3.frac (-3935717371) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G032082P02AtanH0 = N3.frac (8532960522981011794115531101837152383474142053012217921694947663054408643182808150548954898943190554789236388072946373) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_26978f2151bae0bc
  have hBridge7 : q11EdgeS003G032082P02AtanP6 = N3.frac (823316745968353616381371096619327465054389197655651130297325299650362181293917200454585857752124842238617601) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_07f549f9079540c0
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-983929343 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 983929342 rfl
  have hBridge11 : q11EdgeS003G032082P02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-983929343 : Int) * (8532960522981011794115531101837152383474142053012217921694947663054408643182808150548954898943190554789236388072946373 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (-8395830241221643336059345783126695437662596647708982750666135300528509669540381852464678283053804876897578862788307160860122939 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G032082P02AtanDown * q11EdgeS003G032082P02AtanH0) = N3.frac (-8395830241221643336059345783126695437662596647708982750666135300528509669540381852464678283053804876897578862788307160860122939) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G032082P02AtanDown) = N3.frac (983929343) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-983929343) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (983929343 : Int) * (823316745968353616381371096619327465054389197655651130297325299650362181293917200454585857752124842238617601 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (810085504941540072557796500535844393792820622515621956870654676742258990752570840939679964355139652877821665380166143 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G032082P02AtanDown) * q11EdgeS003G032082P02AtanP6) = N3.frac (810085504941540072557796500535844393792820622515621956870654676742258990752570840939679964355139652877821665380166143) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (810085504941540072557796500535844393792820622515621956870654676742258990752570840939679964355139652877821665380166143 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (810085504941540072557796500535844393792820622515621956870654676742258990752570840939679964355139652877821665380166143 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G032082P02AtanDown) * q11EdgeS003G032082P02AtanP6) / (13 : Rat)) = N3.frac (810085504941540072557796500535844393792820622515621956870654676742258990752570840939679964355139652877821665380166143) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-8395830241221643336059345783126695437662596647708982750666135300528509669540381852464678283053804876897578862788307160860122939 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (810085504941540072557796500535844393792820622515621956870654676742258990752570840939679964355139652877821665380166143 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-8246822964017759015949153161126826680746452815055623507699407526957141417731840430485124432901805833944353307897337425329493754273859257828451482774647 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G032082P02AtanDown * q11EdgeS003G032082P02AtanH0) - (((-q11EdgeS003G032082P02AtanDown) * q11EdgeS003G032082P02AtanP6) / (13 : Rat))) = N3.frac (-8246822964017759015949153161126826680746452815055623507699407526957141417731840430485124432901805833944353307897337425329493754273859257828451482774647) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-8395830241221643336059345783126695437662596647708982750666135300528509669540381852464678283053804876897578862788307160860122939 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (810085504941540072557796500535844393792820622515621956870654676742258990752570840939679964355139652877821665380166143 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-8246822964017759015949153161121212788197207942352797977950694125308157170817807170324010795991981979138437991969625443176512636479415953687366931403657 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G032082P02AtanDown * q11EdgeS003G032082P02AtanH0) + (((-q11EdgeS003G032082P02AtanDown) * q11EdgeS003G032082P02AtanP6) / (13 : Rat))) = N3.frac (-8246822964017759015949153161121212788197207942352797977950694125308157170817807170324010795991981979138437991969625443176512636479415953687366931403657) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-3935717371 : Int) * 274877906944 - (-983929343 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS003G032082P02AtanUp - q11EdgeS003G032082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-8246822964017759015949153161121212788197207942352797977950694125308157170817807170324010795991981979138437991969625443176512636479415953687366931403657 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-8246822961922370194451833968494378168913037430355372372052438635683854705403925779407658190793372322856743284085814384888239997438387721344266311914377 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G032082P02AtanDown * q11EdgeS003G032082P02AtanH0) + (((-q11EdgeS003G032082P02AtanDown) * q11EdgeS003G032082P02AtanP6) / (13 : Rat))) + (q11EdgeS003G032082P02AtanUp - q11EdgeS003G032082P02AtanDown)) = N3.frac (-8246822961922370194451833968494378168913037430355372372052438635683854705403925779407658190793372322856743284085814384888239997438387721344266311914377) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G032082P02AtanSeries.lo = N3.frac (-8246822964017759015949153161126826680746452815055623507699407526957141417731840430485124432901805833944353307897337425329493754273859257828451482774647) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f5b64c56fc244588
  have hBridge53 : q11EdgeS003G032082P02AtanSeries.hi = N3.frac (-8246822961922370194451833968494378168913037430355372372052438635683854705403925779407658190793372322856743284085814384888239997438387721344266311914377) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4954af1e3ba4f1c8
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-8246822964017759015949153161126826680746452815055623507699407526957141417731840430485124432901805833944353307897337425329493754273859257828451482774647 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-8246822964017759015949153161126826680746452815055623507699407526957141417731840430485124432901805833944353307897337425329493754273859257828451482774647 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G032082P02AtanDown * q11EdgeS003G032082P02AtanH0) - (((-q11EdgeS003G032082P02AtanDown) * q11EdgeS003G032082P02AtanP6) / (13 : Rat))) = q11EdgeS003G032082P02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-8246822961922370194451833968494378168913037430355372372052438635683854705403925779407658190793372322856743284085814384888239997438387721344266311914377 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-8246822961922370194451833968494378168913037430355372372052438635683854705403925779407658190793372322856743284085814384888239997438387721344266311914377 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G032082P02AtanDown * q11EdgeS003G032082P02AtanH0) + (((-q11EdgeS003G032082P02AtanDown) * q11EdgeS003G032082P02AtanP6) / (13 : Rat))) + (q11EdgeS003G032082P02AtanUp - q11EdgeS003G032082P02AtanDown)) = q11EdgeS003G032082P02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_4200f1e0604b7353 : q11EdgeS003G032082P02AtanShifted.lo = N3.frac (53039607099336181841427844305045312877678467816334523468711229369960510965768915583281446273658190313843121514396225213802035054780674432566031565567322814002681840441) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G032082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6e3c0c7d515d810b : q11EdgeS003G032082P02AtanShifted.hi = N3.frac (53039607099536013692061954559383458321217531216972648531153954210258075914079672649621801153176098522450319580126526027873278492622986984797892074452223763987730562247) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G032082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P02AtanShifted_exact : atanS q11EdgeS003G032082P02AtanReduced = q11EdgeS003G032082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G032082P02AtanReduced q11EdgeS003G032082P02AtanRatio q11EdgeS003G032082P02AtanIndex q11EdgeS003G032082P02AtanSeries q11EdgeS003G032082P02AtanShifted
    q11EdgeS003G032082P02AtanIndex_exact q11EdgeS003G032082P02AtanRatio_exact q11EdgeS003G032082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G032082P02AtanSeries.lo = N3.frac (-8246822964017759015949153161126826680746452815055623507699407526957141417731840430485124432901805833944353307897337425329493754273859257828451482774647) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f5b64c56fc244588
  have hBridge9 : q11EdgeS003G032082P02AtanSeries.hi = N3.frac (-8246822961922370194451833968494378168913037430355372372052438635683854705403925779407658190793372322856743284085814384888239997438387721344266311914377) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4954af1e3ba4f1c8
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-8246822964017759015949153161126826680746452815055623507699407526957141417731840430485124432901805833944353307897337425329493754273859257828451482774647 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (53039607099336181841427844305045312877678467816334523468711229369960510965768915583281446273658190313843121514396225213802035054780674432566031565567322814002681840441 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G032082P02AtanSeries.lo) = N3.frac (53039607099336181841427844305045312877678467816334523468711229369960510965768915583281446273658190313843121514396225213802035054780674432566031565567322814002681840441) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-8246822961922370194451833968494378168913037430355372372052438635683854705403925779407658190793372322856743284085814384888239997438387721344266311914377 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (53039607099536013692061954559383458321217531216972648531153954210258075914079672649621801153176098522450319580126526027873278492622986984797892074452223763987730562247 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G032082P02AtanSeries.hi) = N3.frac (53039607099536013692061954559383458321217531216972648531153954210258075914079672649621801153176098522450319580126526027873278492622986984797892074452223763987730562247) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G032082P02AtanShifted.lo = N3.frac (53039607099336181841427844305045312877678467816334523468711229369960510965768915583281446273658190313843121514396225213802035054780674432566031565567322814002681840441) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4200f1e0604b7353
  have hBridge21 : q11EdgeS003G032082P02AtanShifted.hi = N3.frac (53039607099536013692061954559383458321217531216972648531153954210258075914079672649621801153176098522450319580126526027873278492622986984797892074452223763987730562247) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6e3c0c7d515d810b
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (53039607099336181841427844305045312877678467816334523468711229369960510965768915583281446273658190313843121514396225213802035054780674432566031565567322814002681840441 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (53039607099336181841427844305045312877678467816334523468711229369960510965768915583281446273658190313843121514396225213802035054780674432566031565567322814002681840441 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G032082P02AtanSeries.lo) = q11EdgeS003G032082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (53039607099536013692061954559383458321217531216972648531153954210258075914079672649621801153176098522450319580126526027873278492622986984797892074452223763987730562247 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (53039607099536013692061954559383458321217531216972648531153954210258075914079672649621801153176098522450319580126526027873278492622986984797892074452223763987730562247 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G032082P02AtanSeries.hi) = q11EdgeS003G032082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G032082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_8b27501b0260ecc8 : q11EdgeS003G032082P02AtanPositive.lo = N3.frac (292091745123331250608120039697968274781125444130247154770654020466121741127447086805114401022737464125349482633748724407154636977079079427876054723076861874289277371193) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G032082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fb7ae4a5c5adc963 : q11EdgeS003G032082P02AtanPositive.hi = N3.frac (292091745123531082459852737166751606709528445399760539022490851582484490649901990162441668948936125008631049358951642376232867947049233865485457841840462361865121725639) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G032082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P02AtanPositive_exact : atanP q11EdgeS003G032082P02AtanMagnitude = q11EdgeS003G032082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G032082P02AtanMagnitude q11EdgeS003G032082P02AtanReduced q11EdgeS003G032082P02AtanShifted q11EdgeS003G032082P02AtanPositive
    q11EdgeS003G032082P02AtanReduced_exact q11EdgeS003G032082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082P02AtanMagnitude = N3.frac (2349802498802746576181) (578521766825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (578521766825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 578521766824999999999 rfl
  have hInt7 : (1 : Int) * 578521766825000000000 < (2349802498802746576181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1771280731977746576180 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G032082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G032082P02AtanShifted.lo = N3.frac (53039607099336181841427844305045312877678467816334523468711229369960510965768915583281446273658190313843121514396225213802035054780674432566031565567322814002681840441) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4200f1e0604b7353
  have hBridge24 : q11EdgeS003G032082P02AtanShifted.hi = N3.frac (53039607099536013692061954559383458321217531216972648531153954210258075914079672649621801153176098522450319580126526027873278492622986984797892074452223763987730562247) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6e3c0c7d515d810b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (53039607099536013692061954559383458321217531216972648531153954210258075914079672649621801153176098522450319580126526027873278492622986984797892074452223763987730562247 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (292091745123331250608120039697968274781125444130247154770654020466121741127447086805114401022737464125349482633748724407154636977079079427876054723076861874289277371193 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G032082P02AtanShifted.hi) = N3.frac (292091745123331250608120039697968274781125444130247154770654020466121741127447086805114401022737464125349482633748724407154636977079079427876054723076861874289277371193) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (53039607099336181841427844305045312877678467816334523468711229369960510965768915583281446273658190313843121514396225213802035054780674432566031565567322814002681840441 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (292091745123531082459852737166751606709528445399760539022490851582484490649901990162441668948936125008631049358951642376232867947049233865485457841840462361865121725639 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G032082P02AtanShifted.lo) = N3.frac (292091745123531082459852737166751606709528445399760539022490851582484490649901990162441668948936125008631049358951642376232867947049233865485457841840462361865121725639) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G032082P02AtanPositive.lo = N3.frac (292091745123331250608120039697968274781125444130247154770654020466121741127447086805114401022737464125349482633748724407154636977079079427876054723076861874289277371193) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8b27501b0260ecc8
  have hBridge46 : q11EdgeS003G032082P02AtanPositive.hi = N3.frac (292091745123531082459852737166751606709528445399760539022490851582484490649901990162441668948936125008631049358951642376232867947049233865485457841840462361865121725639) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fb7ae4a5c5adc963
  have hInt47 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (292091745123331250608120039697968274781125444130247154770654020466121741127447086805114401022737464125349482633748724407154636977079079427876054723076861874289277371193 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (292091745123331250608120039697968274781125444130247154770654020466121741127447086805114401022737464125349482633748724407154636977079079427876054723076861874289277371193 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G032082P02AtanShifted.hi) = q11EdgeS003G032082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (292091745123531082459852737166751606709528445399760539022490851582484490649901990162441668948936125008631049358951642376232867947049233865485457841840462361865121725639 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (292091745123531082459852737166751606709528445399760539022490851582484490649901990162441668948936125008631049358951642376232867947049233865485457841840462361865121725639 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G032082P02AtanShifted.lo) = q11EdgeS003G032082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G032082P02AtanValue_exact : atanI q11EdgeS003G032082P02AtanArgument = q11EdgeS003G032082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G032082P02AtanArgument q11EdgeS003G032082P02AtanMagnitude q11EdgeS003G032082P02AtanPositive q11EdgeS003G032082P02AtanValue
    q11EdgeS003G032082P02AtanMagnitude_exact q11EdgeS003G032082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082P02AtanArgument = N3.frac (2349802498802746576181) (578521766825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (578521766825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 578521766824999999999 rfl
  have hInt7 : (0 : Int) * 578521766825000000000 ≤ (2349802498802746576181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2349802498802746576181 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G032082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G032082P02AtanPositive.lo = N3.frac (292091745123331250608120039697968274781125444130247154770654020466121741127447086805114401022737464125349482633748724407154636977079079427876054723076861874289277371193) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8b27501b0260ecc8
  have hBridge10 : q11EdgeS003G032082P02AtanPositive.hi = N3.frac (292091745123531082459852737166751606709528445399760539022490851582484490649901990162441668948936125008631049358951642376232867947049233865485457841840462361865121725639) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fb7ae4a5c5adc963
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1461687638075 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (292091745123331250608120039697968274781125444130247154770654020466121741127447086805114401022737464125349482633748724407154636977079079427876054723076861874289277371193 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 130822309047638471553504934819628599448284715138024666837815461184312762797147229142559479783460564128826728963188066961080752882646892225697956961717645503177601056768 rfl
  have hInt13 : (292091745123331250608120039697968274781125444130247154770654020466121741127447086805114401022737464125349482633748724407154636977079079427876054723076861874289277371193 : Int) * 1099511627776 < ((1461687638075 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 88895133841398825419282638955423238430536540075012247991013797013069846539003305792314252111062866872570777462380310114427769093093015292461169566282354496822398943231 rfl
  have hBridge14 : (rdn q11EdgeS003G032082P02AtanPositive.lo) = N3.frac (1461687638075) 1099511627776 := root129_rdn_cert (1461687638075 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1461687638077 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (292091745123531082459852737166751606709528445399760539022490851582484490649901990162441668948936125008631049358951642376232867947049233865485457841840462361865121725639 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 130822310738711654526033595899873775535919062080665850710600198912287607428668428493251211617270507690847242623825457963952110740931641903076251066781535917718963748863 rfl
  have hInt17 : (292091745123531082459852737166751606709528445399760539022490851582484490649901990162441668948936125008631049358951642376232867947049233865485457841840462361865121725639 : Int) * 1099511627776 ≤ (1461687638077 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 88895132150325642446753977875178062342902193132371064118229059285095001907482106441622520277252923310550263801742919111556411234808265615082875461218464082281036251136 rfl
  have hBridge18 : (rup q11EdgeS003G032082P02AtanPositive.hi) = N3.frac (1461687638077) 1099511627776 := root129_rup_cert (1461687638077 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G032082P02AtanValue.lo = N3.frac (1461687638075) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G032082P02AtanValue.hi = N3.frac (1461687638077) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1461687638075 : Int) * 1099511627776 = (1461687638075 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G032082P02AtanPositive.lo) = q11EdgeS003G032082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1461687638077 : Int) * 1099511627776 = (1461687638077 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G032082P02AtanPositive.hi) = q11EdgeS003G032082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G032082P02 : EV := ⟨⟨((-51753799611 : Rat) / 549755813888), ((-51753799609 : Rat) / 549755813888)⟩, ⟨((682332975477 : Rat) / 1099511627776), ((341166487739 : Rat) / 549755813888)⟩, ⟨((1461687638075 : Rat) / 1099511627776), ((1461687638077 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G032082P02AtU_exact : edge q11EdgeS003G032082P02U q11EdgeS003G032082Y = q11EdgeS003G032082P02 := by
  refine q11Edge082_exact q11EdgeS003G032082P02U q11EdgeS003G032082Y q11EdgeS003G032082P02LogArgument q11EdgeS003G032082P02AtanArgument q11EdgeS003G032082P02LogValue q11EdgeS003G032082P02AtanValue q11EdgeS003G032082P02
    q11EdgeS003G032082P02LogArgument_exact q11EdgeS003G032082P02AtanArgument_exact q11EdgeS003G032082P02LogValue_exact q11EdgeS003G032082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082P02U = N3.frac (2349802498802746576181) (1301057368805372845000) := rfl
  have hBridge5 : q11EdgeS003G032082Y = N3.frac (115704353365000000) (260211473761074569) := rfl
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
  have hInt17 : 0 < (1301057368805372845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1301057368805372844999 rfl
  have hInt18 : (0 : Int) * 1301057368805372845000 ≤ (2349802498802746576181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2349802498802746576181 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G032082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (260211473761074569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260211473761074568 rfl
  have hInt22 : (0 : Int) * 260211473761074569 ≤ (115704353365000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 115704353365000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G032082P02LogValue.lo = N3.frac (682332975477) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G032082P02LogValue.hi = N3.frac (341166487739) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (682332975477 : Int) * (1099511627776 : Int) = (682332975477 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P02LogValue.lo) = N3.frac (682332975477) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (341166487739 : Int) * (549755813888 : Int) = (341166487739 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P02LogValue.hi) = N3.frac (341166487739) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G032082P02AtanValue.lo = N3.frac (1461687638075) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G032082P02AtanValue.hi = N3.frac (1461687638077) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((682332975477 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-417178652299 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P02LogValue.lo) - (1 : Rat)) = N3.frac (-417178652299) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1430527705405155061340538142720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2349802498802746576181 : Int) * (-417178652299 : Int) * (1430527705405155061340538142720000 : Int) = (-980287439619352377690826114290119 : Int) * 1301057368805372845000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G032082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P02LogValue.lo) - (1 : Rat))) = N3.frac (-980287439619352377690826114290119) (1430527705405155061340538142720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (260211473761074569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4470399079391109566689181696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (115704353365000000 : Int) * (1461687638075 : Int) * (4470399079391109566689181696 : Int) = (2642556609141906693318359375 : Int) * 260211473761074569 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G032082Y * q11EdgeS003G032082P02AtanValue.lo) = N3.frac (2642556609141906693318359375) (4470399079391109566689181696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1430527705405155061340538142720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4470399079391109566689181696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1430527705405155061340538142720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-980287439619352377690826114290119 : Int) * 4470399079391109566689181696 + (2642556609141906693318359375 : Int) * 1430527705405155061340538142720000) * (1430527705405155061340538142720000 : Int) = (-134669324693942235828951114290119 : Int) * 1430527705405155061340538142720000 * 4470399079391109566689181696 := rfl
  have hBridge57 : ((q11EdgeS003G032082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082P02AtanValue.lo)) = N3.frac (-134669324693942235828951114290119) (1430527705405155061340538142720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((341166487739 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-208589326149 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P02LogValue.hi) - (1 : Rat)) = N3.frac (-208589326149) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (715263852702577530670269071360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2349802498802746576181 : Int) * (-208589326149 : Int) * (715263852702577530670269071360000 : Int) = (-490143719808501287596011683856969 : Int) * 1301057368805372845000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS003G032082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P02LogValue.hi) - (1 : Rat))) = N3.frac (-490143719808501287596011683856969) (715263852702577530670269071360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (260211473761074569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4470399079391109566689181696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (115704353365000000 : Int) * (1461687638077 : Int) * (4470399079391109566689181696 : Int) = (2642556609145522454361015625 : Int) * 260211473761074569 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G032082Y * q11EdgeS003G032082P02AtanValue.hi) = N3.frac (2642556609145522454361015625) (4470399079391109566689181696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (715263852702577530670269071360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4470399079391109566689181696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (715263852702577530670269071360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-490143719808501287596011683856969 : Int) * 4470399079391109566689181696 + (2642556609145522454361015625 : Int) * 715263852702577530670269071360000) * (715263852702577530670269071360000 : Int) = (-67334662345217694898249183856969 : Int) * 715263852702577530670269071360000 * 4470399079391109566689181696 := rfl
  have hBridge77 : ((q11EdgeS003G032082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082P02AtanValue.hi)) = N3.frac (-67334662345217694898249183856969) (715263852702577530670269071360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1430527705405155061340538142720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-103507599222 : Int) * 1430527705405155061340538142720000 ≤ (-134669324693942235828951114290119 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1312972499194339758608240561094656 rfl
  have hInt80 : (-134669324693942235828951114290119 : Int) * 1099511627776 < ((-103507599222 : Int)+1) * 1430527705405155061340538142720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117555206210815302732297581625343 rfl
  have hBridge81 : (rdn ((q11EdgeS003G032082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082P02AtanValue.lo))) = N3.frac (-103507599222) 1099511627776 := root129_rdn_cert (-103507599222 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (715263852702577530670269071360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-103507599218 : Int)-1) * 715263852702577530670269071360000 < (-67334662345217694898249183856969 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 438603686240400642182704116269055 rfl
  have hInt84 : (-67334662345217694898249183856969 : Int) * 1099511627776 ≤ (-103507599218 : Int) * 715263852702577530670269071360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 276660166462176888487564955090944 rfl
  have hBridge85 : (rup ((q11EdgeS003G032082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082P02AtanValue.hi))) = N3.frac (-103507599218) 1099511627776 := root129_rup_cert (-103507599218 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G032082P02.g.lo = N3.frac (-51753799611) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-103507599222 : Int) * 549755813888 = (-51753799611 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G032082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082P02AtanValue.lo))) = q11EdgeS003G032082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G032082P02.g.hi = N3.frac (-51753799609) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-103507599218 : Int) * 549755813888 = (-51753799609 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G032082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082P02AtanValue.hi))) = q11EdgeS003G032082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G032082P02.l.lo = N3.frac (682332975477) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (682332975477 : Int) * 1099511627776 = (682332975477 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P02LogValue.lo) = q11EdgeS003G032082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G032082P02.l.hi = N3.frac (341166487739) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (341166487739 : Int) * 549755813888 = (341166487739 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P02LogValue.hi) = q11EdgeS003G032082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G032082P02.a.lo = N3.frac (1461687638075) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1461687638075 : Int) * 1099511627776 = (1461687638075 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G032082P02AtanValue.lo = q11EdgeS003G032082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G032082P02.a.hi = N3.frac (1461687638077) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1461687638077 : Int) * 1099511627776 = (1461687638077 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G032082P02AtanValue.hi = q11EdgeS003G032082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G032082P02_exact : edge (q11EdgeS003G032082X - pinnedEdge 2) q11EdgeS003G032082Y = q11EdgeS003G032082P02 := by
  rw [q11EdgeS003G032082P02U_exact]
  exact q11EdgeS003G032082P02AtU_exact

end Li2Lean.P0.Q11Data
end
