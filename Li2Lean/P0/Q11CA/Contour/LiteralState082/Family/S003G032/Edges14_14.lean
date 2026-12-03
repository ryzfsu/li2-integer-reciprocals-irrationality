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
def q11EdgeS003G032082E0U : Rat := ((3000331183205432998681 : Rat) / 1301057368805372845000)
def q11EdgeS003G032082E0LogArgument : Rat := ((9336674643605233223542432056193067747739761 : Rat) / 1692750276922759972597369339463394025000000)
def q11EdgeS003G032082E0AtanArgument : Rat := ((3000331183205432998681 : Rat) / 578521766825000000000)
theorem q11EdgeS003G032082E0U_exact : q11EdgeS003G032082X = q11EdgeS003G032082E0U := by
  have hBridge1 : q11EdgeS003G032082X = N3.frac (3000331183205432998681) (1301057368805372845000) := rfl
  have hBridge2 : q11EdgeS003G032082E0U = N3.frac (3000331183205432998681) (1301057368805372845000) := rfl
  have hInt3 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3000331183205432998681 : Int) * 1301057368805372845000 = (3000331183205432998681 : Int) * 1301057368805372845000 := rfl
  have hBridge6 : q11EdgeS003G032082X = q11EdgeS003G032082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS003G032082E0LogArgument_exact : q11EdgeS003G032082E0U ^ 2 + q11EdgeS003G032082Y ^ 2 = q11EdgeS003G032082E0LogArgument := by
  have hBridge1 : q11EdgeS003G032082E0U = N3.frac (3000331183205432998681) (1301057368805372845000) := rfl
  have hInt2 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1692750276922759972597369339463394025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3000331183205432998681 : Int) * (3000331183205432998681 : Int) * (1692750276922759972597369339463394025000000 : Int) = (9001987208914913552961807056193067747739761 : Int) * 1301057368805372845000 * 1301057368805372845000 := rfl
  have hBridge6 : (q11EdgeS003G032082E0U * q11EdgeS003G032082E0U) = N3.frac (9001987208914913552961807056193067747739761) (1692750276922759972597369339463394025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082E0U ^ 2) = (q11EdgeS003G032082E0U * q11EdgeS003G032082E0U) := pow_two q11EdgeS003G032082E0U
  have hBridge8 : (q11EdgeS003G032082E0U ^ 2) = N3.frac (9001987208914913552961807056193067747739761) (1692750276922759972597369339463394025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((9001987208914913552961807056193067747739761 : Int) * 67710011076910398903894773578535761 + (13387497387612786823225000000000000 : Int) * 1692750276922759972597369339463394025000000) * (1692750276922759972597369339463394025000000 : Int) = (9336674643605233223542432056193067747739761 : Int) * 1692750276922759972597369339463394025000000 * 67710011076910398903894773578535761 := rfl
  have hBridge21 : ((q11EdgeS003G032082E0U ^ 2) + (q11EdgeS003G032082Y ^ 2)) = N3.frac (9336674643605233223542432056193067747739761) (1692750276922759972597369339463394025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G032082E0LogArgument = N3.frac (9336674643605233223542432056193067747739761) (1692750276922759972597369339463394025000000) := rfl
  have hInt23 : (1692750276922759972597369339463394025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1692750276922759972597369339463394025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9336674643605233223542432056193067747739761 : Int) * 1692750276922759972597369339463394025000000 = (9336674643605233223542432056193067747739761 : Int) * 1692750276922759972597369339463394025000000 := rfl
  have hBridge26 : ((q11EdgeS003G032082E0U ^ 2) + (q11EdgeS003G032082Y ^ 2)) = q11EdgeS003G032082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G032082E0AtanArgument_exact : q11EdgeS003G032082E0U / q11EdgeS003G032082Y = q11EdgeS003G032082E0AtanArgument := by
  have hBridge1 : q11EdgeS003G032082E0U = N3.frac (3000331183205432998681) (1301057368805372845000) := rfl
  have hBridge2 : q11EdgeS003G032082Y = N3.frac (115704353365000000) (260211473761074569) := rfl
  have hInt3 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (260211473761074569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (578521766825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (115704353365000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3000331183205432998681 : Int) * 260211473761074569 * (578521766825000000000 : Int) = (3000331183205432998681 : Int) * 1301057368805372845000 * (115704353365000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G032082E0U / q11EdgeS003G032082Y) = N3.frac (3000331183205432998681) (578521766825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G032082E0AtanArgument = N3.frac (3000331183205432998681) (578521766825000000000) := rfl
  have hInt10 : (578521766825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (578521766825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3000331183205432998681 : Int) * 578521766825000000000 = (3000331183205432998681 : Int) * 578521766825000000000 := rfl
  have hBridge13 : (q11EdgeS003G032082E0U / q11EdgeS003G032082Y) = q11EdgeS003G032082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G032082E0LogK : Int := 3
def q11EdgeS003G032082E0LogDown : Rat := ((379034878747 : Rat) / 549755813888)
def q11EdgeS003G032082E0LogUp : Rat := ((758069757495 : Rat) / 1099511627776)
def q11EdgeS003G032082E0LogY : Rat := ((-170720935141 : Rat) / 928790692635)
theorem q11EdgeS003G032082E0LogK_exact : logRed q11EdgeS003G032082E0LogArgument = q11EdgeS003G032082E0LogK := by
  have hBridge1 : q11EdgeS003G032082E0LogArgument = N3.frac (9336674643605233223542432056193067747739761) (1692750276922759972597369339463394025000000) := rfl
  have hInt2 : (1692750276922759972597369339463394025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-585218176337685314596806021783797864898159 : Int) * 9336674643605233223542432056193067747739761 + (3227878194722211801866776417105683214363228 : Int) * 1692750276922759972597369339463394025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G032082E0LogArgument.num = (9336674643605233223542432056193067747739761 : Int) ∧ q11EdgeS003G032082E0LogArgument.den = (1692750276922759972597369339463394025000000 : Nat) := N3.canonical hInt2 (-585218176337685314596806021783797864898159) (3227878194722211801866776417105683214363228) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 9336674643605233223542432056193067747739761 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (9336674643605233223542432056193067747739761 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 9336674643605233223542432056193067747739761 = 142 := N3.log2 hInt5 hInt6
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
  have hInt21 : (9336674643605233223542432056193067747739761 : Int) * 1 * (6771001107691039890389477357853576100000000 : Int) = (9336674643605233223542432056193067747739761 : Int) * 1692750276922759972597369339463394025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G032082E0LogArgument / pow2z (2 : Int)) = N3.frac (9336674643605233223542432056193067747739761) (6771001107691039890389477357853576100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (6771001107691039890389477357853576100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6771001107691039890389477357853576099999999 rfl
  have hInt41 : (4 : Int) * 6771001107691039890389477357853576100000000 < (9336674643605233223542432056193067747739761 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 926019500051540109069386737164898843219282 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G032082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G032082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G032082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 9336674643605233223542432056193067747739761 : Int) - (Nat.log2 1692750276922759972597369339463394025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G032082E0LogArgument (2) he hBridge42
theorem q11EdgeS003G032082E0LogDown_exact : rdn (q11EdgeS003G032082E0LogArgument / pow2z q11EdgeS003G032082E0LogK) = q11EdgeS003G032082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G032082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G032082E0LogK]
  have hBridge8 : pow2z q11EdgeS003G032082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082E0LogArgument = N3.frac (9336674643605233223542432056193067747739761) (1692750276922759972597369339463394025000000) := rfl
  have hInt10 : (1692750276922759972597369339463394025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13542002215382079780778954715707152200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9336674643605233223542432056193067747739761 : Int) * 1 * (13542002215382079780778954715707152200000000 : Int) = (9336674643605233223542432056193067747739761 : Int) * 1692750276922759972597369339463394025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082E0LogArgument / pow2z q11EdgeS003G032082E0LogK) = N3.frac (9336674643605233223542432056193067747739761) (13542002215382079780778954715707152200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (13542002215382079780778954715707152200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (758069757494 : Int) * 13542002215382079780778954715707152200000000 ≤ (9336674643605233223542432056193067747739761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7390674800792271355794040069042175147201536 rfl
  have hInt18 : (9336674643605233223542432056193067747739761 : Int) * 1099511627776 < ((758069757494 : Int)+1) * 13542002215382079780778954715707152200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6151327414589808424984914646664977052798463 rfl
  have hBridge19 : (rdn (q11EdgeS003G032082E0LogArgument / pow2z q11EdgeS003G032082E0LogK)) = N3.frac (758069757494) 1099511627776 := root129_rdn_cert (758069757494 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G032082E0LogDown = N3.frac (379034878747) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (758069757494 : Int) * 549755813888 = (379034878747 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G032082E0LogArgument / pow2z q11EdgeS003G032082E0LogK)) = q11EdgeS003G032082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G032082E0LogUp_exact : rup (q11EdgeS003G032082E0LogArgument / pow2z q11EdgeS003G032082E0LogK) = q11EdgeS003G032082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G032082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G032082E0LogK]
  have hBridge8 : pow2z q11EdgeS003G032082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082E0LogArgument = N3.frac (9336674643605233223542432056193067747739761) (1692750276922759972597369339463394025000000) := rfl
  have hInt10 : (1692750276922759972597369339463394025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13542002215382079780778954715707152200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9336674643605233223542432056193067747739761 : Int) * 1 * (13542002215382079780778954715707152200000000 : Int) = (9336674643605233223542432056193067747739761 : Int) * 1692750276922759972597369339463394025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082E0LogArgument / pow2z q11EdgeS003G032082E0LogK) = N3.frac (9336674643605233223542432056193067747739761) (13542002215382079780778954715707152200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (13542002215382079780778954715707152200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((758069757495 : Int)-1) * 13542002215382079780778954715707152200000000 < (9336674643605233223542432056193067747739761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7390674800792271355794040069042175147201535 rfl
  have hInt18 : (9336674643605233223542432056193067747739761 : Int) * 1099511627776 ≤ (758069757495 : Int) * 13542002215382079780778954715707152200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6151327414589808424984914646664977052798464 rfl
  have hBridge19 : (rup (q11EdgeS003G032082E0LogArgument / pow2z q11EdgeS003G032082E0LogK)) = N3.frac (758069757495) 1099511627776 := root129_rup_cert (758069757495 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G032082E0LogUp = N3.frac (758069757495) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (758069757495 : Int) * 1099511627776 = (758069757495 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G032082E0LogArgument / pow2z q11EdgeS003G032082E0LogK)) = q11EdgeS003G032082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G032082E0LogY_exact : logCoordinate q11EdgeS003G032082E0LogDown = q11EdgeS003G032082E0LogY := by
  have hBridge1 : q11EdgeS003G032082E0LogDown = N3.frac (379034878747) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((379034878747 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-170720935141 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G032082E0LogDown - (1 : Rat)) = N3.frac (-170720935141) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((379034878747 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (928790692635 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G032082E0LogDown + (1 : Rat)) = N3.frac (928790692635) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (928790692635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (928790692635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-170720935141 : Int) * 549755813888 * (928790692635 : Int) = (-170720935141 : Int) * 549755813888 * (928790692635 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G032082E0LogDown - (1 : Rat)) / (q11EdgeS003G032082E0LogDown + (1 : Rat))) = N3.frac (-170720935141) (928790692635) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G032082E0LogDown = ((q11EdgeS003G032082E0LogDown - (1 : Rat)) / (q11EdgeS003G032082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G032082E0LogDown = N3.frac (-170720935141) (928790692635) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G032082E0LogY = N3.frac (-170720935141) (928790692635) := rfl
  have hInt23 : (928790692635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (928790692635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-170720935141 : Int) * 928790692635 = (-170720935141 : Int) * 928790692635 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G032082E0LogDown = q11EdgeS003G032082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G032082E0LogH0 : Rat := ((12402584118375975027396077552594972181471718112516827770724401752772967347798944598366845338906174283130304787428619620244 : Rat) / 12261624651990435884794805619339393901528666097607125375381315017864015241172129329050169375123642695936037520029208984375)
def q11EdgeS003G032082E0LogH1 : Rat := ((4836382990093290321045951241996435790779215554477399169237867981059315841173943977792262797715749 : Rat) / 14213868987261727760343090526259289535470650445036557792266144348698111394871424450336517843359375)
def q11EdgeS003G032082E0LogH2 : Rat := ((3377063217303460461620722754974341913612193397927044151872459315127315104 : Rat) / 16476941459323209572258725020939430074762255860488270978736121428836734375)
def q11EdgeS003G032082E0LogH3 : Rat := ((2802303600022449432229229103262159944137828195309 : Rat) / 19100330817546529583515344746860158756047048949375)
def q11EdgeS003G032082E0LogH4 : Rat := ((361166088786599675329052 : Rat) / 3163057885993144491891825)
def q11EdgeS003G032082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G032082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G032082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G032082E0LogP1 : Rat := ((29145637695417528689881 : Rat) / 862652150725403043243225)
def q11EdgeS003G032082E0LogP2 : Rat := ((849468196672543192870253607535463744271794161 : Rat) / 744168733151163490266831613514032159326508400625)
def q11EdgeS003G032082E0LogP3 : Rat := ((24758292293997625796887181390878849843124340350514075929423635584841 : Rat) / 641958758155449723594495780036601171743983994564478090080628107617015625)
def q11EdgeS003G032082E0LogP4 : Rat := ((721596217158102522011463134387399928620106060230144392239034159373146828166669633953693921 : Rat) / 553787103399807575078302228295816475407947419936489264633745883715510833566419134428695500390625)
def q11EdgeS003G032082E0LogP5 : Rat := ((21031381907673885763384975270763582259995173455652382573218020111253648682536050377349313629765583752055603913401 : Rat) / 477725635791835164342654764389846515643974003802875014625246039657039554850862181651305300329492572568936526754384765625)
def q11EdgeS003G032082E0LogP6 : Rat := ((612973037315022220006735030071192480834790119730627650232866111157774352243242243873391448308679946414921944023548657893321576108995281 : Rat) / 412111047172487187004496229742680503524367714744464573286754625221907691850279827810953351107709060048805664478248254738213553047052031494140625)
theorem q11EdgeS003G032082E0LogH6_exact : hsum (q11EdgeS003G032082E0LogY ^ 2) 6 0 = q11EdgeS003G032082E0LogH6 := by
  have hBridge1 : q11EdgeS003G032082E0LogY = N3.frac (-170720935141) (928790692635) := rfl
  have hInt2 : (928790692635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (928790692635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (862652150725403043243225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-170720935141 : Int) * (-170720935141 : Int) * (862652150725403043243225 : Int) = (29145637695417528689881 : Int) * 928790692635 * 928790692635 := rfl
  have hBridge6 : (q11EdgeS003G032082E0LogY * q11EdgeS003G032082E0LogY) = N3.frac (29145637695417528689881) (862652150725403043243225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082E0LogY ^ 2) = (q11EdgeS003G032082E0LogY * q11EdgeS003G032082E0LogY) := pow_two q11EdgeS003G032082E0LogY
  have hBridge8 : (q11EdgeS003G032082E0LogY ^ 2) = N3.frac (29145637695417528689881) (862652150725403043243225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G032082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G032082E0LogH5_exact : hsum (q11EdgeS003G032082E0LogY ^ 2) 5 1 = q11EdgeS003G032082E0LogH5 := by
  have hBridge1 : q11EdgeS003G032082E0LogY = N3.frac (-170720935141) (928790692635) := rfl
  have hInt2 : (928790692635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (928790692635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (862652150725403043243225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-170720935141 : Int) * (-170720935141 : Int) * (862652150725403043243225 : Int) = (29145637695417528689881 : Int) * 928790692635 * 928790692635 := rfl
  have hBridge6 : (q11EdgeS003G032082E0LogY * q11EdgeS003G032082E0LogY) = N3.frac (29145637695417528689881) (862652150725403043243225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082E0LogY ^ 2) = (q11EdgeS003G032082E0LogY * q11EdgeS003G032082E0LogY) := pow_two q11EdgeS003G032082E0LogY
  have hBridge8 : (q11EdgeS003G032082E0LogY ^ 2) = N3.frac (29145637695417528689881) (862652150725403043243225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (862652150725403043243225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29145637695417528689881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 862652150725403043243225 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G032082E0LogY ^ 2) * q11EdgeS003G032082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G032082E0LogY ^ 2) * q11EdgeS003G032082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G032082E0LogY ^ 2) * q11EdgeS003G032082E0LogH6)) = q11EdgeS003G032082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082E0LogY ^ 2) 5 0 q11EdgeS003G032082E0LogH6 q11EdgeS003G032082E0LogH5 q11EdgeS003G032082E0LogH6_exact hBridge32
theorem q11EdgeS003G032082E0LogH4_exact : hsum (q11EdgeS003G032082E0LogY ^ 2) 4 2 = q11EdgeS003G032082E0LogH4 := by
  have hBridge1 : q11EdgeS003G032082E0LogY = N3.frac (-170720935141) (928790692635) := rfl
  have hInt2 : (928790692635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (928790692635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (862652150725403043243225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-170720935141 : Int) * (-170720935141 : Int) * (862652150725403043243225 : Int) = (29145637695417528689881 : Int) * 928790692635 * 928790692635 := rfl
  have hBridge6 : (q11EdgeS003G032082E0LogY * q11EdgeS003G032082E0LogY) = N3.frac (29145637695417528689881) (862652150725403043243225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082E0LogY ^ 2) = (q11EdgeS003G032082E0LogY * q11EdgeS003G032082E0LogY) := pow_two q11EdgeS003G032082E0LogY
  have hBridge8 : (q11EdgeS003G032082E0LogY ^ 2) = N3.frac (29145637695417528689881) (862652150725403043243225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082E0LogH4 = N3.frac (361166088786599675329052) (3163057885993144491891825) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (862652150725403043243225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9489173657979433475675475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29145637695417528689881 : Int) * (1 : Int) * (9489173657979433475675475 : Int) = (29145637695417528689881 : Int) * 862652150725403043243225 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G032082E0LogY ^ 2) * q11EdgeS003G032082E0LogH5) = N3.frac (29145637695417528689881) (9489173657979433475675475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9489173657979433475675475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3163057885993144491891825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9489173657979433475675475 + (29145637695417528689881 : Int) * 9) * (3163057885993144491891825 : Int) = (361166088786599675329052 : Int) * 9 * 9489173657979433475675475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G032082E0LogY ^ 2) * q11EdgeS003G032082E0LogH5)) = N3.frac (361166088786599675329052) (3163057885993144491891825) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3163057885993144491891825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3163057885993144491891825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (361166088786599675329052 : Int) * 3163057885993144491891825 = (361166088786599675329052 : Int) * 3163057885993144491891825 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G032082E0LogY ^ 2) * q11EdgeS003G032082E0LogH5)) = q11EdgeS003G032082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082E0LogY ^ 2) 4 1 q11EdgeS003G032082E0LogH5 q11EdgeS003G032082E0LogH4 q11EdgeS003G032082E0LogH5_exact hBridge32
theorem q11EdgeS003G032082E0LogH3_exact : hsum (q11EdgeS003G032082E0LogY ^ 2) 3 3 = q11EdgeS003G032082E0LogH3 := by
  have hBridge1 : q11EdgeS003G032082E0LogY = N3.frac (-170720935141) (928790692635) := rfl
  have hInt2 : (928790692635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (928790692635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (862652150725403043243225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-170720935141 : Int) * (-170720935141 : Int) * (862652150725403043243225 : Int) = (29145637695417528689881 : Int) * 928790692635 * 928790692635 := rfl
  have hBridge6 : (q11EdgeS003G032082E0LogY * q11EdgeS003G032082E0LogY) = N3.frac (29145637695417528689881) (862652150725403043243225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082E0LogY ^ 2) = (q11EdgeS003G032082E0LogY * q11EdgeS003G032082E0LogY) := pow_two q11EdgeS003G032082E0LogY
  have hBridge8 : (q11EdgeS003G032082E0LogY ^ 2) = N3.frac (29145637695417528689881) (862652150725403043243225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082E0LogH3 = N3.frac (2802303600022449432229229103262159944137828195309) (19100330817546529583515344746860158756047048949375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082E0LogH4 = N3.frac (361166088786599675329052) (3163057885993144491891825) := rfl
  have hInt19 : (862652150725403043243225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3163057885993144491891825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2728618688220932797645049249551451250863864135625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29145637695417528689881 : Int) * (361166088786599675329052 : Int) * (2728618688220932797645049249551451250863864135625 : Int) = (10526415971645233512025693387244099039137722812 : Int) * 862652150725403043243225 * 3163057885993144491891825 := rfl
  have hBridge23 : ((q11EdgeS003G032082E0LogY ^ 2) * q11EdgeS003G032082E0LogH4) = N3.frac (10526415971645233512025693387244099039137722812) (2728618688220932797645049249551451250863864135625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2728618688220932797645049249551451250863864135625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19100330817546529583515344746860158756047048949375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2728618688220932797645049249551451250863864135625 + (10526415971645233512025693387244099039137722812 : Int) * 7) * (19100330817546529583515344746860158756047048949375 : Int) = (2802303600022449432229229103262159944137828195309 : Int) * 7 * 2728618688220932797645049249551451250863864135625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G032082E0LogY ^ 2) * q11EdgeS003G032082E0LogH4)) = N3.frac (2802303600022449432229229103262159944137828195309) (19100330817546529583515344746860158756047048949375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19100330817546529583515344746860158756047048949375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19100330817546529583515344746860158756047048949375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2802303600022449432229229103262159944137828195309 : Int) * 19100330817546529583515344746860158756047048949375 = (2802303600022449432229229103262159944137828195309 : Int) * 19100330817546529583515344746860158756047048949375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G032082E0LogY ^ 2) * q11EdgeS003G032082E0LogH4)) = q11EdgeS003G032082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082E0LogY ^ 2) 3 2 q11EdgeS003G032082E0LogH4 q11EdgeS003G032082E0LogH3 q11EdgeS003G032082E0LogH4_exact hBridge32
theorem q11EdgeS003G032082E0LogH2_exact : hsum (q11EdgeS003G032082E0LogY ^ 2) 2 4 = q11EdgeS003G032082E0LogH2 := by
  have hBridge1 : q11EdgeS003G032082E0LogY = N3.frac (-170720935141) (928790692635) := rfl
  have hInt2 : (928790692635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (928790692635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (862652150725403043243225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-170720935141 : Int) * (-170720935141 : Int) * (862652150725403043243225 : Int) = (29145637695417528689881 : Int) * 928790692635 * 928790692635 := rfl
  have hBridge6 : (q11EdgeS003G032082E0LogY * q11EdgeS003G032082E0LogY) = N3.frac (29145637695417528689881) (862652150725403043243225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082E0LogY ^ 2) = (q11EdgeS003G032082E0LogY * q11EdgeS003G032082E0LogY) := pow_two q11EdgeS003G032082E0LogY
  have hBridge8 : (q11EdgeS003G032082E0LogY ^ 2) = N3.frac (29145637695417528689881) (862652150725403043243225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082E0LogH2 = N3.frac (3377063217303460461620722754974341913612193397927044151872459315127315104) (16476941459323209572258725020939430074762255860488270978736121428836734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082E0LogH3 = N3.frac (2802303600022449432229229103262159944137828195309) (19100330817546529583515344746860158756047048949375) := rfl
  have hInt19 : (862652150725403043243225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19100330817546529583515344746860158756047048949375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16476941459323209572258725020939430074762255860488270978736121428836734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29145637695417528689881 : Int) * (2802303600022449432229229103262159944137828195309 : Int) * (16476941459323209572258725020939430074762255860488270978736121428836734375 : Int) = (81674925438818547168977750786455898659742225829389956125235029359968229 : Int) * 862652150725403043243225 * 19100330817546529583515344746860158756047048949375 := rfl
  have hBridge23 : ((q11EdgeS003G032082E0LogY ^ 2) * q11EdgeS003G032082E0LogH3) = N3.frac (81674925438818547168977750786455898659742225829389956125235029359968229) (16476941459323209572258725020939430074762255860488270978736121428836734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16476941459323209572258725020939430074762255860488270978736121428836734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16476941459323209572258725020939430074762255860488270978736121428836734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16476941459323209572258725020939430074762255860488270978736121428836734375 + (81674925438818547168977750786455898659742225829389956125235029359968229 : Int) * 5) * (16476941459323209572258725020939430074762255860488270978736121428836734375 : Int) = (3377063217303460461620722754974341913612193397927044151872459315127315104 : Int) * 5 * 16476941459323209572258725020939430074762255860488270978736121428836734375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G032082E0LogY ^ 2) * q11EdgeS003G032082E0LogH3)) = N3.frac (3377063217303460461620722754974341913612193397927044151872459315127315104) (16476941459323209572258725020939430074762255860488270978736121428836734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16476941459323209572258725020939430074762255860488270978736121428836734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16476941459323209572258725020939430074762255860488270978736121428836734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3377063217303460461620722754974341913612193397927044151872459315127315104 : Int) * 16476941459323209572258725020939430074762255860488270978736121428836734375 = (3377063217303460461620722754974341913612193397927044151872459315127315104 : Int) * 16476941459323209572258725020939430074762255860488270978736121428836734375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G032082E0LogY ^ 2) * q11EdgeS003G032082E0LogH3)) = q11EdgeS003G032082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082E0LogY ^ 2) 2 3 q11EdgeS003G032082E0LogH3 q11EdgeS003G032082E0LogH2 q11EdgeS003G032082E0LogH3_exact hBridge32
theorem q11EdgeS003G032082E0LogH1_exact : hsum (q11EdgeS003G032082E0LogY ^ 2) 1 5 = q11EdgeS003G032082E0LogH1 := by
  have hBridge1 : q11EdgeS003G032082E0LogY = N3.frac (-170720935141) (928790692635) := rfl
  have hInt2 : (928790692635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (928790692635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (862652150725403043243225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-170720935141 : Int) * (-170720935141 : Int) * (862652150725403043243225 : Int) = (29145637695417528689881 : Int) * 928790692635 * 928790692635 := rfl
  have hBridge6 : (q11EdgeS003G032082E0LogY * q11EdgeS003G032082E0LogY) = N3.frac (29145637695417528689881) (862652150725403043243225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082E0LogY ^ 2) = (q11EdgeS003G032082E0LogY * q11EdgeS003G032082E0LogY) := pow_two q11EdgeS003G032082E0LogY
  have hBridge8 : (q11EdgeS003G032082E0LogY ^ 2) = N3.frac (29145637695417528689881) (862652150725403043243225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082E0LogH1 = N3.frac (4836382990093290321045951241996435790779215554477399169237867981059315841173943977792262797715749) (14213868987261727760343090526259289535470650445036557792266144348698111394871424450336517843359375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082E0LogH2 = N3.frac (3377063217303460461620722754974341913612193397927044151872459315127315104) (16476941459323209572258725020939430074762255860488270978736121428836734375) := rfl
  have hInt19 : (862652150725403043243225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16476941459323209572258725020939430074762255860488270978736121428836734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14213868987261727760343090526259289535470650445036557792266144348698111394871424450336517843359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29145637695417528689881 : Int) * (3377063217303460461620722754974341913612193397927044151872459315127315104 : Int) * (14213868987261727760343090526259289535470650445036557792266144348698111394871424450336517843359375 : Int) = (98426661006047734264921066576672612288998739465213238482486531493278709550135827680090183262624 : Int) * 862652150725403043243225 * 16476941459323209572258725020939430074762255860488270978736121428836734375 := rfl
  have hBridge23 : ((q11EdgeS003G032082E0LogY ^ 2) * q11EdgeS003G032082E0LogH2) = N3.frac (98426661006047734264921066576672612288998739465213238482486531493278709550135827680090183262624) (14213868987261727760343090526259289535470650445036557792266144348698111394871424450336517843359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14213868987261727760343090526259289535470650445036557792266144348698111394871424450336517843359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14213868987261727760343090526259289535470650445036557792266144348698111394871424450336517843359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14213868987261727760343090526259289535470650445036557792266144348698111394871424450336517843359375 + (98426661006047734264921066576672612288998739465213238482486531493278709550135827680090183262624 : Int) * 3) * (14213868987261727760343090526259289535470650445036557792266144348698111394871424450336517843359375 : Int) = (4836382990093290321045951241996435790779215554477399169237867981059315841173943977792262797715749 : Int) * 3 * 14213868987261727760343090526259289535470650445036557792266144348698111394871424450336517843359375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G032082E0LogY ^ 2) * q11EdgeS003G032082E0LogH2)) = N3.frac (4836382990093290321045951241996435790779215554477399169237867981059315841173943977792262797715749) (14213868987261727760343090526259289535470650445036557792266144348698111394871424450336517843359375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14213868987261727760343090526259289535470650445036557792266144348698111394871424450336517843359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14213868987261727760343090526259289535470650445036557792266144348698111394871424450336517843359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4836382990093290321045951241996435790779215554477399169237867981059315841173943977792262797715749 : Int) * 14213868987261727760343090526259289535470650445036557792266144348698111394871424450336517843359375 = (4836382990093290321045951241996435790779215554477399169237867981059315841173943977792262797715749 : Int) * 14213868987261727760343090526259289535470650445036557792266144348698111394871424450336517843359375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G032082E0LogY ^ 2) * q11EdgeS003G032082E0LogH2)) = q11EdgeS003G032082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082E0LogY ^ 2) 1 4 q11EdgeS003G032082E0LogH2 q11EdgeS003G032082E0LogH1 q11EdgeS003G032082E0LogH2_exact hBridge32
theorem q11EdgeS003G032082E0LogH0_exact : hsum (q11EdgeS003G032082E0LogY ^ 2) 0 6 = q11EdgeS003G032082E0LogH0 := by
  have hBridge1 : q11EdgeS003G032082E0LogY = N3.frac (-170720935141) (928790692635) := rfl
  have hInt2 : (928790692635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (928790692635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (862652150725403043243225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-170720935141 : Int) * (-170720935141 : Int) * (862652150725403043243225 : Int) = (29145637695417528689881 : Int) * 928790692635 * 928790692635 := rfl
  have hBridge6 : (q11EdgeS003G032082E0LogY * q11EdgeS003G032082E0LogY) = N3.frac (29145637695417528689881) (862652150725403043243225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082E0LogY ^ 2) = (q11EdgeS003G032082E0LogY * q11EdgeS003G032082E0LogY) := pow_two q11EdgeS003G032082E0LogY
  have hBridge8 : (q11EdgeS003G032082E0LogY ^ 2) = N3.frac (29145637695417528689881) (862652150725403043243225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082E0LogH0 = N3.frac (12402584118375975027396077552594972181471718112516827770724401752772967347798944598366845338906174283130304787428619620244) (12261624651990435884794805619339393901528666097607125375381315017864015241172129329050169375123642695936037520029208984375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082E0LogH1 = N3.frac (4836382990093290321045951241996435790779215554477399169237867981059315841173943977792262797715749) (14213868987261727760343090526259289535470650445036557792266144348698111394871424450336517843359375) := rfl
  have hInt19 : (862652150725403043243225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14213868987261727760343090526259289535470650445036557792266144348698111394871424450336517843359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12261624651990435884794805619339393901528666097607125375381315017864015241172129329050169375123642695936037520029208984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29145637695417528689881 : Int) * (4836382990093290321045951241996435790779215554477399169237867981059315841173943977792262797715749 : Int) * (12261624651990435884794805619339393901528666097607125375381315017864015241172129329050169375123642695936037520029208984375 : Int) = (140959466385539142601271933255578279943052014909702395343086734908952106626815269316675963782531587194267267399410635869 : Int) * 862652150725403043243225 * 14213868987261727760343090526259289535470650445036557792266144348698111394871424450336517843359375 := rfl
  have hBridge23 : ((q11EdgeS003G032082E0LogY ^ 2) * q11EdgeS003G032082E0LogH1) = N3.frac (140959466385539142601271933255578279943052014909702395343086734908952106626815269316675963782531587194267267399410635869) (12261624651990435884794805619339393901528666097607125375381315017864015241172129329050169375123642695936037520029208984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12261624651990435884794805619339393901528666097607125375381315017864015241172129329050169375123642695936037520029208984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12261624651990435884794805619339393901528666097607125375381315017864015241172129329050169375123642695936037520029208984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12261624651990435884794805619339393901528666097607125375381315017864015241172129329050169375123642695936037520029208984375 + (140959466385539142601271933255578279943052014909702395343086734908952106626815269316675963782531587194267267399410635869 : Int) * 1) * (12261624651990435884794805619339393901528666097607125375381315017864015241172129329050169375123642695936037520029208984375 : Int) = (12402584118375975027396077552594972181471718112516827770724401752772967347798944598366845338906174283130304787428619620244 : Int) * 1 * 12261624651990435884794805619339393901528666097607125375381315017864015241172129329050169375123642695936037520029208984375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G032082E0LogY ^ 2) * q11EdgeS003G032082E0LogH1)) = N3.frac (12402584118375975027396077552594972181471718112516827770724401752772967347798944598366845338906174283130304787428619620244) (12261624651990435884794805619339393901528666097607125375381315017864015241172129329050169375123642695936037520029208984375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12261624651990435884794805619339393901528666097607125375381315017864015241172129329050169375123642695936037520029208984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12261624651990435884794805619339393901528666097607125375381315017864015241172129329050169375123642695936037520029208984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12402584118375975027396077552594972181471718112516827770724401752772967347798944598366845338906174283130304787428619620244 : Int) * 12261624651990435884794805619339393901528666097607125375381315017864015241172129329050169375123642695936037520029208984375 = (12402584118375975027396077552594972181471718112516827770724401752772967347798944598366845338906174283130304787428619620244 : Int) * 12261624651990435884794805619339393901528666097607125375381315017864015241172129329050169375123642695936037520029208984375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G032082E0LogY ^ 2) * q11EdgeS003G032082E0LogH1)) = q11EdgeS003G032082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082E0LogY ^ 2) 0 5 q11EdgeS003G032082E0LogH1 q11EdgeS003G032082E0LogH0 q11EdgeS003G032082E0LogH1_exact hBridge32
theorem q11EdgeS003G032082E0LogP0_exact : (q11EdgeS003G032082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G032082E0LogP0 := by
  have hBridge1 : q11EdgeS003G032082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G032082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G032082E0LogP1_exact : (q11EdgeS003G032082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G032082E0LogP1 := by
  have hBridge1 : q11EdgeS003G032082E0LogP1 = N3.frac (29145637695417528689881) (862652150725403043243225) := rfl
  have hBridge2 : q11EdgeS003G032082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G032082E0LogY = N3.frac (-170720935141) (928790692635) := rfl
  have hInt4 : (928790692635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (928790692635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (862652150725403043243225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-170720935141 : Int) * (-170720935141 : Int) * (862652150725403043243225 : Int) = (29145637695417528689881 : Int) * 928790692635 * 928790692635 := rfl
  have hBridge8 : (q11EdgeS003G032082E0LogY * q11EdgeS003G032082E0LogY) = N3.frac (29145637695417528689881) (862652150725403043243225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082E0LogY ^ 2) = (q11EdgeS003G032082E0LogY * q11EdgeS003G032082E0LogY) := pow_two q11EdgeS003G032082E0LogY
  have hBridge10 : (q11EdgeS003G032082E0LogY ^ 2) = N3.frac (29145637695417528689881) (862652150725403043243225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (862652150725403043243225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (862652150725403043243225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (29145637695417528689881 : Int) * (862652150725403043243225 : Int) = (29145637695417528689881 : Int) * 1 * 862652150725403043243225 := rfl
  have hBridge15 : (q11EdgeS003G032082E0LogP0 * (q11EdgeS003G032082E0LogY ^ 2)) = N3.frac (29145637695417528689881) (862652150725403043243225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (862652150725403043243225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (862652150725403043243225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29145637695417528689881 : Int) * 862652150725403043243225 = (29145637695417528689881 : Int) * 862652150725403043243225 := rfl
  have hBridge19 : (q11EdgeS003G032082E0LogP0 * (q11EdgeS003G032082E0LogY ^ 2)) = q11EdgeS003G032082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082E0LogY ^ 2) 0 q11EdgeS003G032082E0LogP0 q11EdgeS003G032082E0LogP1 q11EdgeS003G032082E0LogP0_exact hBridge19
theorem q11EdgeS003G032082E0LogP2_exact : (q11EdgeS003G032082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G032082E0LogP2 := by
  have hBridge1 : q11EdgeS003G032082E0LogP2 = N3.frac (849468196672543192870253607535463744271794161) (744168733151163490266831613514032159326508400625) := rfl
  have hBridge2 : q11EdgeS003G032082E0LogP1 = N3.frac (29145637695417528689881) (862652150725403043243225) := rfl
  have hBridge3 : q11EdgeS003G032082E0LogY = N3.frac (-170720935141) (928790692635) := rfl
  have hInt4 : (928790692635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (928790692635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (862652150725403043243225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-170720935141 : Int) * (-170720935141 : Int) * (862652150725403043243225 : Int) = (29145637695417528689881 : Int) * 928790692635 * 928790692635 := rfl
  have hBridge8 : (q11EdgeS003G032082E0LogY * q11EdgeS003G032082E0LogY) = N3.frac (29145637695417528689881) (862652150725403043243225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082E0LogY ^ 2) = (q11EdgeS003G032082E0LogY * q11EdgeS003G032082E0LogY) := pow_two q11EdgeS003G032082E0LogY
  have hBridge10 : (q11EdgeS003G032082E0LogY ^ 2) = N3.frac (29145637695417528689881) (862652150725403043243225) := hBridge9.trans hBridge8
  have hInt11 : (862652150725403043243225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (862652150725403043243225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (744168733151163490266831613514032159326508400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29145637695417528689881 : Int) * (29145637695417528689881 : Int) * (744168733151163490266831613514032159326508400625 : Int) = (849468196672543192870253607535463744271794161 : Int) * 862652150725403043243225 * 862652150725403043243225 := rfl
  have hBridge15 : (q11EdgeS003G032082E0LogP1 * (q11EdgeS003G032082E0LogY ^ 2)) = N3.frac (849468196672543192870253607535463744271794161) (744168733151163490266831613514032159326508400625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (744168733151163490266831613514032159326508400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (744168733151163490266831613514032159326508400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (849468196672543192870253607535463744271794161 : Int) * 744168733151163490266831613514032159326508400625 = (849468196672543192870253607535463744271794161 : Int) * 744168733151163490266831613514032159326508400625 := rfl
  have hBridge19 : (q11EdgeS003G032082E0LogP1 * (q11EdgeS003G032082E0LogY ^ 2)) = q11EdgeS003G032082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082E0LogY ^ 2) 1 q11EdgeS003G032082E0LogP1 q11EdgeS003G032082E0LogP2 q11EdgeS003G032082E0LogP1_exact hBridge19
theorem q11EdgeS003G032082E0LogP3_exact : (q11EdgeS003G032082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G032082E0LogP3 := by
  have hBridge1 : q11EdgeS003G032082E0LogP3 = N3.frac (24758292293997625796887181390878849843124340350514075929423635584841) (641958758155449723594495780036601171743983994564478090080628107617015625) := rfl
  have hBridge2 : q11EdgeS003G032082E0LogP2 = N3.frac (849468196672543192870253607535463744271794161) (744168733151163490266831613514032159326508400625) := rfl
  have hBridge3 : q11EdgeS003G032082E0LogY = N3.frac (-170720935141) (928790692635) := rfl
  have hInt4 : (928790692635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (928790692635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (862652150725403043243225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-170720935141 : Int) * (-170720935141 : Int) * (862652150725403043243225 : Int) = (29145637695417528689881 : Int) * 928790692635 * 928790692635 := rfl
  have hBridge8 : (q11EdgeS003G032082E0LogY * q11EdgeS003G032082E0LogY) = N3.frac (29145637695417528689881) (862652150725403043243225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082E0LogY ^ 2) = (q11EdgeS003G032082E0LogY * q11EdgeS003G032082E0LogY) := pow_two q11EdgeS003G032082E0LogY
  have hBridge10 : (q11EdgeS003G032082E0LogY ^ 2) = N3.frac (29145637695417528689881) (862652150725403043243225) := hBridge9.trans hBridge8
  have hInt11 : (744168733151163490266831613514032159326508400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (862652150725403043243225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (641958758155449723594495780036601171743983994564478090080628107617015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (849468196672543192870253607535463744271794161 : Int) * (29145637695417528689881 : Int) * (641958758155449723594495780036601171743983994564478090080628107617015625 : Int) = (24758292293997625796887181390878849843124340350514075929423635584841 : Int) * 744168733151163490266831613514032159326508400625 * 862652150725403043243225 := rfl
  have hBridge15 : (q11EdgeS003G032082E0LogP2 * (q11EdgeS003G032082E0LogY ^ 2)) = N3.frac (24758292293997625796887181390878849843124340350514075929423635584841) (641958758155449723594495780036601171743983994564478090080628107617015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (641958758155449723594495780036601171743983994564478090080628107617015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (641958758155449723594495780036601171743983994564478090080628107617015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24758292293997625796887181390878849843124340350514075929423635584841 : Int) * 641958758155449723594495780036601171743983994564478090080628107617015625 = (24758292293997625796887181390878849843124340350514075929423635584841 : Int) * 641958758155449723594495780036601171743983994564478090080628107617015625 := rfl
  have hBridge19 : (q11EdgeS003G032082E0LogP2 * (q11EdgeS003G032082E0LogY ^ 2)) = q11EdgeS003G032082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082E0LogY ^ 2) 2 q11EdgeS003G032082E0LogP2 q11EdgeS003G032082E0LogP3 q11EdgeS003G032082E0LogP2_exact hBridge19
theorem q11EdgeS003G032082E0LogP4_exact : (q11EdgeS003G032082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G032082E0LogP4 := by
  have hBridge1 : q11EdgeS003G032082E0LogP4 = N3.frac (721596217158102522011463134387399928620106060230144392239034159373146828166669633953693921) (553787103399807575078302228295816475407947419936489264633745883715510833566419134428695500390625) := rfl
  have hBridge2 : q11EdgeS003G032082E0LogP3 = N3.frac (24758292293997625796887181390878849843124340350514075929423635584841) (641958758155449723594495780036601171743983994564478090080628107617015625) := rfl
  have hBridge3 : q11EdgeS003G032082E0LogY = N3.frac (-170720935141) (928790692635) := rfl
  have hInt4 : (928790692635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (928790692635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (862652150725403043243225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-170720935141 : Int) * (-170720935141 : Int) * (862652150725403043243225 : Int) = (29145637695417528689881 : Int) * 928790692635 * 928790692635 := rfl
  have hBridge8 : (q11EdgeS003G032082E0LogY * q11EdgeS003G032082E0LogY) = N3.frac (29145637695417528689881) (862652150725403043243225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082E0LogY ^ 2) = (q11EdgeS003G032082E0LogY * q11EdgeS003G032082E0LogY) := pow_two q11EdgeS003G032082E0LogY
  have hBridge10 : (q11EdgeS003G032082E0LogY ^ 2) = N3.frac (29145637695417528689881) (862652150725403043243225) := hBridge9.trans hBridge8
  have hInt11 : (641958758155449723594495780036601171743983994564478090080628107617015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (862652150725403043243225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (553787103399807575078302228295816475407947419936489264633745883715510833566419134428695500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24758292293997625796887181390878849843124340350514075929423635584841 : Int) * (29145637695417528689881 : Int) * (553787103399807575078302228295816475407947419936489264633745883715510833566419134428695500390625 : Int) = (721596217158102522011463134387399928620106060230144392239034159373146828166669633953693921 : Int) * 641958758155449723594495780036601171743983994564478090080628107617015625 * 862652150725403043243225 := rfl
  have hBridge15 : (q11EdgeS003G032082E0LogP3 * (q11EdgeS003G032082E0LogY ^ 2)) = N3.frac (721596217158102522011463134387399928620106060230144392239034159373146828166669633953693921) (553787103399807575078302228295816475407947419936489264633745883715510833566419134428695500390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (553787103399807575078302228295816475407947419936489264633745883715510833566419134428695500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (553787103399807575078302228295816475407947419936489264633745883715510833566419134428695500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (721596217158102522011463134387399928620106060230144392239034159373146828166669633953693921 : Int) * 553787103399807575078302228295816475407947419936489264633745883715510833566419134428695500390625 = (721596217158102522011463134387399928620106060230144392239034159373146828166669633953693921 : Int) * 553787103399807575078302228295816475407947419936489264633745883715510833566419134428695500390625 := rfl
  have hBridge19 : (q11EdgeS003G032082E0LogP3 * (q11EdgeS003G032082E0LogY ^ 2)) = q11EdgeS003G032082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082E0LogY ^ 2) 3 q11EdgeS003G032082E0LogP3 q11EdgeS003G032082E0LogP4 q11EdgeS003G032082E0LogP3_exact hBridge19
theorem q11EdgeS003G032082E0LogP5_exact : (q11EdgeS003G032082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G032082E0LogP5 := by
  have hBridge1 : q11EdgeS003G032082E0LogP5 = N3.frac (21031381907673885763384975270763582259995173455652382573218020111253648682536050377349313629765583752055603913401) (477725635791835164342654764389846515643974003802875014625246039657039554850862181651305300329492572568936526754384765625) := rfl
  have hBridge2 : q11EdgeS003G032082E0LogP4 = N3.frac (721596217158102522011463134387399928620106060230144392239034159373146828166669633953693921) (553787103399807575078302228295816475407947419936489264633745883715510833566419134428695500390625) := rfl
  have hBridge3 : q11EdgeS003G032082E0LogY = N3.frac (-170720935141) (928790692635) := rfl
  have hInt4 : (928790692635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (928790692635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (862652150725403043243225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-170720935141 : Int) * (-170720935141 : Int) * (862652150725403043243225 : Int) = (29145637695417528689881 : Int) * 928790692635 * 928790692635 := rfl
  have hBridge8 : (q11EdgeS003G032082E0LogY * q11EdgeS003G032082E0LogY) = N3.frac (29145637695417528689881) (862652150725403043243225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082E0LogY ^ 2) = (q11EdgeS003G032082E0LogY * q11EdgeS003G032082E0LogY) := pow_two q11EdgeS003G032082E0LogY
  have hBridge10 : (q11EdgeS003G032082E0LogY ^ 2) = N3.frac (29145637695417528689881) (862652150725403043243225) := hBridge9.trans hBridge8
  have hInt11 : (553787103399807575078302228295816475407947419936489264633745883715510833566419134428695500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (862652150725403043243225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (477725635791835164342654764389846515643974003802875014625246039657039554850862181651305300329492572568936526754384765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (721596217158102522011463134387399928620106060230144392239034159373146828166669633953693921 : Int) * (29145637695417528689881 : Int) * (477725635791835164342654764389846515643974003802875014625246039657039554850862181651305300329492572568936526754384765625 : Int) = (21031381907673885763384975270763582259995173455652382573218020111253648682536050377349313629765583752055603913401 : Int) * 553787103399807575078302228295816475407947419936489264633745883715510833566419134428695500390625 * 862652150725403043243225 := rfl
  have hBridge15 : (q11EdgeS003G032082E0LogP4 * (q11EdgeS003G032082E0LogY ^ 2)) = N3.frac (21031381907673885763384975270763582259995173455652382573218020111253648682536050377349313629765583752055603913401) (477725635791835164342654764389846515643974003802875014625246039657039554850862181651305300329492572568936526754384765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (477725635791835164342654764389846515643974003802875014625246039657039554850862181651305300329492572568936526754384765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (477725635791835164342654764389846515643974003802875014625246039657039554850862181651305300329492572568936526754384765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21031381907673885763384975270763582259995173455652382573218020111253648682536050377349313629765583752055603913401 : Int) * 477725635791835164342654764389846515643974003802875014625246039657039554850862181651305300329492572568936526754384765625 = (21031381907673885763384975270763582259995173455652382573218020111253648682536050377349313629765583752055603913401 : Int) * 477725635791835164342654764389846515643974003802875014625246039657039554850862181651305300329492572568936526754384765625 := rfl
  have hBridge19 : (q11EdgeS003G032082E0LogP4 * (q11EdgeS003G032082E0LogY ^ 2)) = q11EdgeS003G032082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082E0LogY ^ 2) 4 q11EdgeS003G032082E0LogP4 q11EdgeS003G032082E0LogP5 q11EdgeS003G032082E0LogP4_exact hBridge19
theorem q11EdgeS003G032082E0LogP6_exact : (q11EdgeS003G032082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G032082E0LogP6 := by
  have hBridge1 : q11EdgeS003G032082E0LogP6 = N3.frac (612973037315022220006735030071192480834790119730627650232866111157774352243242243873391448308679946414921944023548657893321576108995281) (412111047172487187004496229742680503524367714744464573286754625221907691850279827810953351107709060048805664478248254738213553047052031494140625) := rfl
  have hBridge2 : q11EdgeS003G032082E0LogP5 = N3.frac (21031381907673885763384975270763582259995173455652382573218020111253648682536050377349313629765583752055603913401) (477725635791835164342654764389846515643974003802875014625246039657039554850862181651305300329492572568936526754384765625) := rfl
  have hBridge3 : q11EdgeS003G032082E0LogY = N3.frac (-170720935141) (928790692635) := rfl
  have hInt4 : (928790692635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (928790692635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (862652150725403043243225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-170720935141 : Int) * (-170720935141 : Int) * (862652150725403043243225 : Int) = (29145637695417528689881 : Int) * 928790692635 * 928790692635 := rfl
  have hBridge8 : (q11EdgeS003G032082E0LogY * q11EdgeS003G032082E0LogY) = N3.frac (29145637695417528689881) (862652150725403043243225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082E0LogY ^ 2) = (q11EdgeS003G032082E0LogY * q11EdgeS003G032082E0LogY) := pow_two q11EdgeS003G032082E0LogY
  have hBridge10 : (q11EdgeS003G032082E0LogY ^ 2) = N3.frac (29145637695417528689881) (862652150725403043243225) := hBridge9.trans hBridge8
  have hInt11 : (477725635791835164342654764389846515643974003802875014625246039657039554850862181651305300329492572568936526754384765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (862652150725403043243225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (412111047172487187004496229742680503524367714744464573286754625221907691850279827810953351107709060048805664478248254738213553047052031494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21031381907673885763384975270763582259995173455652382573218020111253648682536050377349313629765583752055603913401 : Int) * (29145637695417528689881 : Int) * (412111047172487187004496229742680503524367714744464573286754625221907691850279827810953351107709060048805664478248254738213553047052031494140625 : Int) = (612973037315022220006735030071192480834790119730627650232866111157774352243242243873391448308679946414921944023548657893321576108995281 : Int) * 477725635791835164342654764389846515643974003802875014625246039657039554850862181651305300329492572568936526754384765625 * 862652150725403043243225 := rfl
  have hBridge15 : (q11EdgeS003G032082E0LogP5 * (q11EdgeS003G032082E0LogY ^ 2)) = N3.frac (612973037315022220006735030071192480834790119730627650232866111157774352243242243873391448308679946414921944023548657893321576108995281) (412111047172487187004496229742680503524367714744464573286754625221907691850279827810953351107709060048805664478248254738213553047052031494140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (412111047172487187004496229742680503524367714744464573286754625221907691850279827810953351107709060048805664478248254738213553047052031494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (412111047172487187004496229742680503524367714744464573286754625221907691850279827810953351107709060048805664478248254738213553047052031494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (612973037315022220006735030071192480834790119730627650232866111157774352243242243873391448308679946414921944023548657893321576108995281 : Int) * 412111047172487187004496229742680503524367714744464573286754625221907691850279827810953351107709060048805664478248254738213553047052031494140625 = (612973037315022220006735030071192480834790119730627650232866111157774352243242243873391448308679946414921944023548657893321576108995281 : Int) * 412111047172487187004496229742680503524367714744464573286754625221907691850279827810953351107709060048805664478248254738213553047052031494140625 := rfl
  have hBridge19 : (q11EdgeS003G032082E0LogP5 * (q11EdgeS003G032082E0LogY ^ 2)) = q11EdgeS003G032082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082E0LogY ^ 2) 5 q11EdgeS003G032082E0LogP5 q11EdgeS003G032082E0LogP6 q11EdgeS003G032082E0LogP5_exact hBridge19
def q11EdgeS003G032082E0LogPositive : QI := ⟨((1877521179773 : Rat) / 1099511627776), ((1877521181019 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G032082E0LogPositive_exact : logPos q11EdgeS003G032082E0LogArgument q11EdgeS003G032082E0LogK = q11EdgeS003G032082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G032082E0LogArgument q11EdgeS003G032082E0LogK q11EdgeS003G032082E0LogDown q11EdgeS003G032082E0LogUp q11EdgeS003G032082E0LogY q11EdgeS003G032082E0LogH0 q11EdgeS003G032082E0LogP6 q11EdgeS003G032082E0LogPositive
    q11EdgeS003G032082E0LogDown_exact q11EdgeS003G032082E0LogUp_exact q11EdgeS003G032082E0LogY_exact q11EdgeS003G032082E0LogH0_exact q11EdgeS003G032082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082E0LogDown = N3.frac (379034878747) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G032082E0LogUp = N3.frac (758069757495) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G032082E0LogY = N3.frac (-170720935141) (928790692635) := rfl
  have hBridge7 : q11EdgeS003G032082E0LogH0 = N3.frac (12402584118375975027396077552594972181471718112516827770724401752772967347798944598366845338906174283130304787428619620244) (12261624651990435884794805619339393901528666097607125375381315017864015241172129329050169375123642695936037520029208984375) := rfl
  have hBridge8 : q11EdgeS003G032082E0LogP6 = N3.frac (612973037315022220006735030071192480834790119730627650232866111157774352243242243873391448308679946414921944023548657893321576108995281) (412111047172487187004496229742680503524367714744464573286754625221907691850279827810953351107709060048805664478248254738213553047052031494140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (379034878747 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 379034878746 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G032082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (928790692635 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 928790692634 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-170720935141 : Int) * 1 < (0 : Int) * 928790692635 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 170720935140 rfl
  have hBridge16 : q11EdgeS003G032082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G032082E0LogY) = N3.frac (170720935141) (928790692635) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-170720935141) (928790692635))
  have hInt18 : (928790692635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12261624651990435884794805619339393901528666097607125375381315017864015241172129329050169375123642695936037520029208984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11388482853352587776834126576036425812941904770104164493511695952679046114090458568786304640585153238322690987885276698028821142578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-170720935141 : Int) * (12402584118375975027396077552594972181471718112516827770724401752772967347798944598366845338906174283130304787428619620244 : Int) * (11388482853352587776834126576036425812941904770104164493511695952679046114090458568786304640585153238322690987885276698028821142578125 : Int) = (-2117380758854061498904721453974372262035732469812820294116908210221180475481694409886038497628179143674730934066163162354835974594404 : Int) * 928790692635 * 12261624651990435884794805619339393901528666097607125375381315017864015241172129329050169375123642695936037520029208984375 := rfl
  have hBridge22 : (q11EdgeS003G032082E0LogY * q11EdgeS003G032082E0LogH0) = N3.frac (-2117380758854061498904721453974372262035732469812820294116908210221180475481694409886038497628179143674730934066163162354835974594404) (11388482853352587776834126576036425812941904770104164493511695952679046114090458568786304640585153238322690987885276698028821142578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (11388482853352587776834126576036425812941904770104164493511695952679046114090458568786304640585153238322690987885276698028821142578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11388482853352587776834126576036425812941904770104164493511695952679046114090458568786304640585153238322690987885276698028821142578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2117380758854061498904721453974372262035732469812820294116908210221180475481694409886038497628179143674730934066163162354835974594404 : Int) * (11388482853352587776834126576036425812941904770104164493511695952679046114090458568786304640585153238322690987885276698028821142578125 : Int) = (-4234761517708122997809442907948744524071464939625640588233816420442360950963388819772076995256358287349461868132326324709671949188808 : Int) * 1 * 11388482853352587776834126576036425812941904770104164493511695952679046114090458568786304640585153238322690987885276698028821142578125 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G032082E0LogY * q11EdgeS003G032082E0LogH0)) = N3.frac (-4234761517708122997809442907948744524071464939625640588233816420442360950963388819772076995256358287349461868132326324709671949188808) (11388482853352587776834126576036425812941904770104164493511695952679046114090458568786304640585153238322690987885276698028821142578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (928790692635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (412111047172487187004496229742680503524367714744464573286754625221907691850279827810953351107709060048805664478248254738213553047052031494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (382764904945869532733568824081950312689908048377943353055224546831145485689655545991103898815003442370795020015263612409785286537115771076326705037841796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (170720935141 : Int) * (612973037315022220006735030071192480834790119730627650232866111157774352243242243873391448308679946414921944023548657893321576108995281 : Int) * (382764904945869532733568824081950312689908048377943353055224546831145485689655545991103898815003442370795020015263612409785286537115771076326705037841796875 : Int) = (104647330146639681206743643651956736133123089566880107466626368909503291607231846971860566062410203279229244680221883000863350491959678514276069621 : Int) * 928790692635 * 412111047172487187004496229742680503524367714744464573286754625221907691850279827810953351107709060048805664478248254738213553047052031494140625 := rfl
  have hBridge32 : ((-q11EdgeS003G032082E0LogY) * q11EdgeS003G032082E0LogP6) = N3.frac (104647330146639681206743643651956736133123089566880107466626368909503291607231846971860566062410203279229244680221883000863350491959678514276069621) (382764904945869532733568824081950312689908048377943353055224546831145485689655545991103898815003442370795020015263612409785286537115771076326705037841796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (928790692635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (928790692635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (862652150725403043243225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-170720935141 : Int) * (-170720935141 : Int) * (862652150725403043243225 : Int) = (29145637695417528689881 : Int) * 928790692635 * 928790692635 := rfl
  have hBridge37 : (q11EdgeS003G032082E0LogY * q11EdgeS003G032082E0LogY) = N3.frac (29145637695417528689881) (862652150725403043243225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G032082E0LogY ^ 2) = (q11EdgeS003G032082E0LogY * q11EdgeS003G032082E0LogY) := pow_two q11EdgeS003G032082E0LogY
  have hBridge39 : (q11EdgeS003G032082E0LogY ^ 2) = N3.frac (29145637695417528689881) (862652150725403043243225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (862652150725403043243225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (862652150725403043243225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 862652150725403043243225 - (29145637695417528689881 : Int) * 1) * (862652150725403043243225 : Int) = (833506513029985514553344 : Int) * 1 * 862652150725403043243225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G032082E0LogY ^ 2)) = N3.frac (833506513029985514553344) (862652150725403043243225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (382764904945869532733568824081950312689908048377943353055224546831145485689655545991103898815003442370795020015263612409785286537115771076326705037841796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (862652150725403043243225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (369832777862325791522148609565588579840379710259291675278149170541067846767750975905453865925943445285974967652542999165798529904180896238823014400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (833506513029985514553344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (104647330146639681206743643651956736133123089566880107466626368909503291607231846971860566062410203279229244680221883000863350491959678514276069621 : Int) * 862652150725403043243225 * (369832777862325791522148609565588579840379710259291675278149170541067846767750975905453865925943445285974967652542999165798529904180896238823014400000000000 : Int) = (104647330146639681206743643651956736133123089566880107466626368909503291607231846971860566062410203279229244680221883000863350491959678514276069621 : Int) * 382764904945869532733568824081950312689908048377943353055224546831145485689655545991103898815003442370795020015263612409785286537115771076326705037841796875 * (833506513029985514553344 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G032082E0LogY) * q11EdgeS003G032082E0LogP6) / ((1 : Rat) - (q11EdgeS003G032082E0LogY ^ 2))) = N3.frac (104647330146639681206743643651956736133123089566880107466626368909503291607231846971860566062410203279229244680221883000863350491959678514276069621) (369832777862325791522148609565588579840379710259291675278149170541067846767750975905453865925943445285974967652542999165798529904180896238823014400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (369832777862325791522148609565588579840379710259291675278149170541067846767750975905453865925943445285974967652542999165798529904180896238823014400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (184916388931162895761074304782794289920189855129645837639074585270533923383875487952726932962971722642987483826271499582899264952090448119411507200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (104647330146639681206743643651956736133123089566880107466626368909503291607231846971860566062410203279229244680221883000863350491959678514276069621 : Int) * (184916388931162895761074304782794289920189855129645837639074585270533923383875487952726932962971722642987483826271499582899264952090448119411507200000000000 : Int) = (104647330146639681206743643651956736133123089566880107466626368909503291607231846971860566062410203279229244680221883000863350491959678514276069621 : Int) * 1 * 369832777862325791522148609565588579840379710259291675278149170541067846767750975905453865925943445285974967652542999165798529904180896238823014400000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G032082E0LogY) * q11EdgeS003G032082E0LogP6) / ((1 : Rat) - (q11EdgeS003G032082E0LogY ^ 2)))) = N3.frac (104647330146639681206743643651956736133123089566880107466626368909503291607231846971860566062410203279229244680221883000863350491959678514276069621) (184916388931162895761074304782794289920189855129645837639074585270533923383875487952726932962971722642987483826271499582899264952090448119411507200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS003G032082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS003G032082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G032082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G032082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((758069757495 : Int) * 549755813888 - (379034878747 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G032082E0LogUp - q11EdgeS003G032082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (758069757494 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (379034878747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (758069757494 : Int) = (1 : Int) * 1099511627776 * (379034878747 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G032082E0LogUp - q11EdgeS003G032082E0LogDown) / q11EdgeS003G032082E0LogDown) = N3.frac (1) (758069757494) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (11388482853352587776834126576036425812941904770104164493511695952679046114090458568786304640585153238322690987885276698028821142578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (184916388931162895761074304782794289920189855129645837639074585270533923383875487952726932962971722642987483826271499582899264952090448119411507200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (58116579378365481524909067217449633974916811612174406115137726799310661634932296213714178931219684259224637773971042726054054699228426551815045120000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-4234761517708122997809442907948744524071464939625640588233816420442360950963388819772076995256358287349461868132326324709671949188808 : Int) * 184916388931162895761074304782794289920189855129645837639074585270533923383875487952726932962971722642987483826271499582899264952090448119411507200000000000 - (104647330146639681206743643651956736133123089566880107466626368909503291607231846971860566062410203279229244680221883000863350491959678514276069621 : Int) * 11388482853352587776834126576036425812941904770104164493511695952679046114090458568786304640585153238322690987885276698028821142578125) * (58116579378365481524909067217449633974916811612174406115137726799310661634932296213714178931219684259224637773971042726054054699228426551815045120000000000 : Int) = (-21610416192920590626485329056789790021645693425271837645297982649437989393573169727616742546725050875567286002110265283465528881276895420092190834971930701 : Int) * 11388482853352587776834126576036425812941904770104164493511695952679046114090458568786304640585153238322690987885276698028821142578125 * 184916388931162895761074304782794289920189855129645837639074585270533923383875487952726932962971722642987483826271499582899264952090448119411507200000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G032082E0LogY * q11EdgeS003G032082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G032082E0LogY) * q11EdgeS003G032082E0LogP6) / ((1 : Rat) - (q11EdgeS003G032082E0LogY ^ 2))))) = N3.frac (-21610416192920590626485329056789790021645693425271837645297982649437989393573169727616742546725050875567286002110265283465528881276895420092190834971930701) (58116579378365481524909067217449633974916811612174406115137726799310661634932296213714178931219684259224637773971042726054054699228426551815045120000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G032082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (58116579378365481524909067217449633974916811612174406115137726799310661634932296213714178931219684259224637773971042726054054699228426551815045120000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2837723602459252027583450547727032908931484942000703423590709316372590900143178526060262643125961145469953016307179820608108139610763015225344000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-21610416192920590626485329056789790021645693425271837645297982649437989393573169727616742546725050875567286002110265283465528881276895420092190834971930701 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 58116579378365481524909067217449633974916811612174406115137726799310661634932296213714178931219684259224637773971042726054054699228426551815045120000000000) * (2837723602459252027583450547727032908931484942000703423590709316372590900143178526060262643125961145469953016307179820608108139610763015225344000000000000000000000 : Int) = (4845684239589174171159308263787080353085092882740847716816001884138031145293917313535288374392061224613001922252734590955761603019838631771078560287341580421027719 : Int) * 58116579378365481524909067217449633974916811612174406115137726799310661634932296213714178931219684259224637773971042726054054699228426551815045120000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G032082E0LogY * q11EdgeS003G032082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G032082E0LogY) * q11EdgeS003G032082E0LogP6) / ((1 : Rat) - (q11EdgeS003G032082E0LogY ^ 2))))) + ((q11EdgeS003G032082E0LogK : Rat) * L2.lo)) = N3.frac (4845684239589174171159308263787080353085092882740847716816001884138031145293917313535288374392061224613001922252734590955761603019838631771078560287341580421027719) (2837723602459252027583450547727032908931484942000703423590709316372590900143178526060262643125961145469953016307179820608108139610763015225344000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (11388482853352587776834126576036425812941904770104164493511695952679046114090458568786304640585153238322690987885276698028821142578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (184916388931162895761074304782794289920189855129645837639074585270533923383875487952726932962971722642987483826271499582899264952090448119411507200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2034080278242791853371817352610737189122088406426104214029820437975873157222630367479996262592688949072862322088986495411891914472994929313526579200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-4234761517708122997809442907948744524071464939625640588233816420442360950963388819772076995256358287349461868132326324709671949188808 : Int) * 184916388931162895761074304782794289920189855129645837639074585270533923383875487952726932962971722642987483826271499582899264952090448119411507200000000000 + (104647330146639681206743643651956736133123089566880107466626368909503291607231846971860566062410203279229244680221883000863350491959678514276069621 : Int) * 11388482853352587776834126576036425812941904770104164493511695952679046114090458568786304640585153238322690987885276698028821142578125) * (2034080278242791853371817352610737189122088406426104214029820437975873157222630367479996262592688949072862322088986495411891914472994929313526579200000000000 : Int) = (-756364564449979408700913530439282490414551074955806347114067028464549512765988525107485355754444327271830537930815901956412084825697628880113751909944042873 : Int) * 11388482853352587776834126576036425812941904770104164493511695952679046114090458568786304640585153238322690987885276698028821142578125 * 184916388931162895761074304782794289920189855129645837639074585270533923383875487952726932962971722642987483826271499582899264952090448119411507200000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G032082E0LogY * q11EdgeS003G032082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G032082E0LogY) * q11EdgeS003G032082E0LogP6) / ((1 : Rat) - (q11EdgeS003G032082E0LogY ^ 2))))) = N3.frac (-756364564449979408700913530439282490414551074955806347114067028464549512765988525107485355754444327271830537930815901956412084825697628880113751909944042873) (2034080278242791853371817352610737189122088406426104214029820437975873157222630367479996262592688949072862322088986495411891914472994929313526579200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2034080278242791853371817352610737189122088406426104214029820437975873157222630367479996262592688949072862322088986495411891914472994929313526579200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (758069757494 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2034080278242791853371817352610737189122088406426104214029820437975873157222630367479996262592688949072862322088986495411891914472994929313526579200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-756364564449979408700913530439282490414551074955806347114067028464549512765988525107485355754444327271830537930815901956412084825697628880113751909944042873 : Int) * 758069757494 + (1 : Int) * 2034080278242791853371817352610737189122088406426104214029820437975873157222630367479996262592688949072862322088986495411891914472994929313526579200000000000) * (2034080278242791853371817352610737189122088406426104214029820437975873157222630367479996262592688949072862322088986495411891914472994929313526579200000000000 : Int) = (-756364564447296172418058794249560602228358568102979886156688626543834332607254697451558805573585073611816479830057349178116430666084664977605515109944042873 : Int) * 2034080278242791853371817352610737189122088406426104214029820437975873157222630367479996262592688949072862322088986495411891914472994929313526579200000000000 * 758069757494 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G032082E0LogY * q11EdgeS003G032082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G032082E0LogY) * q11EdgeS003G032082E0LogP6) / ((1 : Rat) - (q11EdgeS003G032082E0LogY ^ 2))))) + ((q11EdgeS003G032082E0LogUp - q11EdgeS003G032082E0LogDown) / q11EdgeS003G032082E0LogDown)) = N3.frac (-756364564447296172418058794249560602228358568102979886156688626543834332607254697451558805573585073611816479830057349178116430666084664977605515109944042873) (2034080278242791853371817352610737189122088406426104214029820437975873157222630367479996262592688949072862322088986495411891914472994929313526579200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G032082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2034080278242791853371817352610737189122088406426104214029820437975873157222630367479996262592688949072862322088986495411891914472994929313526579200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (19864065217214764193084153834089230362520394594004923965134965214608136301002249682421838501881728018289671114150258744256756977275341106577408000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-756364564447296172418058794249560602228358568102979886156688626543834332607254697451558805573585073611816479830057349178116430666084664977605515109944042873 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 2034080278242791853371817352610737189122088406426104214029820437975873157222630367479996262592688949072862322088986495411891914472994929313526579200000000000) * (19864065217214764193084153834089230362520394594004923965134965214608136301002249682421838501881728018289671114150258744256756977275341106577408000000000000000000000 : Int) = (33919789699633247513691622334525289269343268869023498890720870917538225915591558932334467869118057460332795868186915599487163908100527006497714373744716418903645007 : Int) * 2034080278242791853371817352610737189122088406426104214029820437975873157222630367479996262592688949072862322088986495411891914472994929313526579200000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G032082E0LogY * q11EdgeS003G032082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G032082E0LogY) * q11EdgeS003G032082E0LogP6) / ((1 : Rat) - (q11EdgeS003G032082E0LogY ^ 2))))) + ((q11EdgeS003G032082E0LogUp - q11EdgeS003G032082E0LogDown) / q11EdgeS003G032082E0LogDown)) + ((q11EdgeS003G032082E0LogK : Rat) * L2.hi)) = N3.frac (33919789699633247513691622334525289269343268869023498890720870917538225915591558932334467869118057460332795868186915599487163908100527006497714373744716418903645007) (19864065217214764193084153834089230362520394594004923965134965214608136301002249682421838501881728018289671114150258744256756977275341106577408000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2837723602459252027583450547727032908931484942000703423590709316372590900143178526060262643125961145469953016307179820608108139610763015225344000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1877521179773 : Int) * 2837723602459252027583450547727032908931484942000703423590709316372590900143178526060262643125961145469953016307179820608108139610763015225344000000000000000000000 ≤ (4845684239589174171159308263787080353085092882740847716816001884138031145293917313535288374392061224613001922252734590955761603019838631771078560287341580421027719 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 219163451324251552039242557261621812596598626586603955120407552396006489910334329290312998789037489985042410477275170577921884864629290942579376452598736506322944 rfl
  have hInt115 : (4845684239589174171159308263787080353085092882740847716816001884138031145293917313535288374392061224613001922252734590955761603019838631771078560287341580421027719 : Int) * 1099511627776 < ((1877521179773 : Int)+1) * 2837723602459252027583450547727032908931484942000703423590709316372590900143178526060262643125961145469953016307179820608108139610763015225344000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2618560151135000475544207990465411096334886315414099468470301763976584410232844196769949644336923655484910605829904650030186254746133724282764623547401263493677055 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G032082E0LogY * q11EdgeS003G032082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G032082E0LogY) * q11EdgeS003G032082E0LogP6) / ((1 : Rat) - (q11EdgeS003G032082E0LogY ^ 2))))) + ((q11EdgeS003G032082E0LogK : Rat) * L2.lo))) = N3.frac (1877521179773) 1099511627776 := root129_rdn_cert (1877521179773 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (19864065217214764193084153834089230362520394594004923965134965214608136301002249682421838501881728018289671114150258744256756977275341106577408000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1877521181019 : Int)-1) * 19864065217214764193084153834089230362520394594004923965134965214608136301002249682421838501881728018289671114150258744256756977275341106577408000000000000000000000 < (33919789699633247513691622334525289269343268869023498890720870917538225915591558932334467869118057460332795868186915599487163908100527006497714373744716418903645007 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19711311642442225487733390138927707441346343403943779101417549225641178840937747916919675471728921037129015589630474812717898967732383902324242428260218946224914431 rfl
  have hInt119 : (33919789699633247513691622334525289269343268869023498890720870917538225915591558932334467869118057460332795868186915599487163908100527006497714373744716418903645007 : Int) * 1099511627776 ≤ (1877521181019 : Int) * 19864065217214764193084153834089230362520394594004923965134965214608136301002249682421838501881728018289671114150258744256756977275341106577408000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 152753574772538705350763695161522921174051190061144863717415988966957460064501765502163030152806981160655524519783931538858009542957204253165571739781053775085568 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G032082E0LogY * q11EdgeS003G032082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G032082E0LogY) * q11EdgeS003G032082E0LogP6) / ((1 : Rat) - (q11EdgeS003G032082E0LogY ^ 2))))) + ((q11EdgeS003G032082E0LogUp - q11EdgeS003G032082E0LogDown) / q11EdgeS003G032082E0LogDown)) + ((q11EdgeS003G032082E0LogK : Rat) * L2.hi))) = N3.frac (1877521181019) 1099511627776 := root129_rup_cert (1877521181019 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G032082E0LogPositive.lo = N3.frac (1877521179773) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G032082E0LogPositive.hi = N3.frac (1877521181019) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1877521179773 : Int) * 1099511627776 = (1877521179773 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G032082E0LogY * q11EdgeS003G032082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G032082E0LogY) * q11EdgeS003G032082E0LogP6) / ((1 : Rat) - (q11EdgeS003G032082E0LogY ^ 2))))) + ((q11EdgeS003G032082E0LogK : Rat) * L2.lo))) = q11EdgeS003G032082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1877521181019 : Int) * 1099511627776 = (1877521181019 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G032082E0LogY * q11EdgeS003G032082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G032082E0LogY) * q11EdgeS003G032082E0LogP6) / ((1 : Rat) - (q11EdgeS003G032082E0LogY ^ 2))))) + ((q11EdgeS003G032082E0LogUp - q11EdgeS003G032082E0LogDown) / q11EdgeS003G032082E0LogDown)) + ((q11EdgeS003G032082E0LogK : Rat) * L2.hi))) = q11EdgeS003G032082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G032082E0LogValue : QI := ⟨((1877521179773 : Rat) / 1099511627776), ((1877521181019 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G032082E0LogValue_exact : logI q11EdgeS003G032082E0LogArgument = q11EdgeS003G032082E0LogValue := by
  refine q11LogI082_exact q11EdgeS003G032082E0LogArgument q11EdgeS003G032082E0LogK q11EdgeS003G032082E0LogPositive q11EdgeS003G032082E0LogValue q11EdgeS003G032082E0LogK_exact q11EdgeS003G032082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082E0LogArgument = N3.frac (9336674643605233223542432056193067747739761) (1692750276922759972597369339463394025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1692750276922759972597369339463394025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1692750276922759972597369339463394024999999 rfl
  have hInt7 : (0 : Int) * 1692750276922759972597369339463394025000000 < (9336674643605233223542432056193067747739761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9336674643605233223542432056193067747739760 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G032082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G032082E0LogPositive.lo = N3.frac (1877521179773) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G032082E0LogPositive.hi = N3.frac (1877521181019) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G032082E0LogValue.lo = N3.frac (1877521179773) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G032082E0LogValue.hi = N3.frac (1877521181019) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1877521179773 : Int) * 1099511627776 = (1877521179773 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G032082E0LogPositive.lo = q11EdgeS003G032082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1877521181019 : Int) * 1099511627776 = (1877521181019 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G032082E0LogPositive.hi = q11EdgeS003G032082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G032082E0AtanMagnitude : Rat := ((3000331183205432998681 : Rat) / 578521766825000000000)
def q11EdgeS003G032082E0AtanReduced : Rat := ((578521766825000000000 : Rat) / 3000331183205432998681)
def q11EdgeS003G032082E0AtanRatio : Rat := ((-686244115905432998681 : Rat) / 12579846499646731994724)
def q11EdgeS003G032082E0AtanDown : Rat := ((-14994884575 : Rat) / 274877906944)
def q11EdgeS003G032082E0AtanUp : Rat := ((-59979538299 : Rat) / 1099511627776)
def q11EdgeS003G032082E0AtanIndex : Nat := 1
theorem q11EdgeS003G032082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G032082E0AtanArgument = q11EdgeS003G032082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS003G032082E0AtanArgument = N3.frac (3000331183205432998681) (578521766825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (578521766825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 578521766824999999999 rfl
  have hInt5 : (0 : Int) * 578521766825000000000 ≤ (3000331183205432998681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3000331183205432998681 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G032082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G032082E0AtanMagnitude = N3.frac (3000331183205432998681) (578521766825000000000) := rfl
  have hInt8 : (578521766825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (578521766825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3000331183205432998681 : Int) * 578521766825000000000 = (3000331183205432998681 : Int) * 578521766825000000000 := rfl
  have hBridge11 : q11EdgeS003G032082E0AtanArgument = q11EdgeS003G032082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G032082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS003G032082E0AtanMagnitude = q11EdgeS003G032082E0AtanReduced := by
  have hBridge1 : q11EdgeS003G032082E0AtanMagnitude = N3.frac (3000331183205432998681) (578521766825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (578521766825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 578521766824999999999 rfl
  have hInt5 : (1 : Int) * 578521766825000000000 < (3000331183205432998681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2421809416380432998680 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G032082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (578521766825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3000331183205432998681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3000331183205432998681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 578521766825000000000 * (3000331183205432998681 : Int) = (578521766825000000000 : Int) * 1 * (3000331183205432998681 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G032082E0AtanMagnitude) = N3.frac (578521766825000000000) (3000331183205432998681) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G032082E0AtanReduced = N3.frac (578521766825000000000) (3000331183205432998681) := rfl
  have hInt14 : (3000331183205432998681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3000331183205432998681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (578521766825000000000 : Int) * 3000331183205432998681 = (578521766825000000000 : Int) * 3000331183205432998681 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G032082E0AtanMagnitude) = q11EdgeS003G032082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G032082E0AtanIndex_exact : atIdx q11EdgeS003G032082E0AtanReduced = q11EdgeS003G032082E0AtanIndex := by
  have hBridge1 : q11EdgeS003G032082E0AtanReduced = N3.frac (578521766825000000000) (3000331183205432998681) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (3000331183205432998681 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3000331183205432998680 rfl
  have hInt12 : (1 : Int) * 3000331183205432998681 ≤ (578521766825000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1627842951394567001319 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G032082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (3000331183205432998681 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3000331183205432998680 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (578521766825000000000 : Int) * 8 < (3 : Int) * 3000331183205432998681 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4372819415016298996042 rfl
  have hBridge25 : q11EdgeS003G032082E0AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G032082E0AtanIndex]
theorem q11EdgeS003G032082E0AtanRatio_exact : (q11EdgeS003G032082E0AtanReduced - (q11EdgeS003G032082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS003G032082E0AtanReduced * ((q11EdgeS003G032082E0AtanIndex : Rat) / 4)) = q11EdgeS003G032082E0AtanRatio := by
  have hBridge1 : q11EdgeS003G032082E0AtanReduced = N3.frac (578521766825000000000) (3000331183205432998681) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G032082E0AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G032082E0AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G032082E0AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G032082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3000331183205432998681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12001324732821731994724 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((578521766825000000000 : Int) * 4 - (1 : Int) * 3000331183205432998681) * (12001324732821731994724 : Int) = (-686244115905432998681 : Int) * 3000331183205432998681 * 4 := rfl
  have hBridge16 : (q11EdgeS003G032082E0AtanReduced - ((q11EdgeS003G032082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (-686244115905432998681) (12001324732821731994724) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3000331183205432998681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3000331183205432998681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (578521766825000000000 : Int) * (1 : Int) * (3000331183205432998681 : Int) = (144630441706250000000 : Int) * 3000331183205432998681 * 4 := rfl
  have hBridge22 : (q11EdgeS003G032082E0AtanReduced * ((q11EdgeS003G032082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (144630441706250000000) (3000331183205432998681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3000331183205432998681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3000331183205432998681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 3000331183205432998681 + (144630441706250000000 : Int) * 1) * (3000331183205432998681 : Int) = (3144961624911682998681 : Int) * 1 * 3000331183205432998681 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G032082E0AtanReduced * ((q11EdgeS003G032082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (3144961624911682998681) (3000331183205432998681) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (12001324732821731994724 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3000331183205432998681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12579846499646731994724 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3144961624911682998681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-686244115905432998681 : Int) * 3000331183205432998681 * (12579846499646731994724 : Int) = (-686244115905432998681 : Int) * 12001324732821731994724 * (3144961624911682998681 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G032082E0AtanReduced - ((q11EdgeS003G032082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G032082E0AtanReduced * ((q11EdgeS003G032082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-686244115905432998681) (12579846499646731994724) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G032082E0AtanRatio = N3.frac (-686244115905432998681) (12579846499646731994724) := rfl
  have hInt35 : (12579846499646731994724 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (12579846499646731994724 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-686244115905432998681 : Int) * 12579846499646731994724 = (-686244115905432998681 : Int) * 12579846499646731994724 := rfl
  have hBridge38 : ((q11EdgeS003G032082E0AtanReduced - ((q11EdgeS003G032082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G032082E0AtanReduced * ((q11EdgeS003G032082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G032082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G032082E0AtanDown_exact : rdn q11EdgeS003G032082E0AtanRatio = q11EdgeS003G032082E0AtanDown := by
  have hBridge1 : q11EdgeS003G032082E0AtanRatio = N3.frac (-686244115905432998681) (12579846499646731994724) := rfl
  have hInt2 : 0 < (12579846499646731994724 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-59979538300 : Int) * 12579846499646731994724 ≤ (-686244115905432998681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2797449685532384965744 rfl
  have hInt4 : (-686244115905432998681 : Int) * 1099511627776 < ((-59979538300 : Int)+1) * 12579846499646731994724 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9782396814114347028979 rfl
  have hBridge5 : (rdn q11EdgeS003G032082E0AtanRatio) = N3.frac (-59979538300) 1099511627776 := root129_rdn_cert (-59979538300 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G032082E0AtanDown = N3.frac (-14994884575) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-59979538300 : Int) * 274877906944 = (-14994884575 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G032082E0AtanRatio) = q11EdgeS003G032082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G032082E0AtanUp_exact : rup q11EdgeS003G032082E0AtanRatio = q11EdgeS003G032082E0AtanUp := by
  have hBridge1 : q11EdgeS003G032082E0AtanRatio = N3.frac (-686244115905432998681) (12579846499646731994724) := rfl
  have hInt2 : 0 < (12579846499646731994724 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-59979538299 : Int)-1) * 12579846499646731994724 < (-686244115905432998681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2797449685532384965743 rfl
  have hInt4 : (-686244115905432998681 : Int) * 1099511627776 ≤ (-59979538299 : Int) * 12579846499646731994724 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9782396814114347028980 rfl
  have hBridge5 : (rup q11EdgeS003G032082E0AtanRatio) = N3.frac (-59979538299) 1099511627776 := root129_rup_cert (-59979538299 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G032082E0AtanUp = N3.frac (-59979538299) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-59979538299 : Int) * 1099511627776 = (-59979538299 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G032082E0AtanRatio) = q11EdgeS003G032082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G032082E0AtanH0 : Rat := ((154991778692605886933608068454186140372183376394862270161889332674222804421116417964653006343501842843310658679564963 : Rat) / (63 * 2 ^ 380))
def q11EdgeS003G032082E0AtanH1 : Rat := ((683224610429463677808127546695069513696970642699521645347292189925244080776055924468701522461 : Rat) / (63 * 2 ^ 304))
def q11EdgeS003G032082E0AtanH2 : Rat := ((27117995498532459388108441306378812514951734498556030528543363994269103 : Rat) / (315 * 2 ^ 228))
def q11EdgeS003G032082E0AtanH3 : Rat := ((51262284003297674696472514370349106201424626589 : Rat) / (63 * 2 ^ 152))
def q11EdgeS003G032082E0AtanH4 : Rat := ((75373898355845400112261 : Rat) / (9 * 2 ^ 76))
def q11EdgeS003G032082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G032082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G032082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G032082E0AtanP1 : Rat := ((224846563417572930625 : Rat) / (1 * 2 ^ 76))
def q11EdgeS003G032082E0AtanP2 : Rat := ((50555977080692645680104536140751062890625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS003G032082E0AtanP3 : Rat := ((11367337706811322550743462593483158142203524991696965087890625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS003G032082E0AtanP4 : Rat := ((2555906818583520084656331640309852254380753212887922563531530454840673980712890625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS003G032082E0AtanP5 : Rat := ((574686864574046520116785898590315033441412442191590806320708109422676178786081198402638339996337890625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS003G032082E0AtanP6 : Rat := ((129216366540694497282246765625148185286563554248340853028890864856061511938853938505834701856403767657957136631011962890625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS003G032082E0AtanH6_exact : hsum (-q11EdgeS003G032082E0AtanDown ^ 2) 6 0 = q11EdgeS003G032082E0AtanH6 := by
  have hBridge1 : q11EdgeS003G032082E0AtanDown = N3.frac (-14994884575) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14994884575 : Int) * (-14994884575 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (224846563417572930625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G032082E0AtanDown * q11EdgeS003G032082E0AtanDown) = N3.frac (224846563417572930625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082E0AtanDown ^ 2) = (q11EdgeS003G032082E0AtanDown * q11EdgeS003G032082E0AtanDown) := pow_two q11EdgeS003G032082E0AtanDown
  have hBridge8 : (q11EdgeS003G032082E0AtanDown ^ 2) = N3.frac (224846563417572930625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082E0AtanDown ^ 2)) = N3.frac (-224846563417572930625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (224846563417572930625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G032082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G032082E0AtanH5_exact : hsum (-q11EdgeS003G032082E0AtanDown ^ 2) 5 1 = q11EdgeS003G032082E0AtanH5 := by
  have hBridge1 : q11EdgeS003G032082E0AtanDown = N3.frac (-14994884575) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14994884575 : Int) * (-14994884575 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (224846563417572930625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G032082E0AtanDown * q11EdgeS003G032082E0AtanDown) = N3.frac (224846563417572930625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082E0AtanDown ^ 2) = (q11EdgeS003G032082E0AtanDown * q11EdgeS003G032082E0AtanDown) := pow_two q11EdgeS003G032082E0AtanDown
  have hBridge8 : (q11EdgeS003G032082E0AtanDown ^ 2) = N3.frac (224846563417572930625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082E0AtanDown ^ 2)) = N3.frac (-224846563417572930625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (224846563417572930625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-224846563417572930625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G032082E0AtanDown ^ 2)) * q11EdgeS003G032082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G032082E0AtanDown ^ 2)) * q11EdgeS003G032082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G032082E0AtanDown ^ 2)) * q11EdgeS003G032082E0AtanH6)) = q11EdgeS003G032082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082E0AtanDown ^ 2) 5 0 q11EdgeS003G032082E0AtanH6 q11EdgeS003G032082E0AtanH5 q11EdgeS003G032082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f8885f65d0d701b3 : q11EdgeS003G032082E0AtanH4 = N3.frac (75373898355845400112261) (((9 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G032082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082E0AtanH4_exact : hsum (-q11EdgeS003G032082E0AtanDown ^ 2) 4 2 = q11EdgeS003G032082E0AtanH4 := by
  have hBridge1 : q11EdgeS003G032082E0AtanDown = N3.frac (-14994884575) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14994884575 : Int) * (-14994884575 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (224846563417572930625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G032082E0AtanDown * q11EdgeS003G032082E0AtanDown) = N3.frac (224846563417572930625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082E0AtanDown ^ 2) = (q11EdgeS003G032082E0AtanDown * q11EdgeS003G032082E0AtanDown) := pow_two q11EdgeS003G032082E0AtanDown
  have hBridge8 : (q11EdgeS003G032082E0AtanDown ^ 2) = N3.frac (224846563417572930625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082E0AtanDown ^ 2)) = N3.frac (-224846563417572930625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (224846563417572930625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082E0AtanH4 = N3.frac (75373898355845400112261) (((9 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_f8885f65d0d701b3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-224846563417572930625 : Int) * (1 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (-20440596674324811875 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G032082E0AtanDown ^ 2)) * q11EdgeS003G032082E0AtanH5) = N3.frac (-20440596674324811875) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 76 : Nat) : Int) + (-20440596674324811875 : Int) * 9) * (((9 * 2 ^ 76 : Nat) : Int) : Int) = (75373898355845400112261 : Int) * 9 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G032082E0AtanDown ^ 2)) * q11EdgeS003G032082E0AtanH5)) = N3.frac (75373898355845400112261) (((9 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (75373898355845400112261 : Int) * ((9 * 2 ^ 76 : Nat) : Int) = (75373898355845400112261 : Int) * ((9 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G032082E0AtanDown ^ 2)) * q11EdgeS003G032082E0AtanH5)) = q11EdgeS003G032082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082E0AtanDown ^ 2) 4 1 q11EdgeS003G032082E0AtanH5 q11EdgeS003G032082E0AtanH4 q11EdgeS003G032082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2e105f1707f54c6b : q11EdgeS003G032082E0AtanH3 = N3.frac (51262284003297674696472514370349106201424626589) (((63 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G032082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082E0AtanH3_exact : hsum (-q11EdgeS003G032082E0AtanDown ^ 2) 3 3 = q11EdgeS003G032082E0AtanH3 := by
  have hBridge1 : q11EdgeS003G032082E0AtanDown = N3.frac (-14994884575) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14994884575 : Int) * (-14994884575 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (224846563417572930625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G032082E0AtanDown * q11EdgeS003G032082E0AtanDown) = N3.frac (224846563417572930625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082E0AtanDown ^ 2) = (q11EdgeS003G032082E0AtanDown * q11EdgeS003G032082E0AtanDown) := pow_two q11EdgeS003G032082E0AtanDown
  have hBridge8 : (q11EdgeS003G032082E0AtanDown ^ 2) = N3.frac (224846563417572930625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082E0AtanDown ^ 2)) = N3.frac (-224846563417572930625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (224846563417572930625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082E0AtanH3 = N3.frac (51262284003297674696472514370349106201424626589) (((63 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_2e105f1707f54c6b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082E0AtanH4 = N3.frac (75373898355845400112261) (((9 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_f8885f65d0d701b3
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-224846563417572930625 : Int) * (75373898355845400112261 : Int) * (((9 * 2 ^ 152 : Nat) : Int) : Int) = (-16947562016697288803682932833245529764893125 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((9 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G032082E0AtanDown ^ 2)) * q11EdgeS003G032082E0AtanH4) = N3.frac (-16947562016697288803682932833245529764893125) (((9 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 152 : Nat) : Int) + (-16947562016697288803682932833245529764893125 : Int) * 7) * (((63 * 2 ^ 152 : Nat) : Int) : Int) = (51262284003297674696472514370349106201424626589 : Int) * 7 * ((9 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G032082E0AtanDown ^ 2)) * q11EdgeS003G032082E0AtanH4)) = N3.frac (51262284003297674696472514370349106201424626589) (((63 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (51262284003297674696472514370349106201424626589 : Int) * ((63 * 2 ^ 152 : Nat) : Int) = (51262284003297674696472514370349106201424626589 : Int) * ((63 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G032082E0AtanDown ^ 2)) * q11EdgeS003G032082E0AtanH4)) = q11EdgeS003G032082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082E0AtanDown ^ 2) 3 2 q11EdgeS003G032082E0AtanH4 q11EdgeS003G032082E0AtanH3 q11EdgeS003G032082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0d8faca898910062 : q11EdgeS003G032082E0AtanH2 = N3.frac (27117995498532459388108441306378812514951734498556030528543363994269103) (((315 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G032082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082E0AtanH2_exact : hsum (-q11EdgeS003G032082E0AtanDown ^ 2) 2 4 = q11EdgeS003G032082E0AtanH2 := by
  have hBridge1 : q11EdgeS003G032082E0AtanDown = N3.frac (-14994884575) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14994884575 : Int) * (-14994884575 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (224846563417572930625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G032082E0AtanDown * q11EdgeS003G032082E0AtanDown) = N3.frac (224846563417572930625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082E0AtanDown ^ 2) = (q11EdgeS003G032082E0AtanDown * q11EdgeS003G032082E0AtanDown) := pow_two q11EdgeS003G032082E0AtanDown
  have hBridge8 : (q11EdgeS003G032082E0AtanDown ^ 2) = N3.frac (224846563417572930625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082E0AtanDown ^ 2)) = N3.frac (-224846563417572930625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (224846563417572930625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082E0AtanH2 = N3.frac (27117995498532459388108441306378812514951734498556030528543363994269103) (((315 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_0d8faca898910062
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082E0AtanH3 = N3.frac (51262284003297674696472514370349106201424626589) (((63 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_2e105f1707f54c6b
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-224846563417572930625 : Int) * (51262284003297674696472514370349106201424626589 : Int) * (((63 * 2 ^ 228 : Nat) : Int) : Int) = (-11526148391077104983181980267395040814901415872973306481815027388125 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((63 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G032082E0AtanDown ^ 2)) * q11EdgeS003G032082E0AtanH3) = N3.frac (-11526148391077104983181980267395040814901415872973306481815027388125) (((63 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 228 : Nat) : Int) + (-11526148391077104983181980267395040814901415872973306481815027388125 : Int) * 5) * (((315 * 2 ^ 228 : Nat) : Int) : Int) = (27117995498532459388108441306378812514951734498556030528543363994269103 : Int) * 5 * ((63 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G032082E0AtanDown ^ 2)) * q11EdgeS003G032082E0AtanH3)) = N3.frac (27117995498532459388108441306378812514951734498556030528543363994269103) (((315 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (27117995498532459388108441306378812514951734498556030528543363994269103 : Int) * ((315 * 2 ^ 228 : Nat) : Int) = (27117995498532459388108441306378812514951734498556030528543363994269103 : Int) * ((315 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G032082E0AtanDown ^ 2)) * q11EdgeS003G032082E0AtanH3)) = q11EdgeS003G032082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082E0AtanDown ^ 2) 2 3 q11EdgeS003G032082E0AtanH3 q11EdgeS003G032082E0AtanH2 q11EdgeS003G032082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d68005049d4d5f96 : q11EdgeS003G032082E0AtanH1 = N3.frac (683224610429463677808127546695069513696970642699521645347292189925244080776055924468701522461) (((63 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G032082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082E0AtanH1_exact : hsum (-q11EdgeS003G032082E0AtanDown ^ 2) 1 5 = q11EdgeS003G032082E0AtanH1 := by
  have hBridge1 : q11EdgeS003G032082E0AtanDown = N3.frac (-14994884575) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14994884575 : Int) * (-14994884575 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (224846563417572930625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G032082E0AtanDown * q11EdgeS003G032082E0AtanDown) = N3.frac (224846563417572930625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082E0AtanDown ^ 2) = (q11EdgeS003G032082E0AtanDown * q11EdgeS003G032082E0AtanDown) := pow_two q11EdgeS003G032082E0AtanDown
  have hBridge8 : (q11EdgeS003G032082E0AtanDown ^ 2) = N3.frac (224846563417572930625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082E0AtanDown ^ 2)) = N3.frac (-224846563417572930625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (224846563417572930625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082E0AtanH1 = N3.frac (683224610429463677808127546695069513696970642699521645347292189925244080776055924468701522461) (((63 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_d68005049d4d5f96
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082E0AtanH2 = N3.frac (27117995498532459388108441306378812514951734498556030528543363994269103) (((315 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_0d8faca898910062
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((63 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-224846563417572930625 : Int) * (27117995498532459388108441306378812514951734498556030528543363994269103 : Int) * (((63 * 2 ^ 304 : Nat) : Int) : Int) = (-1219477618923647178070204610481548416322737572232934866451001057828035944425208808919995875 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((315 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G032082E0AtanDown ^ 2)) * q11EdgeS003G032082E0AtanH2) = N3.frac (-1219477618923647178070204610481548416322737572232934866451001057828035944425208808919995875) (((63 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 304 : Nat) : Int) + (-1219477618923647178070204610481548416322737572232934866451001057828035944425208808919995875 : Int) * 3) * (((63 * 2 ^ 304 : Nat) : Int) : Int) = (683224610429463677808127546695069513696970642699521645347292189925244080776055924468701522461 : Int) * 3 * ((63 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G032082E0AtanDown ^ 2)) * q11EdgeS003G032082E0AtanH2)) = N3.frac (683224610429463677808127546695069513696970642699521645347292189925244080776055924468701522461) (((63 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (683224610429463677808127546695069513696970642699521645347292189925244080776055924468701522461 : Int) * ((63 * 2 ^ 304 : Nat) : Int) = (683224610429463677808127546695069513696970642699521645347292189925244080776055924468701522461 : Int) * ((63 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G032082E0AtanDown ^ 2)) * q11EdgeS003G032082E0AtanH2)) = q11EdgeS003G032082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082E0AtanDown ^ 2) 1 4 q11EdgeS003G032082E0AtanH2 q11EdgeS003G032082E0AtanH1 q11EdgeS003G032082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c3b7b7cb81881ef1 : q11EdgeS003G032082E0AtanH0 = N3.frac (154991778692605886933608068454186140372183376394862270161889332674222804421116417964653006343501842843310658679564963) (((63 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G032082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082E0AtanH0_exact : hsum (-q11EdgeS003G032082E0AtanDown ^ 2) 0 6 = q11EdgeS003G032082E0AtanH0 := by
  have hBridge1 : q11EdgeS003G032082E0AtanDown = N3.frac (-14994884575) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14994884575 : Int) * (-14994884575 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (224846563417572930625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G032082E0AtanDown * q11EdgeS003G032082E0AtanDown) = N3.frac (224846563417572930625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082E0AtanDown ^ 2) = (q11EdgeS003G032082E0AtanDown * q11EdgeS003G032082E0AtanDown) := pow_two q11EdgeS003G032082E0AtanDown
  have hBridge8 : (q11EdgeS003G032082E0AtanDown ^ 2) = N3.frac (224846563417572930625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082E0AtanDown ^ 2)) = N3.frac (-224846563417572930625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (224846563417572930625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082E0AtanH0 = N3.frac (154991778692605886933608068454186140372183376394862270161889332674222804421116417964653006343501842843310658679564963) (((63 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_c3b7b7cb81881ef1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082E0AtanH1 = N3.frac (683224610429463677808127546695069513696970642699521645347292189925244080776055924468701522461) (((63 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_d68005049d4d5f96
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-224846563417572930625 : Int) * (683224610429463677808127546695069513696970642699521645347292189925244080776055924468701522461 : Int) * (((63 * 2 ^ 380 : Nat) : Int) : Int) = (-153620705697374964740651940129338985318096982595426093157072604994725054153848817790667035107512492365439032268125 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((63 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G032082E0AtanDown ^ 2)) * q11EdgeS003G032082E0AtanH1) = N3.frac (-153620705697374964740651940129338985318096982595426093157072604994725054153848817790667035107512492365439032268125) (((63 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 380 : Nat) : Int) + (-153620705697374964740651940129338985318096982595426093157072604994725054153848817790667035107512492365439032268125 : Int) * 1) * (((63 * 2 ^ 380 : Nat) : Int) : Int) = (154991778692605886933608068454186140372183376394862270161889332674222804421116417964653006343501842843310658679564963 : Int) * 1 * ((63 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G032082E0AtanDown ^ 2)) * q11EdgeS003G032082E0AtanH1)) = N3.frac (154991778692605886933608068454186140372183376394862270161889332674222804421116417964653006343501842843310658679564963) (((63 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (154991778692605886933608068454186140372183376394862270161889332674222804421116417964653006343501842843310658679564963 : Int) * ((63 * 2 ^ 380 : Nat) : Int) = (154991778692605886933608068454186140372183376394862270161889332674222804421116417964653006343501842843310658679564963 : Int) * ((63 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G032082E0AtanDown ^ 2)) * q11EdgeS003G032082E0AtanH1)) = q11EdgeS003G032082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082E0AtanDown ^ 2) 0 5 q11EdgeS003G032082E0AtanH1 q11EdgeS003G032082E0AtanH0 q11EdgeS003G032082E0AtanH1_exact hBridge33
theorem q11EdgeS003G032082E0AtanP0_exact : (q11EdgeS003G032082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G032082E0AtanP0 := by
  have hBridge1 : q11EdgeS003G032082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G032082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8b707828be5c6762 : q11EdgeS003G032082E0AtanP1 = N3.frac (224846563417572930625) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G032082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082E0AtanP1_exact : (q11EdgeS003G032082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G032082E0AtanP1 := by
  have hBridge1 : q11EdgeS003G032082E0AtanP1 = N3.frac (224846563417572930625) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_8b707828be5c6762
  have hBridge2 : q11EdgeS003G032082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G032082E0AtanDown = N3.frac (-14994884575) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14994884575 : Int) * (-14994884575 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (224846563417572930625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G032082E0AtanDown * q11EdgeS003G032082E0AtanDown) = N3.frac (224846563417572930625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082E0AtanDown ^ 2) = (q11EdgeS003G032082E0AtanDown * q11EdgeS003G032082E0AtanDown) := pow_two q11EdgeS003G032082E0AtanDown
  have hBridge10 : (q11EdgeS003G032082E0AtanDown ^ 2) = N3.frac (224846563417572930625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (224846563417572930625 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (224846563417572930625 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082E0AtanP0 * (q11EdgeS003G032082E0AtanDown ^ 2)) = N3.frac (224846563417572930625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (224846563417572930625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (224846563417572930625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082E0AtanP0 * (q11EdgeS003G032082E0AtanDown ^ 2)) = q11EdgeS003G032082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082E0AtanDown ^ 2) 0 q11EdgeS003G032082E0AtanP0 q11EdgeS003G032082E0AtanP1 q11EdgeS003G032082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9b0780716726760b : q11EdgeS003G032082E0AtanP2 = N3.frac (50555977080692645680104536140751062890625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G032082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082E0AtanP2_exact : (q11EdgeS003G032082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G032082E0AtanP2 := by
  have hBridge1 : q11EdgeS003G032082E0AtanP2 = N3.frac (50555977080692645680104536140751062890625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_9b0780716726760b
  have hBridge2 : q11EdgeS003G032082E0AtanP1 = N3.frac (224846563417572930625) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_8b707828be5c6762
  have hBridge3 : q11EdgeS003G032082E0AtanDown = N3.frac (-14994884575) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14994884575 : Int) * (-14994884575 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (224846563417572930625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G032082E0AtanDown * q11EdgeS003G032082E0AtanDown) = N3.frac (224846563417572930625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082E0AtanDown ^ 2) = (q11EdgeS003G032082E0AtanDown * q11EdgeS003G032082E0AtanDown) := pow_two q11EdgeS003G032082E0AtanDown
  have hBridge10 : (q11EdgeS003G032082E0AtanDown ^ 2) = N3.frac (224846563417572930625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (224846563417572930625 : Int) * (224846563417572930625 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (50555977080692645680104536140751062890625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082E0AtanP1 * (q11EdgeS003G032082E0AtanDown ^ 2)) = N3.frac (50555977080692645680104536140751062890625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (50555977080692645680104536140751062890625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (50555977080692645680104536140751062890625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082E0AtanP1 * (q11EdgeS003G032082E0AtanDown ^ 2)) = q11EdgeS003G032082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082E0AtanDown ^ 2) 1 q11EdgeS003G032082E0AtanP1 q11EdgeS003G032082E0AtanP2 q11EdgeS003G032082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_33a91e9817be4783 : q11EdgeS003G032082E0AtanP3 = N3.frac (11367337706811322550743462593483158142203524991696965087890625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G032082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082E0AtanP3_exact : (q11EdgeS003G032082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G032082E0AtanP3 := by
  have hBridge1 : q11EdgeS003G032082E0AtanP3 = N3.frac (11367337706811322550743462593483158142203524991696965087890625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_33a91e9817be4783
  have hBridge2 : q11EdgeS003G032082E0AtanP2 = N3.frac (50555977080692645680104536140751062890625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_9b0780716726760b
  have hBridge3 : q11EdgeS003G032082E0AtanDown = N3.frac (-14994884575) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14994884575 : Int) * (-14994884575 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (224846563417572930625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G032082E0AtanDown * q11EdgeS003G032082E0AtanDown) = N3.frac (224846563417572930625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082E0AtanDown ^ 2) = (q11EdgeS003G032082E0AtanDown * q11EdgeS003G032082E0AtanDown) := pow_two q11EdgeS003G032082E0AtanDown
  have hBridge10 : (q11EdgeS003G032082E0AtanDown ^ 2) = N3.frac (224846563417572930625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (50555977080692645680104536140751062890625 : Int) * (224846563417572930625 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (11367337706811322550743462593483158142203524991696965087890625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082E0AtanP2 * (q11EdgeS003G032082E0AtanDown ^ 2)) = N3.frac (11367337706811322550743462593483158142203524991696965087890625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11367337706811322550743462593483158142203524991696965087890625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (11367337706811322550743462593483158142203524991696965087890625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082E0AtanP2 * (q11EdgeS003G032082E0AtanDown ^ 2)) = q11EdgeS003G032082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082E0AtanDown ^ 2) 2 q11EdgeS003G032082E0AtanP2 q11EdgeS003G032082E0AtanP3 q11EdgeS003G032082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9b88206328bee445 : q11EdgeS003G032082E0AtanP4 = N3.frac (2555906818583520084656331640309852254380753212887922563531530454840673980712890625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G032082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082E0AtanP4_exact : (q11EdgeS003G032082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G032082E0AtanP4 := by
  have hBridge1 : q11EdgeS003G032082E0AtanP4 = N3.frac (2555906818583520084656331640309852254380753212887922563531530454840673980712890625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9b88206328bee445
  have hBridge2 : q11EdgeS003G032082E0AtanP3 = N3.frac (11367337706811322550743462593483158142203524991696965087890625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_33a91e9817be4783
  have hBridge3 : q11EdgeS003G032082E0AtanDown = N3.frac (-14994884575) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14994884575 : Int) * (-14994884575 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (224846563417572930625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G032082E0AtanDown * q11EdgeS003G032082E0AtanDown) = N3.frac (224846563417572930625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082E0AtanDown ^ 2) = (q11EdgeS003G032082E0AtanDown * q11EdgeS003G032082E0AtanDown) := pow_two q11EdgeS003G032082E0AtanDown
  have hBridge10 : (q11EdgeS003G032082E0AtanDown ^ 2) = N3.frac (224846563417572930625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11367337706811322550743462593483158142203524991696965087890625 : Int) * (224846563417572930625 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (2555906818583520084656331640309852254380753212887922563531530454840673980712890625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082E0AtanP3 * (q11EdgeS003G032082E0AtanDown ^ 2)) = N3.frac (2555906818583520084656331640309852254380753212887922563531530454840673980712890625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2555906818583520084656331640309852254380753212887922563531530454840673980712890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (2555906818583520084656331640309852254380753212887922563531530454840673980712890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082E0AtanP3 * (q11EdgeS003G032082E0AtanDown ^ 2)) = q11EdgeS003G032082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082E0AtanDown ^ 2) 3 q11EdgeS003G032082E0AtanP3 q11EdgeS003G032082E0AtanP4 q11EdgeS003G032082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e515bd30540681fb : q11EdgeS003G032082E0AtanP5 = N3.frac (574686864574046520116785898590315033441412442191590806320708109422676178786081198402638339996337890625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G032082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082E0AtanP5_exact : (q11EdgeS003G032082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G032082E0AtanP5 := by
  have hBridge1 : q11EdgeS003G032082E0AtanP5 = N3.frac (574686864574046520116785898590315033441412442191590806320708109422676178786081198402638339996337890625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_e515bd30540681fb
  have hBridge2 : q11EdgeS003G032082E0AtanP4 = N3.frac (2555906818583520084656331640309852254380753212887922563531530454840673980712890625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9b88206328bee445
  have hBridge3 : q11EdgeS003G032082E0AtanDown = N3.frac (-14994884575) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14994884575 : Int) * (-14994884575 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (224846563417572930625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G032082E0AtanDown * q11EdgeS003G032082E0AtanDown) = N3.frac (224846563417572930625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082E0AtanDown ^ 2) = (q11EdgeS003G032082E0AtanDown * q11EdgeS003G032082E0AtanDown) := pow_two q11EdgeS003G032082E0AtanDown
  have hBridge10 : (q11EdgeS003G032082E0AtanDown ^ 2) = N3.frac (224846563417572930625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2555906818583520084656331640309852254380753212887922563531530454840673980712890625 : Int) * (224846563417572930625 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (574686864574046520116785898590315033441412442191590806320708109422676178786081198402638339996337890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082E0AtanP4 * (q11EdgeS003G032082E0AtanDown ^ 2)) = N3.frac (574686864574046520116785898590315033441412442191590806320708109422676178786081198402638339996337890625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (574686864574046520116785898590315033441412442191590806320708109422676178786081198402638339996337890625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (574686864574046520116785898590315033441412442191590806320708109422676178786081198402638339996337890625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082E0AtanP4 * (q11EdgeS003G032082E0AtanDown ^ 2)) = q11EdgeS003G032082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082E0AtanDown ^ 2) 4 q11EdgeS003G032082E0AtanP4 q11EdgeS003G032082E0AtanP5 q11EdgeS003G032082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_33491fd943de8dff : q11EdgeS003G032082E0AtanP6 = N3.frac (129216366540694497282246765625148185286563554248340853028890864856061511938853938505834701856403767657957136631011962890625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS003G032082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082E0AtanP6_exact : (q11EdgeS003G032082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G032082E0AtanP6 := by
  have hBridge1 : q11EdgeS003G032082E0AtanP6 = N3.frac (129216366540694497282246765625148185286563554248340853028890864856061511938853938505834701856403767657957136631011962890625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_33491fd943de8dff
  have hBridge2 : q11EdgeS003G032082E0AtanP5 = N3.frac (574686864574046520116785898590315033441412442191590806320708109422676178786081198402638339996337890625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_e515bd30540681fb
  have hBridge3 : q11EdgeS003G032082E0AtanDown = N3.frac (-14994884575) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14994884575 : Int) * (-14994884575 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (224846563417572930625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G032082E0AtanDown * q11EdgeS003G032082E0AtanDown) = N3.frac (224846563417572930625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082E0AtanDown ^ 2) = (q11EdgeS003G032082E0AtanDown * q11EdgeS003G032082E0AtanDown) := pow_two q11EdgeS003G032082E0AtanDown
  have hBridge10 : (q11EdgeS003G032082E0AtanDown ^ 2) = N3.frac (224846563417572930625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (574686864574046520116785898590315033441412442191590806320708109422676178786081198402638339996337890625 : Int) * (224846563417572930625 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (129216366540694497282246765625148185286563554248340853028890864856061511938853938505834701856403767657957136631011962890625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082E0AtanP5 * (q11EdgeS003G032082E0AtanDown ^ 2)) = N3.frac (129216366540694497282246765625148185286563554248340853028890864856061511938853938505834701856403767657957136631011962890625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (129216366540694497282246765625148185286563554248340853028890864856061511938853938505834701856403767657957136631011962890625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (129216366540694497282246765625148185286563554248340853028890864856061511938853938505834701856403767657957136631011962890625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082E0AtanP5 * (q11EdgeS003G032082E0AtanDown ^ 2)) = q11EdgeS003G032082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082E0AtanDown ^ 2) 5 q11EdgeS003G032082E0AtanP5 q11EdgeS003G032082E0AtanP6 q11EdgeS003G032082E0AtanP5_exact hBridge19
def q11EdgeS003G032082E0AtanSeries : QI := ⟨((-2282836522633346841769709184629432014669081440912072152996351980068894611442218192019519077595488844711559903299617313487040718175539098290638879107425 : Rat) / (819 * 2 ^ 494)), ((-2282836522595248619061383467550039245252201446001372476450107427812810991579500795734405773535915739025793158091781586255173316172352575984415112517279 : Rat) / (819 * 2 ^ 494))⟩
def q11EdgeS003G032082E0AtanShifted : QI := ⟨((3804739213051527585325983053611235235684071837812766577115262717346928902130394884768059758651248108604536996990669837270381939199934990534928965835826898662885849131 : Rat) / (390529632568359375 * 2 ^ 494)), ((3804739213069694233614759478949138568586279245150852248706205688873074031009253157672133344357627639070049482081546338713266340557145275184594760565950062972606187477 : Rat) / (390529632568359375 * 2 ^ 494))⟩
def q11EdgeS003G032082E0AtanPositive : QI := ⟨((27570838261736420702765421817173746258899445786414584415094519281706909336402270429122066853452696238002659810088930973561998702143042580513036766482148631416212715563 : Rat) / (390529632568359375 * 2 ^ 494)), ((27570838261754587351154069807461211999516556636377693649357653732875343972021505637570405261584598738893114900586409034550972879148238491106115525746699026416005384149 : Rat) / (390529632568359375 * 2 ^ 494))⟩
def q11EdgeS003G032082E0AtanValue : QI := ⟨((379418021431 : Rat) / 274877906944), ((758836042863 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_40b0fbde85dccdf8 : q11EdgeS003G032082E0AtanSeries.lo = N3.frac (-2282836522633346841769709184629432014669081440912072152996351980068894611442218192019519077595488844711559903299617313487040718175539098290638879107425) (((819 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G032082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fa642699dc199645 : q11EdgeS003G032082E0AtanSeries.hi = N3.frac (-2282836522595248619061383467550039245252201446001372476450107427812810991579500795734405773535915739025793158091781586255173316172352575984415112517279) (((819 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G032082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082E0AtanSeries_exact : atser q11EdgeS003G032082E0AtanRatio = q11EdgeS003G032082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G032082E0AtanRatio q11EdgeS003G032082E0AtanDown q11EdgeS003G032082E0AtanUp q11EdgeS003G032082E0AtanH0 q11EdgeS003G032082E0AtanP6 q11EdgeS003G032082E0AtanSeries
    q11EdgeS003G032082E0AtanDown_exact q11EdgeS003G032082E0AtanUp_exact q11EdgeS003G032082E0AtanH0_exact q11EdgeS003G032082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082E0AtanDown = N3.frac (-14994884575) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G032082E0AtanUp = N3.frac (-59979538299) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G032082E0AtanH0 = N3.frac (154991778692605886933608068454186140372183376394862270161889332674222804421116417964653006343501842843310658679564963) (((63 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_c3b7b7cb81881ef1
  have hBridge7 : q11EdgeS003G032082E0AtanP6 = N3.frac (129216366540694497282246765625148185286563554248340853028890864856061511938853938505834701856403767657957136631011962890625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_33491fd943de8dff
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-14994884575 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14994884574 rfl
  have hBridge11 : q11EdgeS003G032082E0AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((63 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt14 : (((63 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt15 : (-14994884575 : Int) * (154991778692605886933608068454186140372183376394862270161889332674222804421116417964653006343501842843310658679564963 : Int) * (((63 * 2 ^ 418 : Nat) : Int) : Int) = (-2324083831569569680534953674759219850445637269774739364099997107373747030127440380017428260047552934735233137767298531399145725 : Int) * 274877906944 * ((63 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G032082E0AtanDown * q11EdgeS003G032082E0AtanH0) = N3.frac (-2324083831569569680534953674759219850445637269774739364099997107373747030127440380017428260047552934735233137767298531399145725) (((63 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G032082E0AtanDown) = N3.frac (14994884575) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-14994884575) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (14994884575 : Int) * (129216366540694497282246765625148185286563554248340853028890864856061511938853938505834701856403767657957136631011962890625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (1937584501478606027084941447216174755642733794355621976425257658788566360623099265679139318366312720626185344079528748989105224609375 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G032082E0AtanDown) * q11EdgeS003G032082E0AtanP6) = N3.frac (1937584501478606027084941447216174755642733794355621976425257658788566360623099265679139318366312720626185344079528748989105224609375) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1937584501478606027084941447216174755642733794355621976425257658788566360623099265679139318366312720626185344079528748989105224609375 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (1937584501478606027084941447216174755642733794355621976425257658788566360623099265679139318366312720626185344079528748989105224609375 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G032082E0AtanDown) * q11EdgeS003G032082E0AtanP6) / (13 : Rat)) = N3.frac (1937584501478606027084941447216174755642733794355621976425257658788566360623099265679139318366312720626185344079528748989105224609375) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((63 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((819 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt33 : ((-2324083831569569680534953674759219850445637269774739364099997107373747030127440380017428260047552934735233137767298531399145725 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (1937584501478606027084941447216174755642733794355621976425257658788566360623099265679139318366312720626185344079528748989105224609375 : Int) * ((63 * 2 ^ 418 : Nat) : Int)) * (((819 * 2 ^ 494 : Nat) : Int) : Int) = (-2282836522633346841769709184629432014669081440912072152996351980068894611442218192019519077595488844711559903299617313487040718175539098290638879107425 : Int) * ((63 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G032082E0AtanDown * q11EdgeS003G032082E0AtanH0) - (((-q11EdgeS003G032082E0AtanDown) * q11EdgeS003G032082E0AtanP6) / (13 : Rat))) = N3.frac (-2282836522633346841769709184629432014669081440912072152996351980068894611442218192019519077595488844711559903299617313487040718175539098290638879107425) (((819 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((63 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((819 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt38 : ((-2324083831569569680534953674759219850445637269774739364099997107373747030127440380017428260047552934735233137767298531399145725 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (1937584501478606027084941447216174755642733794355621976425257658788566360623099265679139318366312720626185344079528748989105224609375 : Int) * ((63 * 2 ^ 418 : Nat) : Int)) * (((819 * 2 ^ 494 : Nat) : Int) : Int) = (-2282836522633346597634061998325072601966459091674052942011893891260525581859753184660157639084981369140005789144214514587687364154916725663380578326175 : Int) * ((63 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G032082E0AtanDown * q11EdgeS003G032082E0AtanH0) + (((-q11EdgeS003G032082E0AtanDown) * q11EdgeS003G032082E0AtanP6) / (13 : Rat))) = N3.frac (-2282836522633346597634061998325072601966459091674052942011893891260525581859753184660157639084981369140005789144214514587687364154916725663380578326175) (((819 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-59979538299 : Int) * 274877906944 - (-14994884575 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS003G032082E0AtanUp - q11EdgeS003G032082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((819 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((819 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt48 : ((-2282836522633346597634061998325072601966459091674052942011893891260525581859753184660157639084981369140005789144214514587687364154916725663380578326175 : Int) * 1099511627776 + (1 : Int) * ((819 * 2 ^ 494 : Nat) : Int)) * (((819 * 2 ^ 494 : Nat) : Int) : Int) = (-2282836522595248619061383467550039245252201446001372476450107427812810991579500795734405773535915739025793158091781586255173316172352575984415112517279 : Int) * ((819 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G032082E0AtanDown * q11EdgeS003G032082E0AtanH0) + (((-q11EdgeS003G032082E0AtanDown) * q11EdgeS003G032082E0AtanP6) / (13 : Rat))) + (q11EdgeS003G032082E0AtanUp - q11EdgeS003G032082E0AtanDown)) = N3.frac (-2282836522595248619061383467550039245252201446001372476450107427812810991579500795734405773535915739025793158091781586255173316172352575984415112517279) (((819 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G032082E0AtanSeries.lo = N3.frac (-2282836522633346841769709184629432014669081440912072152996351980068894611442218192019519077595488844711559903299617313487040718175539098290638879107425) (((819 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_40b0fbde85dccdf8
  have hBridge53 : q11EdgeS003G032082E0AtanSeries.hi = N3.frac (-2282836522595248619061383467550039245252201446001372476450107427812810991579500795734405773535915739025793158091781586255173316172352575984415112517279) (((819 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fa642699dc199645
  have hInt54 : (((819 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt55 : (((819 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt56 : (-2282836522633346841769709184629432014669081440912072152996351980068894611442218192019519077595488844711559903299617313487040718175539098290638879107425 : Int) * ((819 * 2 ^ 494 : Nat) : Int) = (-2282836522633346841769709184629432014669081440912072152996351980068894611442218192019519077595488844711559903299617313487040718175539098290638879107425 : Int) * ((819 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G032082E0AtanDown * q11EdgeS003G032082E0AtanH0) - (((-q11EdgeS003G032082E0AtanDown) * q11EdgeS003G032082E0AtanP6) / (13 : Rat))) = q11EdgeS003G032082E0AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((819 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt59 : (((819 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt60 : (-2282836522595248619061383467550039245252201446001372476450107427812810991579500795734405773535915739025793158091781586255173316172352575984415112517279 : Int) * ((819 * 2 ^ 494 : Nat) : Int) = (-2282836522595248619061383467550039245252201446001372476450107427812810991579500795734405773535915739025793158091781586255173316172352575984415112517279 : Int) * ((819 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G032082E0AtanDown * q11EdgeS003G032082E0AtanH0) + (((-q11EdgeS003G032082E0AtanDown) * q11EdgeS003G032082E0AtanP6) / (13 : Rat))) + (q11EdgeS003G032082E0AtanUp - q11EdgeS003G032082E0AtanDown)) = q11EdgeS003G032082E0AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_c225389c98efef25 : q11EdgeS003G032082E0AtanShifted.lo = N3.frac (3804739213051527585325983053611235235684071837812766577115262717346928902130394884768059758651248108604536996990669837270381939199934990534928965835826898662885849131) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G032082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cc2ef59040ac5d86 : q11EdgeS003G032082E0AtanShifted.hi = N3.frac (3804739213069694233614759478949138568586279245150852248706205688873074031009253157672133344357627639070049482081546338713266340557145275184594760565950062972606187477) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G032082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082E0AtanShifted_exact : atanS q11EdgeS003G032082E0AtanReduced = q11EdgeS003G032082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G032082E0AtanReduced q11EdgeS003G032082E0AtanRatio q11EdgeS003G032082E0AtanIndex q11EdgeS003G032082E0AtanSeries q11EdgeS003G032082E0AtanShifted
    q11EdgeS003G032082E0AtanIndex_exact q11EdgeS003G032082E0AtanRatio_exact q11EdgeS003G032082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G032082E0AtanSeries.lo = N3.frac (-2282836522633346841769709184629432014669081440912072152996351980068894611442218192019519077595488844711559903299617313487040718175539098290638879107425) (((819 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_40b0fbde85dccdf8
  have hBridge9 : q11EdgeS003G032082E0AtanSeries.hi = N3.frac (-2282836522595248619061383467550039245252201446001372476450107427812810991579500795734405773535915739025793158091781586255173316172352575984415112517279) (((819 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fa642699dc199645
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((819 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt12 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : ((244978663126864154172 : Int) * ((819 * 2 ^ 494 : Nat) : Int) + (-2282836522633346841769709184629432014669081440912072152996351980068894611442218192019519077595488844711559903299617313487040718175539098290638879107425 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) = (3804739213051527585325983053611235235684071837812766577115262717346928902130394884768059758651248108604536996990669837270381939199934990534928965835826898662885849131 : Int) * 1000000000000000000000 * ((819 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G032082E0AtanSeries.lo) = N3.frac (3804739213051527585325983053611235235684071837812766577115262717346928902130394884768059758651248108604536996990669837270381939199934990534928965835826898662885849131) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((819 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt17 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt18 : ((244978663126864154174 : Int) * ((819 * 2 ^ 494 : Nat) : Int) + (-2282836522595248619061383467550039245252201446001372476450107427812810991579500795734405773535915739025793158091781586255173316172352575984415112517279 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) = (3804739213069694233614759478949138568586279245150852248706205688873074031009253157672133344357627639070049482081546338713266340557145275184594760565950062972606187477 : Int) * 1000000000000000000000 * ((819 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G032082E0AtanSeries.hi) = N3.frac (3804739213069694233614759478949138568586279245150852248706205688873074031009253157672133344357627639070049482081546338713266340557145275184594760565950062972606187477) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G032082E0AtanShifted.lo = N3.frac (3804739213051527585325983053611235235684071837812766577115262717346928902130394884768059758651248108604536996990669837270381939199934990534928965835826898662885849131) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c225389c98efef25
  have hBridge21 : q11EdgeS003G032082E0AtanShifted.hi = N3.frac (3804739213069694233614759478949138568586279245150852248706205688873074031009253157672133344357627639070049482081546338713266340557145275184594760565950062972606187477) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_cc2ef59040ac5d86
  have hInt22 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt23 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt24 : (3804739213051527585325983053611235235684071837812766577115262717346928902130394884768059758651248108604536996990669837270381939199934990534928965835826898662885849131 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) = (3804739213051527585325983053611235235684071837812766577115262717346928902130394884768059758651248108604536996990669837270381939199934990534928965835826898662885849131 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G032082E0AtanSeries.lo) = q11EdgeS003G032082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt27 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt28 : (3804739213069694233614759478949138568586279245150852248706205688873074031009253157672133344357627639070049482081546338713266340557145275184594760565950062972606187477 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) = (3804739213069694233614759478949138568586279245150852248706205688873074031009253157672133344357627639070049482081546338713266340557145275184594760565950062972606187477 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G032082E0AtanSeries.hi) = q11EdgeS003G032082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G032082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_353ab66ff0df42a1 : q11EdgeS003G032082E0AtanPositive.lo = N3.frac (27570838261736420702765421817173746258899445786414584415094519281706909336402270429122066853452696238002659810088930973561998702143042580513036766482148631416212715563) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G032082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_89b05ba9fc4e0ebd : q11EdgeS003G032082E0AtanPositive.hi = N3.frac (27570838261754587351154069807461211999516556636377693649357653732875343972021505637570405261584598738893114900586409034550972879148238491106115525746699026416005384149) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G032082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082E0AtanPositive_exact : atanP q11EdgeS003G032082E0AtanMagnitude = q11EdgeS003G032082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G032082E0AtanMagnitude q11EdgeS003G032082E0AtanReduced q11EdgeS003G032082E0AtanShifted q11EdgeS003G032082E0AtanPositive
    q11EdgeS003G032082E0AtanReduced_exact q11EdgeS003G032082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082E0AtanMagnitude = N3.frac (3000331183205432998681) (578521766825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (578521766825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 578521766824999999999 rfl
  have hInt7 : (1 : Int) * 578521766825000000000 < (3000331183205432998681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2421809416380432998680 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G032082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G032082E0AtanShifted.lo = N3.frac (3804739213051527585325983053611235235684071837812766577115262717346928902130394884768059758651248108604536996990669837270381939199934990534928965835826898662885849131) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c225389c98efef25
  have hBridge24 : q11EdgeS003G032082E0AtanShifted.hi = N3.frac (3804739213069694233614759478949138568586279245150852248706205688873074031009253157672133344357627639070049482081546338713266340557145275184594760565950062972606187477) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_cc2ef59040ac5d86
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt32 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt33 : ((157079632679489661923 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) - (3804739213069694233614759478949138568586279245150852248706205688873074031009253157672133344357627639070049482081546338713266340557145275184594760565950062972606187477 : Int) * 100000000000000000000) * (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) = (27570838261736420702765421817173746258899445786414584415094519281706909336402270429122066853452696238002659810088930973561998702143042580513036766482148631416212715563 : Int) * 100000000000000000000 * ((390529632568359375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G032082E0AtanShifted.hi) = N3.frac (27570838261736420702765421817173746258899445786414584415094519281706909336402270429122066853452696238002659810088930973561998702143042580513036766482148631416212715563) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt42 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt43 : ((314159265358979323847 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) - (3804739213051527585325983053611235235684071837812766577115262717346928902130394884768059758651248108604536996990669837270381939199934990534928965835826898662885849131 : Int) * 200000000000000000000) * (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) = (27570838261754587351154069807461211999516556636377693649357653732875343972021505637570405261584598738893114900586409034550972879148238491106115525746699026416005384149 : Int) * 200000000000000000000 * ((390529632568359375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G032082E0AtanShifted.lo) = N3.frac (27570838261754587351154069807461211999516556636377693649357653732875343972021505637570405261584598738893114900586409034550972879148238491106115525746699026416005384149) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G032082E0AtanPositive.lo = N3.frac (27570838261736420702765421817173746258899445786414584415094519281706909336402270429122066853452696238002659810088930973561998702143042580513036766482148631416212715563) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_353ab66ff0df42a1
  have hBridge46 : q11EdgeS003G032082E0AtanPositive.hi = N3.frac (27570838261754587351154069807461211999516556636377693649357653732875343972021505637570405261584598738893114900586409034550972879148238491106115525746699026416005384149) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_89b05ba9fc4e0ebd
  have hInt47 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt48 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt49 : (27570838261736420702765421817173746258899445786414584415094519281706909336402270429122066853452696238002659810088930973561998702143042580513036766482148631416212715563 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) = (27570838261736420702765421817173746258899445786414584415094519281706909336402270429122066853452696238002659810088930973561998702143042580513036766482148631416212715563 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G032082E0AtanShifted.hi) = q11EdgeS003G032082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt52 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt53 : (27570838261754587351154069807461211999516556636377693649357653732875343972021505637570405261584598738893114900586409034550972879148238491106115525746699026416005384149 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) = (27570838261754587351154069807461211999516556636377693649357653732875343972021505637570405261584598738893114900586409034550972879148238491106115525746699026416005384149 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G032082E0AtanShifted.lo) = q11EdgeS003G032082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G032082E0AtanValue_exact : atanI q11EdgeS003G032082E0AtanArgument = q11EdgeS003G032082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G032082E0AtanArgument q11EdgeS003G032082E0AtanMagnitude q11EdgeS003G032082E0AtanPositive q11EdgeS003G032082E0AtanValue
    q11EdgeS003G032082E0AtanMagnitude_exact q11EdgeS003G032082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082E0AtanArgument = N3.frac (3000331183205432998681) (578521766825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (578521766825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 578521766824999999999 rfl
  have hInt7 : (0 : Int) * 578521766825000000000 ≤ (3000331183205432998681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3000331183205432998681 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G032082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G032082E0AtanPositive.lo = N3.frac (27570838261736420702765421817173746258899445786414584415094519281706909336402270429122066853452696238002659810088930973561998702143042580513036766482148631416212715563) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_353ab66ff0df42a1
  have hBridge10 : q11EdgeS003G032082E0AtanPositive.hi = N3.frac (27570838261754587351154069807461211999516556636377693649357653732875343972021505637570405261584598738893114900586409034550972879148238491106115525746699026416005384149) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_89b05ba9fc4e0ebd
  have hInt11 : 0 < ((390529632568359375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt12 : (1517672085724 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) ≤ (27570838261736420702765421817173746258899445786414584415094519281706909336402270429122066853452696238002659810088930973561998702143042580513036766482148631416212715563 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6171827605399501290474421864505202401923911165731693644201348864525295807231652555726895473325495562541813118609797044052966272493141151379340222410695045743418277888 rfl
  have hInt13 : (27570838261736420702765421817173746258899445786414584415094519281706909336402270429122066853452696238002659810088930973561998702143042580513036766482148631416212715563 : Int) * 1099511627776 < ((1517672085724 : Int)+1) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13802485384512980252506266660499510132514384762726207703874038244327668677872941529261625607994816346676142010987328144629626634392304986635125825589304954256581722111 rfl
  have hBridge14 : (rdn q11EdgeS003G032082E0AtanPositive.lo) = N3.frac (1517672085724) 1099511627776 := root129_rdn_cert (1517672085724 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((390529632568359375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt16 : ((1517672085726 : Int)-1) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) < (27570838261754587351154069807461211999516556636377693649357653732875343972021505637570405261584598738893114900586409034550972879148238491106115525746699026416005384149 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6171955756523619028336227975253439268654758952029664608275913115235065099370288798347128461794749667631350449847873602783277831582283171701119593416503265247178522623 rfl
  have hInt17 : (27570838261754587351154069807461211999516556636377693649357653732875343972021505637570405261584598738893114900586409034550972879148238491106115525746699026416005384149 : Int) * 1099511627776 ≤ (1517672085726 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13802357233388862514644460549751273265783536976428236739799473993617899385734305286641392619525562241586604679749251585899315075303162966313346454583496734752821477376 rfl
  have hBridge18 : (rup q11EdgeS003G032082E0AtanPositive.hi) = N3.frac (1517672085726) 1099511627776 := root129_rup_cert (1517672085726 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G032082E0AtanValue.lo = N3.frac (379418021431) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G032082E0AtanValue.hi = N3.frac (758836042863) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1517672085724 : Int) * 274877906944 = (379418021431 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G032082E0AtanPositive.lo) = q11EdgeS003G032082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1517672085726 : Int) * 549755813888 = (758836042863 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G032082E0AtanPositive.hi) = q11EdgeS003G032082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G032082E0 : EV := ⟨⟨((304137230431 : Rat) / 1099511627776), ((152068615935 : Rat) / 549755813888)⟩, ⟨((1877521179773 : Rat) / 2199023255552), ((1877521181019 : Rat) / 2199023255552)⟩, ⟨((379418021431 : Rat) / 274877906944), ((758836042863 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G032082E0AtU_exact : edge q11EdgeS003G032082E0U q11EdgeS003G032082Y = q11EdgeS003G032082E0 := by
  refine q11Edge082_exact q11EdgeS003G032082E0U q11EdgeS003G032082Y q11EdgeS003G032082E0LogArgument q11EdgeS003G032082E0AtanArgument q11EdgeS003G032082E0LogValue q11EdgeS003G032082E0AtanValue q11EdgeS003G032082E0
    q11EdgeS003G032082E0LogArgument_exact q11EdgeS003G032082E0AtanArgument_exact q11EdgeS003G032082E0LogValue_exact q11EdgeS003G032082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082E0U = N3.frac (3000331183205432998681) (1301057368805372845000) := rfl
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
  have hInt18 : (0 : Int) * 1301057368805372845000 ≤ (3000331183205432998681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3000331183205432998681 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G032082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (260211473761074569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260211473761074568 rfl
  have hInt22 : (0 : Int) * 260211473761074569 ≤ (115704353365000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 115704353365000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G032082E0LogValue.lo = N3.frac (1877521179773) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G032082E0LogValue.hi = N3.frac (1877521181019) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1877521179773 : Int) * (2199023255552 : Int) = (1877521179773 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082E0LogValue.lo) = N3.frac (1877521179773) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1877521181019 : Int) * (2199023255552 : Int) = (1877521181019 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082E0LogValue.hi) = N3.frac (1877521181019) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G032082E0AtanValue.lo = N3.frac (379418021431) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G032082E0AtanValue.hi = N3.frac (758836042863) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1877521179773 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-321502075779 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082E0LogValue.lo) - (1 : Rat)) = N3.frac (-321502075779) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2861055410810310122681076285440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3000331183205432998681 : Int) * (-321502075779 : Int) * (2861055410810310122681076285440000 : Int) = (-964612703425009852066446069047499 : Int) * 1301057368805372845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G032082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082E0LogValue.lo) - (1 : Rat))) = N3.frac (-964612703425009852066446069047499) (2861055410810310122681076285440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (260211473761074569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1117599769847777391672295424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (115704353365000000 : Int) * (379418021431 : Int) * (1117599769847777391672295424 : Int) = (685942450385961983833046875 : Int) * 260211473761074569 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G032082Y * q11EdgeS003G032082E0AtanValue.lo) = N3.frac (685942450385961983833046875) (1117599769847777391672295424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2861055410810310122681076285440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1117599769847777391672295424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2861055410810310122681076285440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-964612703425009852066446069047499 : Int) * 1117599769847777391672295424 + (685942450385961983833046875 : Int) * 2861055410810310122681076285440000) * (2861055410810310122681076285440000 : Int) = (791399969563052826546153930952501 : Int) * 2861055410810310122681076285440000 * 1117599769847777391672295424 := rfl
  have hBridge57 : ((q11EdgeS003G032082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082E0AtanValue.lo)) = N3.frac (791399969563052826546153930952501) (2861055410810310122681076285440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1877521181019 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-321502074533 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082E0LogValue.hi) - (1 : Rat)) = N3.frac (-321502074533) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2861055410810310122681076285440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3000331183205432998681 : Int) * (-321502074533 : Int) * (2861055410810310122681076285440000 : Int) = (-964612699686597197792476552690973 : Int) * 1301057368805372845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G032082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082E0LogValue.hi) - (1 : Rat))) = N3.frac (-964612699686597197792476552690973) (2861055410810310122681076285440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (260211473761074569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2235199539695554783344590848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (115704353365000000 : Int) * (758836042863 : Int) * (2235199539695554783344590848 : Int) = (1371884900773731848187421875 : Int) * 260211473761074569 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G032082Y * q11EdgeS003G032082E0AtanValue.hi) = N3.frac (1371884900773731848187421875) (2235199539695554783344590848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2861055410810310122681076285440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2235199539695554783344590848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2861055410810310122681076285440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-964612699686597197792476552690973 : Int) * 2235199539695554783344590848 + (1371884900773731848187421875 : Int) * 2861055410810310122681076285440000) * (2861055410810310122681076285440000 : Int) = (791399973303779567887423447309027 : Int) * 2861055410810310122681076285440000 * 2235199539695554783344590848 := rfl
  have hBridge77 : ((q11EdgeS003G032082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082E0AtanValue.hi)) = N3.frac (791399973303779567887423447309027) (2861055410810310122681076285440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2861055410810310122681076285440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (304137230431 : Int) * 2861055410810310122681076285440000 ≤ (791399969563052826546153930952501 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2674410571213114865890674423627776 rfl
  have hInt80 : (791399969563052826546153930952501 : Int) * 1099511627776 < ((304137230431 : Int)+1) * 2861055410810310122681076285440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 186644839597195256790401861812223 rfl
  have hBridge81 : (rdn ((q11EdgeS003G032082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082E0AtanValue.lo))) = N3.frac (304137230431) 1099511627776 := root129_rdn_cert (304137230431 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2861055410810310122681076285440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((304137231870 : Int)-1) * 2861055410810310122681076285440000 < (791399973303779567887423447309027 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1449278263338517905995134981373951 rfl
  have hInt84 : (791399973303779567887423447309027 : Int) * 1099511627776 ≤ (304137231870 : Int) * 2861055410810310122681076285440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1411777147471792216685941304066048 rfl
  have hBridge85 : (rup ((q11EdgeS003G032082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082E0AtanValue.hi))) = N3.frac (304137231870) 1099511627776 := root129_rup_cert (304137231870 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G032082E0.g.lo = N3.frac (304137230431) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (304137230431 : Int) * 1099511627776 = (304137230431 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G032082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082E0AtanValue.lo))) = q11EdgeS003G032082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G032082E0.g.hi = N3.frac (152068615935) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (304137231870 : Int) * 549755813888 = (152068615935 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G032082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082E0AtanValue.hi))) = q11EdgeS003G032082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G032082E0.l.lo = N3.frac (1877521179773) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1877521179773 : Int) * 2199023255552 = (1877521179773 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082E0LogValue.lo) = q11EdgeS003G032082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G032082E0.l.hi = N3.frac (1877521181019) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1877521181019 : Int) * 2199023255552 = (1877521181019 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082E0LogValue.hi) = q11EdgeS003G032082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G032082E0.a.lo = N3.frac (379418021431) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (379418021431 : Int) * 274877906944 = (379418021431 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G032082E0AtanValue.lo = q11EdgeS003G032082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G032082E0.a.hi = N3.frac (758836042863) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (758836042863 : Int) * 549755813888 = (758836042863 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G032082E0AtanValue.hi = q11EdgeS003G032082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G032082E0_exact : edge (q11EdgeS003G032082X) q11EdgeS003G032082Y = q11EdgeS003G032082E0 := by
  rw [q11EdgeS003G032082E0U_exact]
  exact q11EdgeS003G032082E0AtU_exact

end Li2Lean.P0.Q11Data
end
