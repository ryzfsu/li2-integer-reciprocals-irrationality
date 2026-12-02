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
def q11EdgeS003G032082F04U : Rat := ((8855089342829610801181 : Rat) / 1301057368805372845000)
def q11EdgeS003G032082F04LogArgument : Rat := ((78747294704184868162360787307240180710994761 : Rat) / 1692750276922759972597369339463394025000000)
def q11EdgeS003G032082F04AtanArgument : Rat := ((8855089342829610801181 : Rat) / 578521766825000000000)
theorem q11EdgeS003G032082F04U_exact : q11EdgeS003G032082X + frequencyEdge 4 = q11EdgeS003G032082F04U := by
  have hBridge1 : q11EdgeS003G032082X = N3.frac (3000331183205432998681) (1301057368805372845000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3000331183205432998681 : Int) * 2 + (9 : Int) * 1301057368805372845000) * (1301057368805372845000 : Int) = (8855089342829610801181 : Int) * 1301057368805372845000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G032082X + frequencyEdge 4) = N3.frac (8855089342829610801181) (1301057368805372845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G032082F04U = N3.frac (8855089342829610801181) (1301057368805372845000) := rfl
  have hInt9 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8855089342829610801181 : Int) * 1301057368805372845000 = (8855089342829610801181 : Int) * 1301057368805372845000 := rfl
  have hBridge12 : (q11EdgeS003G032082X + frequencyEdge 4) = q11EdgeS003G032082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G032082F04LogArgument_exact : q11EdgeS003G032082F04U ^ 2 + q11EdgeS003G032082Y ^ 2 = q11EdgeS003G032082F04LogArgument := by
  have hBridge1 : q11EdgeS003G032082F04U = N3.frac (8855089342829610801181) (1301057368805372845000) := rfl
  have hInt2 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1692750276922759972597369339463394025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8855089342829610801181 : Int) * (8855089342829610801181 : Int) * (1692750276922759972597369339463394025000000 : Int) = (78412607269494548491780162307240180710994761 : Int) * 1301057368805372845000 * 1301057368805372845000 := rfl
  have hBridge6 : (q11EdgeS003G032082F04U * q11EdgeS003G032082F04U) = N3.frac (78412607269494548491780162307240180710994761) (1692750276922759972597369339463394025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082F04U ^ 2) = (q11EdgeS003G032082F04U * q11EdgeS003G032082F04U) := pow_two q11EdgeS003G032082F04U
  have hBridge8 : (q11EdgeS003G032082F04U ^ 2) = N3.frac (78412607269494548491780162307240180710994761) (1692750276922759972597369339463394025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((78412607269494548491780162307240180710994761 : Int) * 67710011076910398903894773578535761 + (13387497387612786823225000000000000 : Int) * 1692750276922759972597369339463394025000000) * (1692750276922759972597369339463394025000000 : Int) = (78747294704184868162360787307240180710994761 : Int) * 1692750276922759972597369339463394025000000 * 67710011076910398903894773578535761 := rfl
  have hBridge21 : ((q11EdgeS003G032082F04U ^ 2) + (q11EdgeS003G032082Y ^ 2)) = N3.frac (78747294704184868162360787307240180710994761) (1692750276922759972597369339463394025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G032082F04LogArgument = N3.frac (78747294704184868162360787307240180710994761) (1692750276922759972597369339463394025000000) := rfl
  have hInt23 : (1692750276922759972597369339463394025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1692750276922759972597369339463394025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (78747294704184868162360787307240180710994761 : Int) * 1692750276922759972597369339463394025000000 = (78747294704184868162360787307240180710994761 : Int) * 1692750276922759972597369339463394025000000 := rfl
  have hBridge26 : ((q11EdgeS003G032082F04U ^ 2) + (q11EdgeS003G032082Y ^ 2)) = q11EdgeS003G032082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G032082F04AtanArgument_exact : q11EdgeS003G032082F04U / q11EdgeS003G032082Y = q11EdgeS003G032082F04AtanArgument := by
  have hBridge1 : q11EdgeS003G032082F04U = N3.frac (8855089342829610801181) (1301057368805372845000) := rfl
  have hBridge2 : q11EdgeS003G032082Y = N3.frac (115704353365000000) (260211473761074569) := rfl
  have hInt3 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (260211473761074569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (578521766825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (115704353365000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8855089342829610801181 : Int) * 260211473761074569 * (578521766825000000000 : Int) = (8855089342829610801181 : Int) * 1301057368805372845000 * (115704353365000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G032082F04U / q11EdgeS003G032082Y) = N3.frac (8855089342829610801181) (578521766825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G032082F04AtanArgument = N3.frac (8855089342829610801181) (578521766825000000000) := rfl
  have hInt10 : (578521766825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (578521766825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8855089342829610801181 : Int) * 578521766825000000000 = (8855089342829610801181 : Int) * 578521766825000000000 := rfl
  have hBridge13 : (q11EdgeS003G032082F04U / q11EdgeS003G032082Y) = q11EdgeS003G032082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G032082F04LogK : Int := 6
def q11EdgeS003G032082F04LogDown : Rat := ((399606557463 : Rat) / 549755813888)
def q11EdgeS003G032082F04LogUp : Rat := ((799213114927 : Rat) / 1099511627776)
def q11EdgeS003G032082F04LogY : Rat := ((-150149256425 : Rat) / 949362371351)
theorem q11EdgeS003G032082F04LogK_exact : logRed q11EdgeS003G032082F04LogArgument = q11EdgeS003G032082F04LogK := by
  have hBridge1 : q11EdgeS003G032082F04LogArgument = N3.frac (78747294704184868162360787307240180710994761) (1692750276922759972597369339463394025000000) := rfl
  have hInt2 : (1692750276922759972597369339463394025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-808478583400844929798575886387236484553159 : Int) * 78747294704184868162360787307240180710994761 + (37610687256731898153348083608595203906142699 : Int) * 1692750276922759972597369339463394025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G032082F04LogArgument.num = (78747294704184868162360787307240180710994761 : Int) ∧ q11EdgeS003G032082F04LogArgument.den = (1692750276922759972597369339463394025000000 : Nat) := N3.canonical hInt2 (-808478583400844929798575886387236484553159) (37610687256731898153348083608595203906142699) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 78747294704184868162360787307240180710994761 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (78747294704184868162360787307240180710994761 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 78747294704184868162360787307240180710994761 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1692750276922759972597369339463394025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1692750276922759972597369339463394025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1692750276922759972597369339463394025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (1692750276922759972597369339463394025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (54168008861528319123115818862828608800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (78747294704184868162360787307240180710994761 : Int) * 1 * (54168008861528319123115818862828608800000000 : Int) = (78747294704184868162360787307240180710994761 : Int) * 1692750276922759972597369339463394025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS003G032082F04LogArgument / pow2z (5 : Int)) = N3.frac (78747294704184868162360787307240180710994761) (54168008861528319123115818862828608800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (54168008861528319123115818862828608800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54168008861528319123115818862828608799999999 rfl
  have hInt41 : (4 : Int) * 54168008861528319123115818862828608800000000 < (78747294704184868162360787307240180710994761 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19569848666441327994619086470406106932984282 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G032082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 140 = 5 := rfl
  have he : (Nat.log2 q11EdgeS003G032082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G032082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 78747294704184868162360787307240180710994761 : Int) - (Nat.log2 1692750276922759972597369339463394025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G032082F04LogArgument (5) he hBridge42
theorem q11EdgeS003G032082F04LogDown_exact : rdn (q11EdgeS003G032082F04LogArgument / pow2z q11EdgeS003G032082F04LogK) = q11EdgeS003G032082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G032082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS003G032082F04LogK]
  have hBridge8 : pow2z q11EdgeS003G032082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082F04LogArgument = N3.frac (78747294704184868162360787307240180710994761) (1692750276922759972597369339463394025000000) := rfl
  have hInt10 : (1692750276922759972597369339463394025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (108336017723056638246231637725657217600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (78747294704184868162360787307240180710994761 : Int) * 1 * (108336017723056638246231637725657217600000000 : Int) = (78747294704184868162360787307240180710994761 : Int) * 1692750276922759972597369339463394025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082F04LogArgument / pow2z q11EdgeS003G032082F04LogK) = N3.frac (78747294704184868162360787307240180710994761) (108336017723056638246231637725657217600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (108336017723056638246231637725657217600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (799213114926 : Int) * 108336017723056638246231637725657217600000000 ≤ (78747294704184868162360787307240180710994761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32250929732534139123691815108056789718081536 rfl
  have hInt18 : (78747294704184868162360787307240180710994761 : Int) * 1099511627776 < ((799213114926 : Int)+1) * 108336017723056638246231637725657217600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76085087990522499122539822617600427881918463 rfl
  have hBridge19 : (rdn (q11EdgeS003G032082F04LogArgument / pow2z q11EdgeS003G032082F04LogK)) = N3.frac (799213114926) 1099511627776 := root129_rdn_cert (799213114926 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G032082F04LogDown = N3.frac (399606557463) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (799213114926 : Int) * 549755813888 = (399606557463 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G032082F04LogArgument / pow2z q11EdgeS003G032082F04LogK)) = q11EdgeS003G032082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G032082F04LogUp_exact : rup (q11EdgeS003G032082F04LogArgument / pow2z q11EdgeS003G032082F04LogK) = q11EdgeS003G032082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G032082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS003G032082F04LogK]
  have hBridge8 : pow2z q11EdgeS003G032082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082F04LogArgument = N3.frac (78747294704184868162360787307240180710994761) (1692750276922759972597369339463394025000000) := rfl
  have hInt10 : (1692750276922759972597369339463394025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (108336017723056638246231637725657217600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (78747294704184868162360787307240180710994761 : Int) * 1 * (108336017723056638246231637725657217600000000 : Int) = (78747294704184868162360787307240180710994761 : Int) * 1692750276922759972597369339463394025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082F04LogArgument / pow2z q11EdgeS003G032082F04LogK) = N3.frac (78747294704184868162360787307240180710994761) (108336017723056638246231637725657217600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (108336017723056638246231637725657217600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((799213114927 : Int)-1) * 108336017723056638246231637725657217600000000 < (78747294704184868162360787307240180710994761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32250929732534139123691815108056789718081535 rfl
  have hInt18 : (78747294704184868162360787307240180710994761 : Int) * 1099511627776 ≤ (799213114927 : Int) * 108336017723056638246231637725657217600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76085087990522499122539822617600427881918464 rfl
  have hBridge19 : (rup (q11EdgeS003G032082F04LogArgument / pow2z q11EdgeS003G032082F04LogK)) = N3.frac (799213114927) 1099511627776 := root129_rup_cert (799213114927 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G032082F04LogUp = N3.frac (799213114927) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (799213114927 : Int) * 1099511627776 = (799213114927 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G032082F04LogArgument / pow2z q11EdgeS003G032082F04LogK)) = q11EdgeS003G032082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G032082F04LogY_exact : logCoordinate q11EdgeS003G032082F04LogDown = q11EdgeS003G032082F04LogY := by
  have hBridge1 : q11EdgeS003G032082F04LogDown = N3.frac (399606557463) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((399606557463 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-150149256425 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G032082F04LogDown - (1 : Rat)) = N3.frac (-150149256425) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((399606557463 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (949362371351 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G032082F04LogDown + (1 : Rat)) = N3.frac (949362371351) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (949362371351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (949362371351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-150149256425 : Int) * 549755813888 * (949362371351 : Int) = (-150149256425 : Int) * 549755813888 * (949362371351 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G032082F04LogDown - (1 : Rat)) / (q11EdgeS003G032082F04LogDown + (1 : Rat))) = N3.frac (-150149256425) (949362371351) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G032082F04LogDown = ((q11EdgeS003G032082F04LogDown - (1 : Rat)) / (q11EdgeS003G032082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G032082F04LogDown = N3.frac (-150149256425) (949362371351) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G032082F04LogY = N3.frac (-150149256425) (949362371351) := rfl
  have hInt23 : (949362371351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (949362371351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-150149256425 : Int) * 949362371351 = (-150149256425 : Int) * 949362371351 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G032082F04LogDown = q11EdgeS003G032082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G032082F04LogH0 : Rat := ((59376738749224570026840367519620353214099490321240778379994151757122039269432281743851904737230998259682929871143942634724 : Rat) / 58878310041500557322852174764814300528742323329672719010738017036612224340331025215367115062376699159683735956301104374099)
def q11EdgeS003G032082F04LogH1 : Rat := ((22108367574810961569139062426753435733443848685798348361880029012719122243218982666895091388098433 : Rat) / 65326788390067437383910462313360455817454918285145585510843895946780824296212463894524718409579299)
def q11EdgeS003G032082F04LogH2 : Rat := ((73802264052759766027878054390017277402225351990833142401653551485176222624 : Rat) / 362407589344244624238798079297698720121124953501950652361036789877718722495)
def q11EdgeS003G032082F04LogH3 : Rat := ((82016461564523606709097483087695764877288142837199 : Rat) / 562938940277022529896944214421912454718279004087893)
def q11EdgeS003G032082F04LogH4 : Rat := ((10117081226353957915242836 : Rat) / 89227602301582208530954899)
def q11EdgeS003G032082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G032082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G032082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G032082F04LogP1 : Rat := ((22544799204980403780625 : Rat) / 901288912137194025565201)
def q11EdgeS003G032082F04LogP2 : Rat := ((508267971192885046363027372818063793125390625 : Rat) / 812321703141446652087942589353409025567502170401)
def q11EdgeS003G032082F04LogP3 : Rat := ((11458799352866357564236785700294236282605718337761623353429931640625 : Rat) / 732136544129787119674339554136765091153787784852425560325326848237815601)
def q11EdgeS003G032082F04LogP4 : Rat := ((258336330540531423339558345509862891703143725253380141504740319757076909604004058837890625 : Rat) / 659866549394620579635459215286469250681362810961066520311554504512937619153661251459845640500801)
def q11EdgeS003G032082F04LogP5 : Rat := ((5824140699387727637777388666801029260073812433641156365941637099877597870855840244675902678461575412750244140625 : Rat) / 594730404459601589119718937018326267967094175047199181926646636733456811518495204195627424872491910703876120770718226001)
def q11EdgeS003G032082F04LogP6 : Rat := ((131304082609250454896104132143299218109964553046416056937019474435543303977124599624250972223603273323755967845822048246860504150390625 : Rat) / 536023919250307722525015429729745531727402703217156941736006826606032455322792008330970119254549994652312756246983879902673823813667556078991201)
theorem q11EdgeS003G032082F04LogH6_exact : hsum (q11EdgeS003G032082F04LogY ^ 2) 6 0 = q11EdgeS003G032082F04LogH6 := by
  have hBridge1 : q11EdgeS003G032082F04LogY = N3.frac (-150149256425) (949362371351) := rfl
  have hInt2 : (949362371351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (949362371351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (901288912137194025565201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-150149256425 : Int) * (-150149256425 : Int) * (901288912137194025565201 : Int) = (22544799204980403780625 : Int) * 949362371351 * 949362371351 := rfl
  have hBridge6 : (q11EdgeS003G032082F04LogY * q11EdgeS003G032082F04LogY) = N3.frac (22544799204980403780625) (901288912137194025565201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082F04LogY ^ 2) = (q11EdgeS003G032082F04LogY * q11EdgeS003G032082F04LogY) := pow_two q11EdgeS003G032082F04LogY
  have hBridge8 : (q11EdgeS003G032082F04LogY ^ 2) = N3.frac (22544799204980403780625) (901288912137194025565201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G032082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G032082F04LogH5_exact : hsum (q11EdgeS003G032082F04LogY ^ 2) 5 1 = q11EdgeS003G032082F04LogH5 := by
  have hBridge1 : q11EdgeS003G032082F04LogY = N3.frac (-150149256425) (949362371351) := rfl
  have hInt2 : (949362371351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (949362371351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (901288912137194025565201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-150149256425 : Int) * (-150149256425 : Int) * (901288912137194025565201 : Int) = (22544799204980403780625 : Int) * 949362371351 * 949362371351 := rfl
  have hBridge6 : (q11EdgeS003G032082F04LogY * q11EdgeS003G032082F04LogY) = N3.frac (22544799204980403780625) (901288912137194025565201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082F04LogY ^ 2) = (q11EdgeS003G032082F04LogY * q11EdgeS003G032082F04LogY) := pow_two q11EdgeS003G032082F04LogY
  have hBridge8 : (q11EdgeS003G032082F04LogY ^ 2) = N3.frac (22544799204980403780625) (901288912137194025565201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (901288912137194025565201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (22544799204980403780625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 901288912137194025565201 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G032082F04LogY ^ 2) * q11EdgeS003G032082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G032082F04LogY ^ 2) * q11EdgeS003G032082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G032082F04LogY ^ 2) * q11EdgeS003G032082F04LogH6)) = q11EdgeS003G032082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082F04LogY ^ 2) 5 0 q11EdgeS003G032082F04LogH6 q11EdgeS003G032082F04LogH5 q11EdgeS003G032082F04LogH6_exact hBridge32
theorem q11EdgeS003G032082F04LogH4_exact : hsum (q11EdgeS003G032082F04LogY ^ 2) 4 2 = q11EdgeS003G032082F04LogH4 := by
  have hBridge1 : q11EdgeS003G032082F04LogY = N3.frac (-150149256425) (949362371351) := rfl
  have hInt2 : (949362371351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (949362371351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (901288912137194025565201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-150149256425 : Int) * (-150149256425 : Int) * (901288912137194025565201 : Int) = (22544799204980403780625 : Int) * 949362371351 * 949362371351 := rfl
  have hBridge6 : (q11EdgeS003G032082F04LogY * q11EdgeS003G032082F04LogY) = N3.frac (22544799204980403780625) (901288912137194025565201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082F04LogY ^ 2) = (q11EdgeS003G032082F04LogY * q11EdgeS003G032082F04LogY) := pow_two q11EdgeS003G032082F04LogY
  have hBridge8 : (q11EdgeS003G032082F04LogY ^ 2) = N3.frac (22544799204980403780625) (901288912137194025565201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082F04LogH4 = N3.frac (10117081226353957915242836) (89227602301582208530954899) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (901288912137194025565201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9914178033509134281217211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (22544799204980403780625 : Int) * (1 : Int) * (9914178033509134281217211 : Int) = (22544799204980403780625 : Int) * 901288912137194025565201 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G032082F04LogY ^ 2) * q11EdgeS003G032082F04LogH5) = N3.frac (22544799204980403780625) (9914178033509134281217211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9914178033509134281217211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (89227602301582208530954899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9914178033509134281217211 + (22544799204980403780625 : Int) * 9) * (89227602301582208530954899 : Int) = (10117081226353957915242836 : Int) * 9 * 9914178033509134281217211 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G032082F04LogY ^ 2) * q11EdgeS003G032082F04LogH5)) = N3.frac (10117081226353957915242836) (89227602301582208530954899) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (89227602301582208530954899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (89227602301582208530954899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10117081226353957915242836 : Int) * 89227602301582208530954899 = (10117081226353957915242836 : Int) * 89227602301582208530954899 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G032082F04LogY ^ 2) * q11EdgeS003G032082F04LogH5)) = q11EdgeS003G032082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082F04LogY ^ 2) 4 1 q11EdgeS003G032082F04LogH5 q11EdgeS003G032082F04LogH4 q11EdgeS003G032082F04LogH5_exact hBridge32
theorem q11EdgeS003G032082F04LogH3_exact : hsum (q11EdgeS003G032082F04LogY ^ 2) 3 3 = q11EdgeS003G032082F04LogH3 := by
  have hBridge1 : q11EdgeS003G032082F04LogY = N3.frac (-150149256425) (949362371351) := rfl
  have hInt2 : (949362371351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (949362371351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (901288912137194025565201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-150149256425 : Int) * (-150149256425 : Int) * (901288912137194025565201 : Int) = (22544799204980403780625 : Int) * 949362371351 * 949362371351 := rfl
  have hBridge6 : (q11EdgeS003G032082F04LogY * q11EdgeS003G032082F04LogY) = N3.frac (22544799204980403780625) (901288912137194025565201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082F04LogY ^ 2) = (q11EdgeS003G032082F04LogY * q11EdgeS003G032082F04LogY) := pow_two q11EdgeS003G032082F04LogY
  have hBridge8 : (q11EdgeS003G032082F04LogY ^ 2) = N3.frac (22544799204980403780625) (901288912137194025565201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082F04LogH3 = N3.frac (82016461564523606709097483087695764877288142837199) (562938940277022529896944214421912454718279004087893) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082F04LogH4 = N3.frac (10117081226353957915242836) (89227602301582208530954899) := rfl
  have hInt19 : (901288912137194025565201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (89227602301582208530954899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (80419848611003218556706316345987493531182714869699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (22544799204980403780625 : Int) * (10117081226353957915242836 : Int) * (80419848611003218556706316345987493531182714869699 : Int) = (228087564788626878913023820244038763729346852500 : Int) * 901288912137194025565201 * 89227602301582208530954899 := rfl
  have hBridge23 : ((q11EdgeS003G032082F04LogY ^ 2) * q11EdgeS003G032082F04LogH4) = N3.frac (228087564788626878913023820244038763729346852500) (80419848611003218556706316345987493531182714869699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (80419848611003218556706316345987493531182714869699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (562938940277022529896944214421912454718279004087893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 80419848611003218556706316345987493531182714869699 + (228087564788626878913023820244038763729346852500 : Int) * 7) * (562938940277022529896944214421912454718279004087893 : Int) = (82016461564523606709097483087695764877288142837199 : Int) * 7 * 80419848611003218556706316345987493531182714869699 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G032082F04LogY ^ 2) * q11EdgeS003G032082F04LogH4)) = N3.frac (82016461564523606709097483087695764877288142837199) (562938940277022529896944214421912454718279004087893) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (562938940277022529896944214421912454718279004087893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (562938940277022529896944214421912454718279004087893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (82016461564523606709097483087695764877288142837199 : Int) * 562938940277022529896944214421912454718279004087893 = (82016461564523606709097483087695764877288142837199 : Int) * 562938940277022529896944214421912454718279004087893 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G032082F04LogY ^ 2) * q11EdgeS003G032082F04LogH4)) = q11EdgeS003G032082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082F04LogY ^ 2) 3 2 q11EdgeS003G032082F04LogH4 q11EdgeS003G032082F04LogH3 q11EdgeS003G032082F04LogH4_exact hBridge32
theorem q11EdgeS003G032082F04LogH2_exact : hsum (q11EdgeS003G032082F04LogY ^ 2) 2 4 = q11EdgeS003G032082F04LogH2 := by
  have hBridge1 : q11EdgeS003G032082F04LogY = N3.frac (-150149256425) (949362371351) := rfl
  have hInt2 : (949362371351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (949362371351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (901288912137194025565201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-150149256425 : Int) * (-150149256425 : Int) * (901288912137194025565201 : Int) = (22544799204980403780625 : Int) * 949362371351 * 949362371351 := rfl
  have hBridge6 : (q11EdgeS003G032082F04LogY * q11EdgeS003G032082F04LogY) = N3.frac (22544799204980403780625) (901288912137194025565201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082F04LogY ^ 2) = (q11EdgeS003G032082F04LogY * q11EdgeS003G032082F04LogY) := pow_two q11EdgeS003G032082F04LogY
  have hBridge8 : (q11EdgeS003G032082F04LogY ^ 2) = N3.frac (22544799204980403780625) (901288912137194025565201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082F04LogH2 = N3.frac (73802264052759766027878054390017277402225351990833142401653551485176222624) (362407589344244624238798079297698720121124953501950652361036789877718722495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082F04LogH3 = N3.frac (82016461564523606709097483087695764877288142837199) (562938940277022529896944214421912454718279004087893) := rfl
  have hInt19 : (901288912137194025565201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (562938940277022529896944214421912454718279004087893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (72481517868848924847759615859539744024224990700390130472207357975543744499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (22544799204980403780625 : Int) * (82016461564523606709097483087695764877288142837199 : Int) * (72481517868848924847759615859539744024224990700390130472207357975543744499 : Int) = (264149236782168236023687706095506675600072258088602385889238701926495625 : Int) * 901288912137194025565201 * 562938940277022529896944214421912454718279004087893 := rfl
  have hBridge23 : ((q11EdgeS003G032082F04LogY ^ 2) * q11EdgeS003G032082F04LogH3) = N3.frac (264149236782168236023687706095506675600072258088602385889238701926495625) (72481517868848924847759615859539744024224990700390130472207357975543744499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (72481517868848924847759615859539744024224990700390130472207357975543744499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (362407589344244624238798079297698720121124953501950652361036789877718722495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 72481517868848924847759615859539744024224990700390130472207357975543744499 + (264149236782168236023687706095506675600072258088602385889238701926495625 : Int) * 5) * (362407589344244624238798079297698720121124953501950652361036789877718722495 : Int) = (73802264052759766027878054390017277402225351990833142401653551485176222624 : Int) * 5 * 72481517868848924847759615859539744024224990700390130472207357975543744499 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G032082F04LogY ^ 2) * q11EdgeS003G032082F04LogH3)) = N3.frac (73802264052759766027878054390017277402225351990833142401653551485176222624) (362407589344244624238798079297698720121124953501950652361036789877718722495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (362407589344244624238798079297698720121124953501950652361036789877718722495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (362407589344244624238798079297698720121124953501950652361036789877718722495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (73802264052759766027878054390017277402225351990833142401653551485176222624 : Int) * 362407589344244624238798079297698720121124953501950652361036789877718722495 = (73802264052759766027878054390017277402225351990833142401653551485176222624 : Int) * 362407589344244624238798079297698720121124953501950652361036789877718722495 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G032082F04LogY ^ 2) * q11EdgeS003G032082F04LogH3)) = q11EdgeS003G032082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082F04LogY ^ 2) 2 3 q11EdgeS003G032082F04LogH3 q11EdgeS003G032082F04LogH2 q11EdgeS003G032082F04LogH3_exact hBridge32
theorem q11EdgeS003G032082F04LogH1_exact : hsum (q11EdgeS003G032082F04LogY ^ 2) 1 5 = q11EdgeS003G032082F04LogH1 := by
  have hBridge1 : q11EdgeS003G032082F04LogY = N3.frac (-150149256425) (949362371351) := rfl
  have hInt2 : (949362371351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (949362371351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (901288912137194025565201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-150149256425 : Int) * (-150149256425 : Int) * (901288912137194025565201 : Int) = (22544799204980403780625 : Int) * 949362371351 * 949362371351 := rfl
  have hBridge6 : (q11EdgeS003G032082F04LogY * q11EdgeS003G032082F04LogY) = N3.frac (22544799204980403780625) (901288912137194025565201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082F04LogY ^ 2) = (q11EdgeS003G032082F04LogY * q11EdgeS003G032082F04LogY) := pow_two q11EdgeS003G032082F04LogY
  have hBridge8 : (q11EdgeS003G032082F04LogY ^ 2) = N3.frac (22544799204980403780625) (901288912137194025565201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082F04LogH1 = N3.frac (22108367574810961569139062426753435733443848685798348361880029012719122243218982666895091388098433) (65326788390067437383910462313360455817454918285145585510843895946780824296212463894524718409579299) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082F04LogH2 = N3.frac (73802264052759766027878054390017277402225351990833142401653551485176222624) (362407589344244624238798079297698720121124953501950652361036789877718722495) := rfl
  have hInt19 : (901288912137194025565201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (362407589344244624238798079297698720121124953501950652361036789877718722495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (65326788390067437383910462313360455817454918285145585510843895946780824296212463894524718409579299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (22544799204980403780625 : Int) * (73802264052759766027878054390017277402225351990833142401653551485176222624 : Int) * (65326788390067437383910462313360455817454918285145585510843895946780824296212463894524718409579299 : Int) = (332771444788482441168908322299950460958875924083153191598730363792180811148161368720185251572000 : Int) * 901288912137194025565201 * 362407589344244624238798079297698720121124953501950652361036789877718722495 := rfl
  have hBridge23 : ((q11EdgeS003G032082F04LogY ^ 2) * q11EdgeS003G032082F04LogH2) = N3.frac (332771444788482441168908322299950460958875924083153191598730363792180811148161368720185251572000) (65326788390067437383910462313360455817454918285145585510843895946780824296212463894524718409579299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (65326788390067437383910462313360455817454918285145585510843895946780824296212463894524718409579299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (65326788390067437383910462313360455817454918285145585510843895946780824296212463894524718409579299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 65326788390067437383910462313360455817454918285145585510843895946780824296212463894524718409579299 + (332771444788482441168908322299950460958875924083153191598730363792180811148161368720185251572000 : Int) * 3) * (65326788390067437383910462313360455817454918285145585510843895946780824296212463894524718409579299 : Int) = (22108367574810961569139062426753435733443848685798348361880029012719122243218982666895091388098433 : Int) * 3 * 65326788390067437383910462313360455817454918285145585510843895946780824296212463894524718409579299 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G032082F04LogY ^ 2) * q11EdgeS003G032082F04LogH2)) = N3.frac (22108367574810961569139062426753435733443848685798348361880029012719122243218982666895091388098433) (65326788390067437383910462313360455817454918285145585510843895946780824296212463894524718409579299) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (65326788390067437383910462313360455817454918285145585510843895946780824296212463894524718409579299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (65326788390067437383910462313360455817454918285145585510843895946780824296212463894524718409579299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22108367574810961569139062426753435733443848685798348361880029012719122243218982666895091388098433 : Int) * 65326788390067437383910462313360455817454918285145585510843895946780824296212463894524718409579299 = (22108367574810961569139062426753435733443848685798348361880029012719122243218982666895091388098433 : Int) * 65326788390067437383910462313360455817454918285145585510843895946780824296212463894524718409579299 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G032082F04LogY ^ 2) * q11EdgeS003G032082F04LogH2)) = q11EdgeS003G032082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082F04LogY ^ 2) 1 4 q11EdgeS003G032082F04LogH2 q11EdgeS003G032082F04LogH1 q11EdgeS003G032082F04LogH2_exact hBridge32
theorem q11EdgeS003G032082F04LogH0_exact : hsum (q11EdgeS003G032082F04LogY ^ 2) 0 6 = q11EdgeS003G032082F04LogH0 := by
  have hBridge1 : q11EdgeS003G032082F04LogY = N3.frac (-150149256425) (949362371351) := rfl
  have hInt2 : (949362371351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (949362371351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (901288912137194025565201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-150149256425 : Int) * (-150149256425 : Int) * (901288912137194025565201 : Int) = (22544799204980403780625 : Int) * 949362371351 * 949362371351 := rfl
  have hBridge6 : (q11EdgeS003G032082F04LogY * q11EdgeS003G032082F04LogY) = N3.frac (22544799204980403780625) (901288912137194025565201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082F04LogY ^ 2) = (q11EdgeS003G032082F04LogY * q11EdgeS003G032082F04LogY) := pow_two q11EdgeS003G032082F04LogY
  have hBridge8 : (q11EdgeS003G032082F04LogY ^ 2) = N3.frac (22544799204980403780625) (901288912137194025565201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082F04LogH0 = N3.frac (59376738749224570026840367519620353214099490321240778379994151757122039269432281743851904737230998259682929871143942634724) (58878310041500557322852174764814300528742323329672719010738017036612224340331025215367115062376699159683735956301104374099) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082F04LogH1 = N3.frac (22108367574810961569139062426753435733443848685798348361880029012719122243218982666895091388098433) (65326788390067437383910462313360455817454918285145585510843895946780824296212463894524718409579299) := rfl
  have hInt19 : (901288912137194025565201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (65326788390067437383910462313360455817454918285145585510843895946780824296212463894524718409579299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (58878310041500557322852174764814300528742323329672719010738017036612224340331025215367115062376699159683735956301104374099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (22544799204980403780625 : Int) * (22108367574810961569139062426753435733443848685798348361880029012719122243218982666895091388098433 : Int) * (58878310041500557322852174764814300528742323329672719010738017036612224340331025215367115062376699159683735956301104374099 : Int) = (498428707724012703988192754806052685357166991568059369256134720509814929101256528484789674854299099999193914842838260625 : Int) * 901288912137194025565201 * 65326788390067437383910462313360455817454918285145585510843895946780824296212463894524718409579299 := rfl
  have hBridge23 : ((q11EdgeS003G032082F04LogY ^ 2) * q11EdgeS003G032082F04LogH1) = N3.frac (498428707724012703988192754806052685357166991568059369256134720509814929101256528484789674854299099999193914842838260625) (58878310041500557322852174764814300528742323329672719010738017036612224340331025215367115062376699159683735956301104374099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (58878310041500557322852174764814300528742323329672719010738017036612224340331025215367115062376699159683735956301104374099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (58878310041500557322852174764814300528742323329672719010738017036612224340331025215367115062376699159683735956301104374099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 58878310041500557322852174764814300528742323329672719010738017036612224340331025215367115062376699159683735956301104374099 + (498428707724012703988192754806052685357166991568059369256134720509814929101256528484789674854299099999193914842838260625 : Int) * 1) * (58878310041500557322852174764814300528742323329672719010738017036612224340331025215367115062376699159683735956301104374099 : Int) = (59376738749224570026840367519620353214099490321240778379994151757122039269432281743851904737230998259682929871143942634724 : Int) * 1 * 58878310041500557322852174764814300528742323329672719010738017036612224340331025215367115062376699159683735956301104374099 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G032082F04LogY ^ 2) * q11EdgeS003G032082F04LogH1)) = N3.frac (59376738749224570026840367519620353214099490321240778379994151757122039269432281743851904737230998259682929871143942634724) (58878310041500557322852174764814300528742323329672719010738017036612224340331025215367115062376699159683735956301104374099) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (58878310041500557322852174764814300528742323329672719010738017036612224340331025215367115062376699159683735956301104374099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (58878310041500557322852174764814300528742323329672719010738017036612224340331025215367115062376699159683735956301104374099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (59376738749224570026840367519620353214099490321240778379994151757122039269432281743851904737230998259682929871143942634724 : Int) * 58878310041500557322852174764814300528742323329672719010738017036612224340331025215367115062376699159683735956301104374099 = (59376738749224570026840367519620353214099490321240778379994151757122039269432281743851904737230998259682929871143942634724 : Int) * 58878310041500557322852174764814300528742323329672719010738017036612224340331025215367115062376699159683735956301104374099 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G032082F04LogY ^ 2) * q11EdgeS003G032082F04LogH1)) = q11EdgeS003G032082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082F04LogY ^ 2) 0 5 q11EdgeS003G032082F04LogH1 q11EdgeS003G032082F04LogH0 q11EdgeS003G032082F04LogH1_exact hBridge32
theorem q11EdgeS003G032082F04LogP0_exact : (q11EdgeS003G032082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G032082F04LogP0 := by
  have hBridge1 : q11EdgeS003G032082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G032082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G032082F04LogP1_exact : (q11EdgeS003G032082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G032082F04LogP1 := by
  have hBridge1 : q11EdgeS003G032082F04LogP1 = N3.frac (22544799204980403780625) (901288912137194025565201) := rfl
  have hBridge2 : q11EdgeS003G032082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G032082F04LogY = N3.frac (-150149256425) (949362371351) := rfl
  have hInt4 : (949362371351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (949362371351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (901288912137194025565201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-150149256425 : Int) * (-150149256425 : Int) * (901288912137194025565201 : Int) = (22544799204980403780625 : Int) * 949362371351 * 949362371351 := rfl
  have hBridge8 : (q11EdgeS003G032082F04LogY * q11EdgeS003G032082F04LogY) = N3.frac (22544799204980403780625) (901288912137194025565201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082F04LogY ^ 2) = (q11EdgeS003G032082F04LogY * q11EdgeS003G032082F04LogY) := pow_two q11EdgeS003G032082F04LogY
  have hBridge10 : (q11EdgeS003G032082F04LogY ^ 2) = N3.frac (22544799204980403780625) (901288912137194025565201) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (901288912137194025565201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (901288912137194025565201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (22544799204980403780625 : Int) * (901288912137194025565201 : Int) = (22544799204980403780625 : Int) * 1 * 901288912137194025565201 := rfl
  have hBridge15 : (q11EdgeS003G032082F04LogP0 * (q11EdgeS003G032082F04LogY ^ 2)) = N3.frac (22544799204980403780625) (901288912137194025565201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (901288912137194025565201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (901288912137194025565201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22544799204980403780625 : Int) * 901288912137194025565201 = (22544799204980403780625 : Int) * 901288912137194025565201 := rfl
  have hBridge19 : (q11EdgeS003G032082F04LogP0 * (q11EdgeS003G032082F04LogY ^ 2)) = q11EdgeS003G032082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082F04LogY ^ 2) 0 q11EdgeS003G032082F04LogP0 q11EdgeS003G032082F04LogP1 q11EdgeS003G032082F04LogP0_exact hBridge19
theorem q11EdgeS003G032082F04LogP2_exact : (q11EdgeS003G032082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G032082F04LogP2 := by
  have hBridge1 : q11EdgeS003G032082F04LogP2 = N3.frac (508267971192885046363027372818063793125390625) (812321703141446652087942589353409025567502170401) := rfl
  have hBridge2 : q11EdgeS003G032082F04LogP1 = N3.frac (22544799204980403780625) (901288912137194025565201) := rfl
  have hBridge3 : q11EdgeS003G032082F04LogY = N3.frac (-150149256425) (949362371351) := rfl
  have hInt4 : (949362371351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (949362371351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (901288912137194025565201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-150149256425 : Int) * (-150149256425 : Int) * (901288912137194025565201 : Int) = (22544799204980403780625 : Int) * 949362371351 * 949362371351 := rfl
  have hBridge8 : (q11EdgeS003G032082F04LogY * q11EdgeS003G032082F04LogY) = N3.frac (22544799204980403780625) (901288912137194025565201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082F04LogY ^ 2) = (q11EdgeS003G032082F04LogY * q11EdgeS003G032082F04LogY) := pow_two q11EdgeS003G032082F04LogY
  have hBridge10 : (q11EdgeS003G032082F04LogY ^ 2) = N3.frac (22544799204980403780625) (901288912137194025565201) := hBridge9.trans hBridge8
  have hInt11 : (901288912137194025565201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (901288912137194025565201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (812321703141446652087942589353409025567502170401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22544799204980403780625 : Int) * (22544799204980403780625 : Int) * (812321703141446652087942589353409025567502170401 : Int) = (508267971192885046363027372818063793125390625 : Int) * 901288912137194025565201 * 901288912137194025565201 := rfl
  have hBridge15 : (q11EdgeS003G032082F04LogP1 * (q11EdgeS003G032082F04LogY ^ 2)) = N3.frac (508267971192885046363027372818063793125390625) (812321703141446652087942589353409025567502170401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (812321703141446652087942589353409025567502170401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (812321703141446652087942589353409025567502170401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (508267971192885046363027372818063793125390625 : Int) * 812321703141446652087942589353409025567502170401 = (508267971192885046363027372818063793125390625 : Int) * 812321703141446652087942589353409025567502170401 := rfl
  have hBridge19 : (q11EdgeS003G032082F04LogP1 * (q11EdgeS003G032082F04LogY ^ 2)) = q11EdgeS003G032082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082F04LogY ^ 2) 1 q11EdgeS003G032082F04LogP1 q11EdgeS003G032082F04LogP2 q11EdgeS003G032082F04LogP1_exact hBridge19
theorem q11EdgeS003G032082F04LogP3_exact : (q11EdgeS003G032082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G032082F04LogP3 := by
  have hBridge1 : q11EdgeS003G032082F04LogP3 = N3.frac (11458799352866357564236785700294236282605718337761623353429931640625) (732136544129787119674339554136765091153787784852425560325326848237815601) := rfl
  have hBridge2 : q11EdgeS003G032082F04LogP2 = N3.frac (508267971192885046363027372818063793125390625) (812321703141446652087942589353409025567502170401) := rfl
  have hBridge3 : q11EdgeS003G032082F04LogY = N3.frac (-150149256425) (949362371351) := rfl
  have hInt4 : (949362371351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (949362371351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (901288912137194025565201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-150149256425 : Int) * (-150149256425 : Int) * (901288912137194025565201 : Int) = (22544799204980403780625 : Int) * 949362371351 * 949362371351 := rfl
  have hBridge8 : (q11EdgeS003G032082F04LogY * q11EdgeS003G032082F04LogY) = N3.frac (22544799204980403780625) (901288912137194025565201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082F04LogY ^ 2) = (q11EdgeS003G032082F04LogY * q11EdgeS003G032082F04LogY) := pow_two q11EdgeS003G032082F04LogY
  have hBridge10 : (q11EdgeS003G032082F04LogY ^ 2) = N3.frac (22544799204980403780625) (901288912137194025565201) := hBridge9.trans hBridge8
  have hInt11 : (812321703141446652087942589353409025567502170401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (901288912137194025565201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (732136544129787119674339554136765091153787784852425560325326848237815601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (508267971192885046363027372818063793125390625 : Int) * (22544799204980403780625 : Int) * (732136544129787119674339554136765091153787784852425560325326848237815601 : Int) = (11458799352866357564236785700294236282605718337761623353429931640625 : Int) * 812321703141446652087942589353409025567502170401 * 901288912137194025565201 := rfl
  have hBridge15 : (q11EdgeS003G032082F04LogP2 * (q11EdgeS003G032082F04LogY ^ 2)) = N3.frac (11458799352866357564236785700294236282605718337761623353429931640625) (732136544129787119674339554136765091153787784852425560325326848237815601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (732136544129787119674339554136765091153787784852425560325326848237815601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (732136544129787119674339554136765091153787784852425560325326848237815601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11458799352866357564236785700294236282605718337761623353429931640625 : Int) * 732136544129787119674339554136765091153787784852425560325326848237815601 = (11458799352866357564236785700294236282605718337761623353429931640625 : Int) * 732136544129787119674339554136765091153787784852425560325326848237815601 := rfl
  have hBridge19 : (q11EdgeS003G032082F04LogP2 * (q11EdgeS003G032082F04LogY ^ 2)) = q11EdgeS003G032082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082F04LogY ^ 2) 2 q11EdgeS003G032082F04LogP2 q11EdgeS003G032082F04LogP3 q11EdgeS003G032082F04LogP2_exact hBridge19
theorem q11EdgeS003G032082F04LogP4_exact : (q11EdgeS003G032082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G032082F04LogP4 := by
  have hBridge1 : q11EdgeS003G032082F04LogP4 = N3.frac (258336330540531423339558345509862891703143725253380141504740319757076909604004058837890625) (659866549394620579635459215286469250681362810961066520311554504512937619153661251459845640500801) := rfl
  have hBridge2 : q11EdgeS003G032082F04LogP3 = N3.frac (11458799352866357564236785700294236282605718337761623353429931640625) (732136544129787119674339554136765091153787784852425560325326848237815601) := rfl
  have hBridge3 : q11EdgeS003G032082F04LogY = N3.frac (-150149256425) (949362371351) := rfl
  have hInt4 : (949362371351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (949362371351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (901288912137194025565201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-150149256425 : Int) * (-150149256425 : Int) * (901288912137194025565201 : Int) = (22544799204980403780625 : Int) * 949362371351 * 949362371351 := rfl
  have hBridge8 : (q11EdgeS003G032082F04LogY * q11EdgeS003G032082F04LogY) = N3.frac (22544799204980403780625) (901288912137194025565201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082F04LogY ^ 2) = (q11EdgeS003G032082F04LogY * q11EdgeS003G032082F04LogY) := pow_two q11EdgeS003G032082F04LogY
  have hBridge10 : (q11EdgeS003G032082F04LogY ^ 2) = N3.frac (22544799204980403780625) (901288912137194025565201) := hBridge9.trans hBridge8
  have hInt11 : (732136544129787119674339554136765091153787784852425560325326848237815601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (901288912137194025565201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (659866549394620579635459215286469250681362810961066520311554504512937619153661251459845640500801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11458799352866357564236785700294236282605718337761623353429931640625 : Int) * (22544799204980403780625 : Int) * (659866549394620579635459215286469250681362810961066520311554504512937619153661251459845640500801 : Int) = (258336330540531423339558345509862891703143725253380141504740319757076909604004058837890625 : Int) * 732136544129787119674339554136765091153787784852425560325326848237815601 * 901288912137194025565201 := rfl
  have hBridge15 : (q11EdgeS003G032082F04LogP3 * (q11EdgeS003G032082F04LogY ^ 2)) = N3.frac (258336330540531423339558345509862891703143725253380141504740319757076909604004058837890625) (659866549394620579635459215286469250681362810961066520311554504512937619153661251459845640500801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (659866549394620579635459215286469250681362810961066520311554504512937619153661251459845640500801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (659866549394620579635459215286469250681362810961066520311554504512937619153661251459845640500801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (258336330540531423339558345509862891703143725253380141504740319757076909604004058837890625 : Int) * 659866549394620579635459215286469250681362810961066520311554504512937619153661251459845640500801 = (258336330540531423339558345509862891703143725253380141504740319757076909604004058837890625 : Int) * 659866549394620579635459215286469250681362810961066520311554504512937619153661251459845640500801 := rfl
  have hBridge19 : (q11EdgeS003G032082F04LogP3 * (q11EdgeS003G032082F04LogY ^ 2)) = q11EdgeS003G032082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082F04LogY ^ 2) 3 q11EdgeS003G032082F04LogP3 q11EdgeS003G032082F04LogP4 q11EdgeS003G032082F04LogP3_exact hBridge19
theorem q11EdgeS003G032082F04LogP5_exact : (q11EdgeS003G032082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G032082F04LogP5 := by
  have hBridge1 : q11EdgeS003G032082F04LogP5 = N3.frac (5824140699387727637777388666801029260073812433641156365941637099877597870855840244675902678461575412750244140625) (594730404459601589119718937018326267967094175047199181926646636733456811518495204195627424872491910703876120770718226001) := rfl
  have hBridge2 : q11EdgeS003G032082F04LogP4 = N3.frac (258336330540531423339558345509862891703143725253380141504740319757076909604004058837890625) (659866549394620579635459215286469250681362810961066520311554504512937619153661251459845640500801) := rfl
  have hBridge3 : q11EdgeS003G032082F04LogY = N3.frac (-150149256425) (949362371351) := rfl
  have hInt4 : (949362371351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (949362371351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (901288912137194025565201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-150149256425 : Int) * (-150149256425 : Int) * (901288912137194025565201 : Int) = (22544799204980403780625 : Int) * 949362371351 * 949362371351 := rfl
  have hBridge8 : (q11EdgeS003G032082F04LogY * q11EdgeS003G032082F04LogY) = N3.frac (22544799204980403780625) (901288912137194025565201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082F04LogY ^ 2) = (q11EdgeS003G032082F04LogY * q11EdgeS003G032082F04LogY) := pow_two q11EdgeS003G032082F04LogY
  have hBridge10 : (q11EdgeS003G032082F04LogY ^ 2) = N3.frac (22544799204980403780625) (901288912137194025565201) := hBridge9.trans hBridge8
  have hInt11 : (659866549394620579635459215286469250681362810961066520311554504512937619153661251459845640500801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (901288912137194025565201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (594730404459601589119718937018326267967094175047199181926646636733456811518495204195627424872491910703876120770718226001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (258336330540531423339558345509862891703143725253380141504740319757076909604004058837890625 : Int) * (22544799204980403780625 : Int) * (594730404459601589119718937018326267967094175047199181926646636733456811518495204195627424872491910703876120770718226001 : Int) = (5824140699387727637777388666801029260073812433641156365941637099877597870855840244675902678461575412750244140625 : Int) * 659866549394620579635459215286469250681362810961066520311554504512937619153661251459845640500801 * 901288912137194025565201 := rfl
  have hBridge15 : (q11EdgeS003G032082F04LogP4 * (q11EdgeS003G032082F04LogY ^ 2)) = N3.frac (5824140699387727637777388666801029260073812433641156365941637099877597870855840244675902678461575412750244140625) (594730404459601589119718937018326267967094175047199181926646636733456811518495204195627424872491910703876120770718226001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (594730404459601589119718937018326267967094175047199181926646636733456811518495204195627424872491910703876120770718226001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (594730404459601589119718937018326267967094175047199181926646636733456811518495204195627424872491910703876120770718226001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5824140699387727637777388666801029260073812433641156365941637099877597870855840244675902678461575412750244140625 : Int) * 594730404459601589119718937018326267967094175047199181926646636733456811518495204195627424872491910703876120770718226001 = (5824140699387727637777388666801029260073812433641156365941637099877597870855840244675902678461575412750244140625 : Int) * 594730404459601589119718937018326267967094175047199181926646636733456811518495204195627424872491910703876120770718226001 := rfl
  have hBridge19 : (q11EdgeS003G032082F04LogP4 * (q11EdgeS003G032082F04LogY ^ 2)) = q11EdgeS003G032082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082F04LogY ^ 2) 4 q11EdgeS003G032082F04LogP4 q11EdgeS003G032082F04LogP5 q11EdgeS003G032082F04LogP4_exact hBridge19
theorem q11EdgeS003G032082F04LogP6_exact : (q11EdgeS003G032082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G032082F04LogP6 := by
  have hBridge1 : q11EdgeS003G032082F04LogP6 = N3.frac (131304082609250454896104132143299218109964553046416056937019474435543303977124599624250972223603273323755967845822048246860504150390625) (536023919250307722525015429729745531727402703217156941736006826606032455322792008330970119254549994652312756246983879902673823813667556078991201) := rfl
  have hBridge2 : q11EdgeS003G032082F04LogP5 = N3.frac (5824140699387727637777388666801029260073812433641156365941637099877597870855840244675902678461575412750244140625) (594730404459601589119718937018326267967094175047199181926646636733456811518495204195627424872491910703876120770718226001) := rfl
  have hBridge3 : q11EdgeS003G032082F04LogY = N3.frac (-150149256425) (949362371351) := rfl
  have hInt4 : (949362371351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (949362371351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (901288912137194025565201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-150149256425 : Int) * (-150149256425 : Int) * (901288912137194025565201 : Int) = (22544799204980403780625 : Int) * 949362371351 * 949362371351 := rfl
  have hBridge8 : (q11EdgeS003G032082F04LogY * q11EdgeS003G032082F04LogY) = N3.frac (22544799204980403780625) (901288912137194025565201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082F04LogY ^ 2) = (q11EdgeS003G032082F04LogY * q11EdgeS003G032082F04LogY) := pow_two q11EdgeS003G032082F04LogY
  have hBridge10 : (q11EdgeS003G032082F04LogY ^ 2) = N3.frac (22544799204980403780625) (901288912137194025565201) := hBridge9.trans hBridge8
  have hInt11 : (594730404459601589119718937018326267967094175047199181926646636733456811518495204195627424872491910703876120770718226001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (901288912137194025565201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (536023919250307722525015429729745531727402703217156941736006826606032455322792008330970119254549994652312756246983879902673823813667556078991201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5824140699387727637777388666801029260073812433641156365941637099877597870855840244675902678461575412750244140625 : Int) * (22544799204980403780625 : Int) * (536023919250307722525015429729745531727402703217156941736006826606032455322792008330970119254549994652312756246983879902673823813667556078991201 : Int) = (131304082609250454896104132143299218109964553046416056937019474435543303977124599624250972223603273323755967845822048246860504150390625 : Int) * 594730404459601589119718937018326267967094175047199181926646636733456811518495204195627424872491910703876120770718226001 * 901288912137194025565201 := rfl
  have hBridge15 : (q11EdgeS003G032082F04LogP5 * (q11EdgeS003G032082F04LogY ^ 2)) = N3.frac (131304082609250454896104132143299218109964553046416056937019474435543303977124599624250972223603273323755967845822048246860504150390625) (536023919250307722525015429729745531727402703217156941736006826606032455322792008330970119254549994652312756246983879902673823813667556078991201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (536023919250307722525015429729745531727402703217156941736006826606032455322792008330970119254549994652312756246983879902673823813667556078991201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (536023919250307722525015429729745531727402703217156941736006826606032455322792008330970119254549994652312756246983879902673823813667556078991201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (131304082609250454896104132143299218109964553046416056937019474435543303977124599624250972223603273323755967845822048246860504150390625 : Int) * 536023919250307722525015429729745531727402703217156941736006826606032455322792008330970119254549994652312756246983879902673823813667556078991201 = (131304082609250454896104132143299218109964553046416056937019474435543303977124599624250972223603273323755967845822048246860504150390625 : Int) * 536023919250307722525015429729745531727402703217156941736006826606032455322792008330970119254549994652312756246983879902673823813667556078991201 := rfl
  have hBridge19 : (q11EdgeS003G032082F04LogP5 * (q11EdgeS003G032082F04LogY ^ 2)) = q11EdgeS003G032082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082F04LogY ^ 2) 5 q11EdgeS003G032082F04LogP5 q11EdgeS003G032082F04LogP6 q11EdgeS003G032082F04LogP5_exact hBridge19
def q11EdgeS003G032082F04LogPositive : QI := ⟨((4222002973317 : Rat) / 1099511627776), ((4222002973495 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G032082F04LogPositive_exact : logPos q11EdgeS003G032082F04LogArgument q11EdgeS003G032082F04LogK = q11EdgeS003G032082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G032082F04LogArgument q11EdgeS003G032082F04LogK q11EdgeS003G032082F04LogDown q11EdgeS003G032082F04LogUp q11EdgeS003G032082F04LogY q11EdgeS003G032082F04LogH0 q11EdgeS003G032082F04LogP6 q11EdgeS003G032082F04LogPositive
    q11EdgeS003G032082F04LogDown_exact q11EdgeS003G032082F04LogUp_exact q11EdgeS003G032082F04LogY_exact q11EdgeS003G032082F04LogH0_exact q11EdgeS003G032082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082F04LogDown = N3.frac (399606557463) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G032082F04LogUp = N3.frac (799213114927) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G032082F04LogY = N3.frac (-150149256425) (949362371351) := rfl
  have hBridge7 : q11EdgeS003G032082F04LogH0 = N3.frac (59376738749224570026840367519620353214099490321240778379994151757122039269432281743851904737230998259682929871143942634724) (58878310041500557322852174764814300528742323329672719010738017036612224340331025215367115062376699159683735956301104374099) := rfl
  have hBridge8 : q11EdgeS003G032082F04LogP6 = N3.frac (131304082609250454896104132143299218109964553046416056937019474435543303977124599624250972223603273323755967845822048246860504150390625) (536023919250307722525015429729745531727402703217156941736006826606032455322792008330970119254549994652312756246983879902673823813667556078991201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (399606557463 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399606557462 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G032082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (949362371351 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 949362371350 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-150149256425 : Int) * 1 < (0 : Int) * 949362371351 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 150149256424 rfl
  have hBridge16 : q11EdgeS003G032082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G032082F04LogY) = N3.frac (150149256425) (949362371351) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-150149256425) (949362371351))
  have hInt18 : (949362371351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (58878310041500557322852174764814300528742323329672719010738017036612224340331025215367115062376699159683735956301104374099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (55896852042138364322411048737551585067123185209895262662766142686485619087171463766777899841641613396285280582660960159174785264037749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-150149256425 : Int) * (59376738749224570026840367519620353214099490321240778379994151757122039269432281743851904737230998259682929871143942634724 : Int) * (55896852042138364322411048737551585067123185209895262662766142686485619087171463766777899841641613396285280582660960159174785264037749 : Int) = (-8915373172137553734870423475244717633392897297705787257144337982180481394284907335730465811615169402151860976417684050746663985101700 : Int) * 949362371351 * 58878310041500557322852174764814300528742323329672719010738017036612224340331025215367115062376699159683735956301104374099 := rfl
  have hBridge22 : (q11EdgeS003G032082F04LogY * q11EdgeS003G032082F04LogH0) = N3.frac (-8915373172137553734870423475244717633392897297705787257144337982180481394284907335730465811615169402151860976417684050746663985101700) (55896852042138364322411048737551585067123185209895262662766142686485619087171463766777899841641613396285280582660960159174785264037749) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (55896852042138364322411048737551585067123185209895262662766142686485619087171463766777899841641613396285280582660960159174785264037749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55896852042138364322411048737551585067123185209895262662766142686485619087171463766777899841641613396285280582660960159174785264037749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-8915373172137553734870423475244717633392897297705787257144337982180481394284907335730465811615169402151860976417684050746663985101700 : Int) * (55896852042138364322411048737551585067123185209895262662766142686485619087171463766777899841641613396285280582660960159174785264037749 : Int) = (-17830746344275107469740846950489435266785794595411574514288675964360962788569814671460931623230338804303721952835368101493327970203400 : Int) * 1 * 55896852042138364322411048737551585067123185209895262662766142686485619087171463766777899841641613396285280582660960159174785264037749 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G032082F04LogY * q11EdgeS003G032082F04LogH0)) = N3.frac (-17830746344275107469740846950489435266785794595411574514288675964360962788569814671460931623230338804303721952835368101493327970203400) (55896852042138364322411048737551585067123185209895262662766142686485619087171463766777899841641613396285280582660960159174785264037749) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (949362371351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (536023919250307722525015429729745531727402703217156941736006826606032455322792008330970119254549994652312756246983879902673823813667556078991201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (508880939080329077592816765786095523062523437634367790914826383528227250826914783187241540069822847319504007027143455265873012461218205403523862053223482551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (150149256425 : Int) * (131304082609250454896104132143299218109964553046416056937019474435543303977124599624250972223603273323755967845822048246860504150390625 : Int) * (508880939080329077592816765786095523062523437634367790914826383528227250826914783187241540069822847319504007027143455265873012461218205403523862053223482551 : Int) = (19715210369345729629243036070686319145495071523026839460273937142241123683053003843157117876957360323757996860206389587136579538881778717041015625 : Int) * 949362371351 * 536023919250307722525015429729745531727402703217156941736006826606032455322792008330970119254549994652312756246983879902673823813667556078991201 := rfl
  have hBridge32 : ((-q11EdgeS003G032082F04LogY) * q11EdgeS003G032082F04LogP6) = N3.frac (19715210369345729629243036070686319145495071523026839460273937142241123683053003843157117876957360323757996860206389587136579538881778717041015625) (508880939080329077592816765786095523062523437634367790914826383528227250826914783187241540069822847319504007027143455265873012461218205403523862053223482551) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (949362371351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (949362371351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (901288912137194025565201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-150149256425 : Int) * (-150149256425 : Int) * (901288912137194025565201 : Int) = (22544799204980403780625 : Int) * 949362371351 * 949362371351 := rfl
  have hBridge37 : (q11EdgeS003G032082F04LogY * q11EdgeS003G032082F04LogY) = N3.frac (22544799204980403780625) (901288912137194025565201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G032082F04LogY ^ 2) = (q11EdgeS003G032082F04LogY * q11EdgeS003G032082F04LogY) := pow_two q11EdgeS003G032082F04LogY
  have hBridge39 : (q11EdgeS003G032082F04LogY ^ 2) = N3.frac (22544799204980403780625) (901288912137194025565201) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (901288912137194025565201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (901288912137194025565201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 901288912137194025565201 - (22544799204980403780625 : Int) * 1) * (901288912137194025565201 : Int) = (878744112932213621784576 : Int) * 1 * 901288912137194025565201 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G032082F04LogY ^ 2)) = N3.frac (878744112932213621784576) (901288912137194025565201) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (508880939080329077592816765786095523062523437634367790914826383528227250826914783187241540069822847319504007027143455265873012461218205403523862053223482551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (901288912137194025565201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (496151814782546165921090469673669224188505419655622738836288257732759728226268428460084713781851152086884904433033008738471809226064704042572478780775858176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (878744112932213621784576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (19715210369345729629243036070686319145495071523026839460273937142241123683053003843157117876957360323757996860206389587136579538881778717041015625 : Int) * 901288912137194025565201 * (496151814782546165921090469673669224188505419655622738836288257732759728226268428460084713781851152086884904433033008738471809226064704042572478780775858176 : Int) = (19715210369345729629243036070686319145495071523026839460273937142241123683053003843157117876957360323757996860206389587136579538881778717041015625 : Int) * 508880939080329077592816765786095523062523437634367790914826383528227250826914783187241540069822847319504007027143455265873012461218205403523862053223482551 * (878744112932213621784576 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G032082F04LogY) * q11EdgeS003G032082F04LogP6) / ((1 : Rat) - (q11EdgeS003G032082F04LogY ^ 2))) = N3.frac (19715210369345729629243036070686319145495071523026839460273937142241123683053003843157117876957360323757996860206389587136579538881778717041015625) (496151814782546165921090469673669224188505419655622738836288257732759728226268428460084713781851152086884904433033008738471809226064704042572478780775858176) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (496151814782546165921090469673669224188505419655622738836288257732759728226268428460084713781851152086884904433033008738471809226064704042572478780775858176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (248075907391273082960545234836834612094252709827811369418144128866379864113134214230042356890925576043442452216516504369235904613032352021286239390387929088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (19715210369345729629243036070686319145495071523026839460273937142241123683053003843157117876957360323757996860206389587136579538881778717041015625 : Int) * (248075907391273082960545234836834612094252709827811369418144128866379864113134214230042356890925576043442452216516504369235904613032352021286239390387929088 : Int) = (19715210369345729629243036070686319145495071523026839460273937142241123683053003843157117876957360323757996860206389587136579538881778717041015625 : Int) * 1 * 496151814782546165921090469673669224188505419655622738836288257732759728226268428460084713781851152086884904433033008738471809226064704042572478780775858176 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G032082F04LogY) * q11EdgeS003G032082F04LogP6) / ((1 : Rat) - (q11EdgeS003G032082F04LogY ^ 2)))) = N3.frac (19715210369345729629243036070686319145495071523026839460273937142241123683053003843157117876957360323757996860206389587136579538881778717041015625) (248075907391273082960545234836834612094252709827811369418144128866379864113134214230042356890925576043442452216516504369235904613032352021286239390387929088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS003G032082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS003G032082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G032082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G032082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((799213114927 : Int) * 549755813888 - (399606557463 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G032082F04LogUp - q11EdgeS003G032082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (799213114926 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (399606557463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (799213114926 : Int) = (1 : Int) * 1099511627776 * (399606557463 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G032082F04LogUp - q11EdgeS003G032082F04LogDown) / q11EdgeS003G032082F04LogDown) = N3.frac (1) (799213114926) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (55896852042138364322411048737551585067123185209895262662766142686485619087171463766777899841641613396285280582660960159174785264037749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (248075907391273082960545234836834612094252709827811369418144128866379864113134214230042356890925576043442452216516504369235904613032352021286239390387929088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2728834981304003912565997583205180733036779808105925063599585417530178505244476356530465925800181336477866974381681548061594950743355872234148633294267219968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-17830746344275107469740846950489435266785794595411574514288675964360962788569814671460931623230338804303721952835368101493327970203400 : Int) * 248075907391273082960545234836834612094252709827811369418144128866379864113134214230042356890925576043442452216516504369235904613032352021286239390387929088 - (19715210369345729629243036070686319145495071523026839460273937142241123683053003843157117876957360323757996860206389587136579538881778717041015625 : Int) * 55896852042138364322411048737551585067123185209895262662766142686485619087171463766777899841641613396285280582660960159174785264037749) * (2728834981304003912565997583205180733036779808105925063599585417530178505244476356530465925800181336477866974381681548061594950743355872234148633294267219968 : Int) = (-870481299062386215502846004920173193688389792560558514314685196047686210745873352128632997215546851549203722938203007000888453832385804395584060668656880675 : Int) * 55896852042138364322411048737551585067123185209895262662766142686485619087171463766777899841641613396285280582660960159174785264037749 * 248075907391273082960545234836834612094252709827811369418144128866379864113134214230042356890925576043442452216516504369235904613032352021286239390387929088 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G032082F04LogY * q11EdgeS003G032082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G032082F04LogY) * q11EdgeS003G032082F04LogP6) / ((1 : Rat) - (q11EdgeS003G032082F04LogY ^ 2))))) = N3.frac (-870481299062386215502846004920173193688389792560558514314685196047686210745873352128632997215546851549203722938203007000888453832385804395584060668656880675) (2728834981304003912565997583205180733036779808105925063599585417530178505244476356530465925800181336477866974381681548061594950743355872234148633294267219968) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G032082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2728834981304003912565997583205180733036779808105925063599585417530178505244476356530465925800181336477866974381681548061594950743355872234148633294267219968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1301209917690278965266226569750395170706167129567110568809311589016999485609281709923966372394648235548909651938286565810010409709623275868486706397184000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-870481299062386215502846004920173193688389792560558514314685196047686210745873352128632997215546851549203722938203007000888453832385804395584060668656880675 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 2728834981304003912565997583205180733036779808105925063599585417530178505244476356530465925800181336477866974381681548061594950743355872234148633294267219968) * (1301209917690278965266226569750395170706167129567110568809311589016999485609281709923966372394648235548909651938286565810010409709623275868486706397184000000000000000000000 : Int) = (4996502085668059387420131689533816295741493958474607154171264199553976119311433918396060214155634917314782830200868948380748417255519105276459768655090987543921518527780993 : Int) * 2728834981304003912565997583205180733036779808105925063599585417530178505244476356530465925800181336477866974381681548061594950743355872234148633294267219968 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G032082F04LogY * q11EdgeS003G032082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G032082F04LogY) * q11EdgeS003G032082F04LogP6) / ((1 : Rat) - (q11EdgeS003G032082F04LogY ^ 2))))) + ((q11EdgeS003G032082F04LogK : Rat) * L2.lo)) = N3.frac (4996502085668059387420131689533816295741493958474607154171264199553976119311433918396060214155634917314782830200868948380748417255519105276459768655090987543921518527780993) (1301209917690278965266226569750395170706167129567110568809311589016999485609281709923966372394648235548909651938286565810010409709623275868486706397184000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (55896852042138364322411048737551585067123185209895262662766142686485619087171463766777899841641613396285280582660960159174785264037749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (248075907391273082960545234836834612094252709827811369418144128866379864113134214230042356890925576043442452216516504369235904613032352021286239390387929088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2728834981304003912565997583205180733036779808105925063599585417530178505244476356530465925800181336477866974381681548061594950743355872234148633294267219968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-17830746344275107469740846950489435266785794595411574514288675964360962788569814671460931623230338804303721952835368101493327970203400 : Int) * 248075907391273082960545234836834612094252709827811369418144128866379864113134214230042356890925576043442452216516504369235904613032352021286239390387929088 + (19715210369345729629243036070686319145495071523026839460273937142241123683053003843157117876957360323757996860206389587136579538881778717041015625 : Int) * 55896852042138364322411048737551585067123185209895262662766142686485619087171463766777899841641613396285280582660960159174785264037749) * (2728834981304003912565997583205180733036779808105925063599585417530178505244476356530465925800181336477866974381681548061594950743355872234148633294267219968 : Int) = (-870481298628651587377239953076826400133290771359666940808094727921659593616568631101466912666090258256141795815527076076347882915381054540184928893754536925 : Int) * 55896852042138364322411048737551585067123185209895262662766142686485619087171463766777899841641613396285280582660960159174785264037749 * 248075907391273082960545234836834612094252709827811369418144128866379864113134214230042356890925576043442452216516504369235904613032352021286239390387929088 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G032082F04LogY * q11EdgeS003G032082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G032082F04LogY) * q11EdgeS003G032082F04LogP6) / ((1 : Rat) - (q11EdgeS003G032082F04LogY ^ 2))))) = N3.frac (-870481298628651587377239953076826400133290771359666940808094727921659593616568631101466912666090258256141795815527076076347882915381054540184928893754536925) (2728834981304003912565997583205180733036779808105925063599585417530178505244476356530465925800181336477866974381681548061594950743355872234148633294267219968) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2728834981304003912565997583205180733036779808105925063599585417530178505244476356530465925800181336477866974381681548061594950743355872234148633294267219968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (799213114926 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (909611660434667970855332527735060244345593269368641687866528472510059501748158785510155308600060445492622324793893849353864983581118624078049544431422406656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-870481298628651587377239953076826400133290771359666940808094727921659593616568631101466912666090258256141795815527076076347882915381054540184928893754536925 : Int) * 799213114926 + (1 : Int) * 2728834981304003912565997583205180733036779808105925063599585417530178505244476356530465925800181336477866974381681548061594950743355872234148633294267219968) * (909611660434667970855332527735060244345593269368641687866528472510059501748158785510155308600060445492622324793893849353864983581118624078049544431422406656 : Int) = (-290160432875079061740998395790424498276385949469631173832482652483649326063077719984204693270811075472685301142705904680910212119457733879940209569079273119 : Int) * 2728834981304003912565997583205180733036779808105925063599585417530178505244476356530465925800181336477866974381681548061594950743355872234148633294267219968 * 799213114926 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G032082F04LogY * q11EdgeS003G032082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G032082F04LogY) * q11EdgeS003G032082F04LogP6) / ((1 : Rat) - (q11EdgeS003G032082F04LogY ^ 2))))) + ((q11EdgeS003G032082F04LogUp - q11EdgeS003G032082F04LogDown) / q11EdgeS003G032082F04LogDown)) = N3.frac (-290160432875079061740998395790424498276385949469631173832482652483649326063077719984204693270811075472685301142705904680910212119457733879940209569079273119) (909611660434667970855332527735060244345593269368641687866528472510059501748158785510155308600060445492622324793893849353864983581118624078049544431422406656) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G032082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (909611660434667970855332527735060244345593269368641687866528472510059501748158785510155308600060445492622324793893849353864983581118624078049544431422406656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (433736639230092988422075523250131723568722376522370189603103863005666495203093903307988790798216078516303217312762188603336803236541091956162235465728000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-290160432875079061740998395790424498276385949469631173832482652483649326063077719984204693270811075472685301142705904680910212119457733879940209569079273119 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 909611660434667970855332527735060244345593269368641687866528472510059501748158785510155308600060445492622324793893849353864983581118624078049544431422406656) * (433736639230092988422075523250131723568722376522370189603103863005666495203093903307988790798216078516303217312762188603336803236541091956162235465728000000000000000000000 : Int) = (1665500695292169429579278284773182175092934523845328556664789990753872221232167874894672148811260630510149329024362420687931112299688513233323281354974201720732846613460949 : Int) * 909611660434667970855332527735060244345593269368641687866528472510059501748158785510155308600060445492622324793893849353864983581118624078049544431422406656 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G032082F04LogY * q11EdgeS003G032082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G032082F04LogY) * q11EdgeS003G032082F04LogP6) / ((1 : Rat) - (q11EdgeS003G032082F04LogY ^ 2))))) + ((q11EdgeS003G032082F04LogUp - q11EdgeS003G032082F04LogDown) / q11EdgeS003G032082F04LogDown)) + ((q11EdgeS003G032082F04LogK : Rat) * L2.hi)) = N3.frac (1665500695292169429579278284773182175092934523845328556664789990753872221232167874894672148811260630510149329024362420687931112299688513233323281354974201720732846613460949) (433736639230092988422075523250131723568722376522370189603103863005666495203093903307988790798216078516303217312762188603336803236541091956162235465728000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1301209917690278965266226569750395170706167129567110568809311589016999485609281709923966372394648235548909651938286565810010409709623275868486706397184000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4222002973317 : Int) * 1301209917690278965266226569750395170706167129567110568809311589016999485609281709923966372394648235548909651938286565810010409709623275868486706397184000000000000000000000 ≤ (4996502085668059387420131689533816295741493958474607154171264199553976119311433918396060214155634917314782830200868948380748417255519105276459768655090987543921518527780993 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1140349012155665184453316670929239607413057439573039109668226616899363272658186883445985513755708561248177443509067361000620657686780858336221267865161130874222690663661568 rfl
  have hInt115 : (4996502085668059387420131689533816295741493958474607154171264199553976119311433918396060214155634917314782830200868948380748417255519105276459768655090987543921518527780993 : Int) * 1099511627776 < ((4222002973317 : Int)+1) * 1301209917690278965266226569750395170706167129567110568809311589016999485609281709923966372394648235548909651938286565810010409709623275868486706397184000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 160860905534613780812909898821155563293109689994071459141084972117636212951094826477980858638939674300732208429219204809389752022842417532265438532022869125777309336338431 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G032082F04LogY * q11EdgeS003G032082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G032082F04LogY) * q11EdgeS003G032082F04LogP6) / ((1 : Rat) - (q11EdgeS003G032082F04LogY ^ 2))))) + ((q11EdgeS003G032082F04LogK : Rat) * L2.lo))) = N3.frac (4222002973317) 1099511627776 := root129_rdn_cert (4222002973317 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (433736639230092988422075523250131723568722376522370189603103863005666495203093903307988790798216078516303217312762188603336803236541091956162235465728000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4222002973495 : Int)-1) * 433736639230092988422075523250131723568722376522370189603103863005666495203093903307988790798216078516303217312762188603336803236541091956162235465728000000000000000000000 < (1665500695292169429579278284773182175092934523845328556664789990753872221232167874894672148811260630510149329024362420687931112299688513233323281354974201720732846613460949 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6061458974295457158740253495567457743492679110823017340068423337741343904101254431090004246022793410106653371612847343878648505954735671515479035520347596577107999719423 rfl
  have hInt119 : (1665500695292169429579278284773182175092934523845328556664789990753872221232167874894672148811260630510149329024362420687931112299688513233323281354974201720732846613460949 : Int) * 1099511627776 ≤ (4222002973495 : Int) * 433736639230092988422075523250131723568722376522370189603103863005666495203093903307988790798216078516303217312762188603336803236541091956162235465728000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 427675180255797531263335269754564265825229697411547172263035439667925151298992648876898786552193285106196563941149341259458154730586356284646756430207652403422892000280576 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G032082F04LogY * q11EdgeS003G032082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G032082F04LogY) * q11EdgeS003G032082F04LogP6) / ((1 : Rat) - (q11EdgeS003G032082F04LogY ^ 2))))) + ((q11EdgeS003G032082F04LogUp - q11EdgeS003G032082F04LogDown) / q11EdgeS003G032082F04LogDown)) + ((q11EdgeS003G032082F04LogK : Rat) * L2.hi))) = N3.frac (4222002973495) 1099511627776 := root129_rup_cert (4222002973495 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G032082F04LogPositive.lo = N3.frac (4222002973317) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G032082F04LogPositive.hi = N3.frac (4222002973495) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4222002973317 : Int) * 1099511627776 = (4222002973317 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G032082F04LogY * q11EdgeS003G032082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G032082F04LogY) * q11EdgeS003G032082F04LogP6) / ((1 : Rat) - (q11EdgeS003G032082F04LogY ^ 2))))) + ((q11EdgeS003G032082F04LogK : Rat) * L2.lo))) = q11EdgeS003G032082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4222002973495 : Int) * 1099511627776 = (4222002973495 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G032082F04LogY * q11EdgeS003G032082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G032082F04LogY) * q11EdgeS003G032082F04LogP6) / ((1 : Rat) - (q11EdgeS003G032082F04LogY ^ 2))))) + ((q11EdgeS003G032082F04LogUp - q11EdgeS003G032082F04LogDown) / q11EdgeS003G032082F04LogDown)) + ((q11EdgeS003G032082F04LogK : Rat) * L2.hi))) = q11EdgeS003G032082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G032082F04LogValue : QI := ⟨((4222002973317 : Rat) / 1099511627776), ((4222002973495 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G032082F04LogValue_exact : logI q11EdgeS003G032082F04LogArgument = q11EdgeS003G032082F04LogValue := by
  refine q11LogI082_exact q11EdgeS003G032082F04LogArgument q11EdgeS003G032082F04LogK q11EdgeS003G032082F04LogPositive q11EdgeS003G032082F04LogValue q11EdgeS003G032082F04LogK_exact q11EdgeS003G032082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082F04LogArgument = N3.frac (78747294704184868162360787307240180710994761) (1692750276922759972597369339463394025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1692750276922759972597369339463394025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1692750276922759972597369339463394024999999 rfl
  have hInt7 : (0 : Int) * 1692750276922759972597369339463394025000000 < (78747294704184868162360787307240180710994761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78747294704184868162360787307240180710994760 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G032082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G032082F04LogPositive.lo = N3.frac (4222002973317) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G032082F04LogPositive.hi = N3.frac (4222002973495) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G032082F04LogValue.lo = N3.frac (4222002973317) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G032082F04LogValue.hi = N3.frac (4222002973495) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4222002973317 : Int) * 1099511627776 = (4222002973317 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G032082F04LogPositive.lo = q11EdgeS003G032082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4222002973495 : Int) * 1099511627776 = (4222002973495 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G032082F04LogPositive.hi = q11EdgeS003G032082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G032082F04AtanMagnitude : Rat := ((8855089342829610801181 : Rat) / 578521766825000000000)
def q11EdgeS003G032082F04AtanReduced : Rat := ((578521766825000000000 : Rat) / 8855089342829610801181)
def q11EdgeS003G032082F04AtanRatio : Rat := ((578521766825000000000 : Rat) / 8855089342829610801181)
def q11EdgeS003G032082F04AtanDown : Rat := ((71833426509 : Rat) / 1099511627776)
def q11EdgeS003G032082F04AtanUp : Rat := ((35916713255 : Rat) / 549755813888)
def q11EdgeS003G032082F04AtanIndex : Nat := 0
theorem q11EdgeS003G032082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G032082F04AtanArgument = q11EdgeS003G032082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS003G032082F04AtanArgument = N3.frac (8855089342829610801181) (578521766825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (578521766825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 578521766824999999999 rfl
  have hInt5 : (0 : Int) * 578521766825000000000 ≤ (8855089342829610801181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8855089342829610801181 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G032082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G032082F04AtanMagnitude = N3.frac (8855089342829610801181) (578521766825000000000) := rfl
  have hInt8 : (578521766825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (578521766825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8855089342829610801181 : Int) * 578521766825000000000 = (8855089342829610801181 : Int) * 578521766825000000000 := rfl
  have hBridge11 : q11EdgeS003G032082F04AtanArgument = q11EdgeS003G032082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G032082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS003G032082F04AtanMagnitude = q11EdgeS003G032082F04AtanReduced := by
  have hBridge1 : q11EdgeS003G032082F04AtanMagnitude = N3.frac (8855089342829610801181) (578521766825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (578521766825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 578521766824999999999 rfl
  have hInt5 : (1 : Int) * 578521766825000000000 < (8855089342829610801181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8276567576004610801180 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G032082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (578521766825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8855089342829610801181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8855089342829610801181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 578521766825000000000 * (8855089342829610801181 : Int) = (578521766825000000000 : Int) * 1 * (8855089342829610801181 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G032082F04AtanMagnitude) = N3.frac (578521766825000000000) (8855089342829610801181) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G032082F04AtanReduced = N3.frac (578521766825000000000) (8855089342829610801181) := rfl
  have hInt14 : (8855089342829610801181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8855089342829610801181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (578521766825000000000 : Int) * 8855089342829610801181 = (578521766825000000000 : Int) * 8855089342829610801181 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G032082F04AtanMagnitude) = q11EdgeS003G032082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G032082F04AtanIndex_exact : atIdx q11EdgeS003G032082F04AtanReduced = q11EdgeS003G032082F04AtanIndex := by
  have hBridge1 : q11EdgeS003G032082F04AtanReduced = N3.frac (578521766825000000000) (8855089342829610801181) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8855089342829610801181 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8855089342829610801180 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (578521766825000000000 : Int) * 8 < (1 : Int) * 8855089342829610801181 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4226915208229610801180 rfl
  have hBridge13 : q11EdgeS003G032082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G032082F04AtanIndex]
theorem q11EdgeS003G032082F04AtanRatio_exact : (q11EdgeS003G032082F04AtanReduced - (q11EdgeS003G032082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS003G032082F04AtanReduced * ((q11EdgeS003G032082F04AtanIndex : Rat) / 4)) = q11EdgeS003G032082F04AtanRatio := by
  have hBridge1 : q11EdgeS003G032082F04AtanReduced = N3.frac (578521766825000000000) (8855089342829610801181) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G032082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G032082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G032082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G032082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8855089342829610801181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8855089342829610801181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((578521766825000000000 : Int) * 1 - (0 : Int) * 8855089342829610801181) * (8855089342829610801181 : Int) = (578521766825000000000 : Int) * 8855089342829610801181 * 1 := rfl
  have hBridge16 : (q11EdgeS003G032082F04AtanReduced - ((q11EdgeS003G032082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (578521766825000000000) (8855089342829610801181) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8855089342829610801181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (578521766825000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 8855089342829610801181 * 1 := rfl
  have hBridge22 : (q11EdgeS003G032082F04AtanReduced * ((q11EdgeS003G032082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G032082F04AtanReduced * ((q11EdgeS003G032082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8855089342829610801181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8855089342829610801181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (578521766825000000000 : Int) * 1 * (8855089342829610801181 : Int) = (578521766825000000000 : Int) * 8855089342829610801181 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G032082F04AtanReduced - ((q11EdgeS003G032082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G032082F04AtanReduced * ((q11EdgeS003G032082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (578521766825000000000) (8855089342829610801181) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G032082F04AtanRatio = N3.frac (578521766825000000000) (8855089342829610801181) := rfl
  have hInt35 : (8855089342829610801181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8855089342829610801181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (578521766825000000000 : Int) * 8855089342829610801181 = (578521766825000000000 : Int) * 8855089342829610801181 := rfl
  have hBridge38 : ((q11EdgeS003G032082F04AtanReduced - ((q11EdgeS003G032082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G032082F04AtanReduced * ((q11EdgeS003G032082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G032082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G032082F04AtanDown_exact : rdn q11EdgeS003G032082F04AtanRatio = q11EdgeS003G032082F04AtanDown := by
  have hBridge1 : q11EdgeS003G032082F04AtanRatio = N3.frac (578521766825000000000) (8855089342829610801181) := rfl
  have hInt2 : 0 < (8855089342829610801181 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (71833426509 : Int) * 8855089342829610801181 ≤ (578521766825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6823311735492026092871 rfl
  have hInt4 : (578521766825000000000 : Int) * 1099511627776 < ((71833426509 : Int)+1) * 8855089342829610801181 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2031777607337584708309 rfl
  have hBridge5 : (rdn q11EdgeS003G032082F04AtanRatio) = N3.frac (71833426509) 1099511627776 := root129_rdn_cert (71833426509 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G032082F04AtanDown = N3.frac (71833426509) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (71833426509 : Int) * 1099511627776 = (71833426509 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G032082F04AtanRatio) = q11EdgeS003G032082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G032082F04AtanUp_exact : rup q11EdgeS003G032082F04AtanRatio = q11EdgeS003G032082F04AtanUp := by
  have hBridge1 : q11EdgeS003G032082F04AtanRatio = N3.frac (578521766825000000000) (8855089342829610801181) := rfl
  have hInt2 : 0 < (8855089342829610801181 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((71833426510 : Int)-1) * 8855089342829610801181 < (578521766825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6823311735492026092870 rfl
  have hInt4 : (578521766825000000000 : Int) * 1099511627776 ≤ (71833426510 : Int) * 8855089342829610801181 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2031777607337584708310 rfl
  have hBridge5 : (rup q11EdgeS003G032082F04AtanRatio) = N3.frac (71833426510) 1099511627776 := root129_rup_cert (71833426510 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G032082F04AtanUp = N3.frac (35916713255) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (71833426510 : Int) * 549755813888 = (35916713255 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G032082F04AtanRatio) = q11EdgeS003G032082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G032082F04AtanH0 : Rat := ((992755352553880944010436900714997824252297311791082369358026406875120928597748202677255893147048568537188363169955655493637 : Rat) / (385 * 2 ^ 400))
def q11EdgeS003G032082F04AtanH1 : Rat := ((820255380566762799660308236267771501496596745937103674304679203881308690106468272811155999082989449 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS003G032082F04AtanH2 : Rat := ((135633818674826855770225188580437890763059449272518327747212537575200116277 : Rat) / (385 * 2 ^ 240))
def q11EdgeS003G032082F04AtanH3 : Rat := ((16023333921869562227407244688928155305434477000695 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G032082F04AtanH4 : Rat := ((13251743645284705786424207 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G032082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G032082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G032082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G032082F04AtanP1 : Rat := ((5160041164023903927081 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G032082F04AtanP2 : Rat := ((26626024814421165391439000122297893765180561 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G032082F04AtanP3 : Rat := ((137391384076735140808298233920798164779413603587335764666942672441 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G032082F04AtanP4 : Rat := ((708945197418171654922683061134251474380773014352436340000932053957390335217236932274721 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G032082F04AtanP5 : Rat := ((3658186401714818835322556957481879048718707176594049055857802401493280035026534468932727494538639066243619401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G032082F04AtanP6 : Rat := ((18876392418520950400062227921137769424083806542246944068491491260853141854626481743426540424459463748279494415485488170743020898481 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G032082F04AtanH6_exact : hsum (-q11EdgeS003G032082F04AtanDown ^ 2) 6 0 = q11EdgeS003G032082F04AtanH6 := by
  have hBridge1 : q11EdgeS003G032082F04AtanDown = N3.frac (71833426509) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (71833426509 : Int) * (71833426509 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5160041164023903927081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G032082F04AtanDown * q11EdgeS003G032082F04AtanDown) = N3.frac (5160041164023903927081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082F04AtanDown ^ 2) = (q11EdgeS003G032082F04AtanDown * q11EdgeS003G032082F04AtanDown) := pow_two q11EdgeS003G032082F04AtanDown
  have hBridge8 : (q11EdgeS003G032082F04AtanDown ^ 2) = N3.frac (5160041164023903927081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082F04AtanDown ^ 2)) = N3.frac (-5160041164023903927081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5160041164023903927081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G032082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G032082F04AtanH5_exact : hsum (-q11EdgeS003G032082F04AtanDown ^ 2) 5 1 = q11EdgeS003G032082F04AtanH5 := by
  have hBridge1 : q11EdgeS003G032082F04AtanDown = N3.frac (71833426509) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (71833426509 : Int) * (71833426509 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5160041164023903927081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G032082F04AtanDown * q11EdgeS003G032082F04AtanDown) = N3.frac (5160041164023903927081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082F04AtanDown ^ 2) = (q11EdgeS003G032082F04AtanDown * q11EdgeS003G032082F04AtanDown) := pow_two q11EdgeS003G032082F04AtanDown
  have hBridge8 : (q11EdgeS003G032082F04AtanDown ^ 2) = N3.frac (5160041164023903927081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082F04AtanDown ^ 2)) = N3.frac (-5160041164023903927081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5160041164023903927081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-5160041164023903927081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G032082F04AtanDown ^ 2)) * q11EdgeS003G032082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G032082F04AtanDown ^ 2)) * q11EdgeS003G032082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G032082F04AtanDown ^ 2)) * q11EdgeS003G032082F04AtanH6)) = q11EdgeS003G032082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082F04AtanDown ^ 2) 5 0 q11EdgeS003G032082F04AtanH6 q11EdgeS003G032082F04AtanH5 q11EdgeS003G032082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_92b14b533f079bdc : q11EdgeS003G032082F04AtanH4 = N3.frac (13251743645284705786424207) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G032082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082F04AtanH4_exact : hsum (-q11EdgeS003G032082F04AtanDown ^ 2) 4 2 = q11EdgeS003G032082F04AtanH4 := by
  have hBridge1 : q11EdgeS003G032082F04AtanDown = N3.frac (71833426509) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (71833426509 : Int) * (71833426509 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5160041164023903927081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G032082F04AtanDown * q11EdgeS003G032082F04AtanDown) = N3.frac (5160041164023903927081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082F04AtanDown ^ 2) = (q11EdgeS003G032082F04AtanDown * q11EdgeS003G032082F04AtanDown) := pow_two q11EdgeS003G032082F04AtanDown
  have hBridge8 : (q11EdgeS003G032082F04AtanDown ^ 2) = N3.frac (5160041164023903927081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082F04AtanDown ^ 2)) = N3.frac (-5160041164023903927081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5160041164023903927081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082F04AtanH4 = N3.frac (13251743645284705786424207) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_92b14b533f079bdc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5160041164023903927081 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-5160041164023903927081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G032082F04AtanDown ^ 2)) * q11EdgeS003G032082F04AtanH5) = N3.frac (-5160041164023903927081) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-5160041164023903927081 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13251743645284705786424207 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G032082F04AtanDown ^ 2)) * q11EdgeS003G032082F04AtanH5)) = N3.frac (13251743645284705786424207) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13251743645284705786424207 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13251743645284705786424207 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G032082F04AtanDown ^ 2)) * q11EdgeS003G032082F04AtanH5)) = q11EdgeS003G032082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082F04AtanDown ^ 2) 4 1 q11EdgeS003G032082F04AtanH5 q11EdgeS003G032082F04AtanH4 q11EdgeS003G032082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a158acd39d847464 : q11EdgeS003G032082F04AtanH3 = N3.frac (16023333921869562227407244688928155305434477000695) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G032082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082F04AtanH3_exact : hsum (-q11EdgeS003G032082F04AtanDown ^ 2) 3 3 = q11EdgeS003G032082F04AtanH3 := by
  have hBridge1 : q11EdgeS003G032082F04AtanDown = N3.frac (71833426509) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (71833426509 : Int) * (71833426509 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5160041164023903927081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G032082F04AtanDown * q11EdgeS003G032082F04AtanDown) = N3.frac (5160041164023903927081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082F04AtanDown ^ 2) = (q11EdgeS003G032082F04AtanDown * q11EdgeS003G032082F04AtanDown) := pow_two q11EdgeS003G032082F04AtanDown
  have hBridge8 : (q11EdgeS003G032082F04AtanDown ^ 2) = N3.frac (5160041164023903927081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082F04AtanDown ^ 2)) = N3.frac (-5160041164023903927081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5160041164023903927081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082F04AtanH3 = N3.frac (16023333921869562227407244688928155305434477000695) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a158acd39d847464
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082F04AtanH4 = N3.frac (13251743645284705786424207) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_92b14b533f079bdc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5160041164023903927081 : Int) * (13251743645284705786424207 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-7597726967195696119041210135851130111540138863 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G032082F04AtanDown ^ 2)) * q11EdgeS003G032082F04AtanH4) = N3.frac (-7597726967195696119041210135851130111540138863) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-7597726967195696119041210135851130111540138863 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16023333921869562227407244688928155305434477000695 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G032082F04AtanDown ^ 2)) * q11EdgeS003G032082F04AtanH4)) = N3.frac (16023333921869562227407244688928155305434477000695) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16023333921869562227407244688928155305434477000695 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16023333921869562227407244688928155305434477000695 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G032082F04AtanDown ^ 2)) * q11EdgeS003G032082F04AtanH4)) = q11EdgeS003G032082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082F04AtanDown ^ 2) 3 2 q11EdgeS003G032082F04AtanH4 q11EdgeS003G032082F04AtanH3 q11EdgeS003G032082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_02025a21eb8c825f : q11EdgeS003G032082F04AtanH2 = N3.frac (135633818674826855770225188580437890763059449272518327747212537575200116277) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G032082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082F04AtanH2_exact : hsum (-q11EdgeS003G032082F04AtanDown ^ 2) 2 4 = q11EdgeS003G032082F04AtanH2 := by
  have hBridge1 : q11EdgeS003G032082F04AtanDown = N3.frac (71833426509) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (71833426509 : Int) * (71833426509 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5160041164023903927081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G032082F04AtanDown * q11EdgeS003G032082F04AtanDown) = N3.frac (5160041164023903927081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082F04AtanDown ^ 2) = (q11EdgeS003G032082F04AtanDown * q11EdgeS003G032082F04AtanDown) := pow_two q11EdgeS003G032082F04AtanDown
  have hBridge8 : (q11EdgeS003G032082F04AtanDown ^ 2) = N3.frac (5160041164023903927081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082F04AtanDown ^ 2)) = N3.frac (-5160041164023903927081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5160041164023903927081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082F04AtanH2 = N3.frac (135633818674826855770225188580437890763059449272518327747212537575200116277) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_02025a21eb8c825f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082F04AtanH3 = N3.frac (16023333921869562227407244688928155305434477000695) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a158acd39d847464
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-5160041164023903927081 : Int) * (16023333921869562227407244688928155305434477000695 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-82681062621747521537743795353366991131362157380866405630227984866321295 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G032082F04AtanDown ^ 2)) * q11EdgeS003G032082F04AtanH3) = N3.frac (-82681062621747521537743795353366991131362157380866405630227984866321295) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-82681062621747521537743795353366991131362157380866405630227984866321295 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135633818674826855770225188580437890763059449272518327747212537575200116277 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G032082F04AtanDown ^ 2)) * q11EdgeS003G032082F04AtanH3)) = N3.frac (135633818674826855770225188580437890763059449272518327747212537575200116277) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135633818674826855770225188580437890763059449272518327747212537575200116277 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135633818674826855770225188580437890763059449272518327747212537575200116277 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G032082F04AtanDown ^ 2)) * q11EdgeS003G032082F04AtanH3)) = q11EdgeS003G032082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082F04AtanDown ^ 2) 2 3 q11EdgeS003G032082F04AtanH3 q11EdgeS003G032082F04AtanH2 q11EdgeS003G032082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a2b8e1ad63ac34f7 : q11EdgeS003G032082F04AtanH1 = N3.frac (820255380566762799660308236267771501496596745937103674304679203881308690106468272811155999082989449) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G032082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082F04AtanH1_exact : hsum (-q11EdgeS003G032082F04AtanDown ^ 2) 1 5 = q11EdgeS003G032082F04AtanH1 := by
  have hBridge1 : q11EdgeS003G032082F04AtanDown = N3.frac (71833426509) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (71833426509 : Int) * (71833426509 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5160041164023903927081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G032082F04AtanDown * q11EdgeS003G032082F04AtanDown) = N3.frac (5160041164023903927081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082F04AtanDown ^ 2) = (q11EdgeS003G032082F04AtanDown * q11EdgeS003G032082F04AtanDown) := pow_two q11EdgeS003G032082F04AtanDown
  have hBridge8 : (q11EdgeS003G032082F04AtanDown ^ 2) = N3.frac (5160041164023903927081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082F04AtanDown ^ 2)) = N3.frac (-5160041164023903927081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5160041164023903927081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082F04AtanH1 = N3.frac (820255380566762799660308236267771501496596745937103674304679203881308690106468272811155999082989449) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a2b8e1ad63ac34f7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082F04AtanH2 = N3.frac (135633818674826855770225188580437890763059449272518327747212537575200116277) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_02025a21eb8c825f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-5160041164023903927081 : Int) * (135633818674826855770225188580437890763059449272518327747212537575200116277 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-699876087595860687258373535835354208481498390069214041643938376748634773026112982561468129197437 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G032082F04AtanDown ^ 2)) * q11EdgeS003G032082F04AtanH2) = N3.frac (-699876087595860687258373535835354208481498390069214041643938376748634773026112982561468129197437) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-699876087595860687258373535835354208481498390069214041643938376748634773026112982561468129197437 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (820255380566762799660308236267771501496596745937103674304679203881308690106468272811155999082989449 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G032082F04AtanDown ^ 2)) * q11EdgeS003G032082F04AtanH2)) = N3.frac (820255380566762799660308236267771501496596745937103674304679203881308690106468272811155999082989449) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (820255380566762799660308236267771501496596745937103674304679203881308690106468272811155999082989449 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (820255380566762799660308236267771501496596745937103674304679203881308690106468272811155999082989449 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G032082F04AtanDown ^ 2)) * q11EdgeS003G032082F04AtanH2)) = q11EdgeS003G032082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082F04AtanDown ^ 2) 1 4 q11EdgeS003G032082F04AtanH2 q11EdgeS003G032082F04AtanH1 q11EdgeS003G032082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c2304bd8fd88913b : q11EdgeS003G032082F04AtanH0 = N3.frac (992755352553880944010436900714997824252297311791082369358026406875120928597748202677255893147048568537188363169955655493637) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G032082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082F04AtanH0_exact : hsum (-q11EdgeS003G032082F04AtanDown ^ 2) 0 6 = q11EdgeS003G032082F04AtanH0 := by
  have hBridge1 : q11EdgeS003G032082F04AtanDown = N3.frac (71833426509) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (71833426509 : Int) * (71833426509 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5160041164023903927081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G032082F04AtanDown * q11EdgeS003G032082F04AtanDown) = N3.frac (5160041164023903927081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082F04AtanDown ^ 2) = (q11EdgeS003G032082F04AtanDown * q11EdgeS003G032082F04AtanDown) := pow_two q11EdgeS003G032082F04AtanDown
  have hBridge8 : (q11EdgeS003G032082F04AtanDown ^ 2) = N3.frac (5160041164023903927081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082F04AtanDown ^ 2)) = N3.frac (-5160041164023903927081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5160041164023903927081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082F04AtanH0 = N3.frac (992755352553880944010436900714997824252297311791082369358026406875120928597748202677255893147048568537188363169955655493637) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c2304bd8fd88913b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082F04AtanH1 = N3.frac (820255380566762799660308236267771501496596745937103674304679203881308690106468272811155999082989449) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a2b8e1ad63ac34f7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-5160041164023903927081 : Int) * (820255380566762799660308236267771501496596745937103674304679203881308690106468272811155999082989449 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-1410850509578863007091980506161747364639418448168683081777445393028405878735657255157567865804496565634358039552129456123 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G032082F04AtanDown ^ 2)) * q11EdgeS003G032082F04AtanH1) = N3.frac (-1410850509578863007091980506161747364639418448168683081777445393028405878735657255157567865804496565634358039552129456123) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-1410850509578863007091980506161747364639418448168683081777445393028405878735657255157567865804496565634358039552129456123 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (992755352553880944010436900714997824252297311791082369358026406875120928597748202677255893147048568537188363169955655493637 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G032082F04AtanDown ^ 2)) * q11EdgeS003G032082F04AtanH1)) = N3.frac (992755352553880944010436900714997824252297311791082369358026406875120928597748202677255893147048568537188363169955655493637) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (992755352553880944010436900714997824252297311791082369358026406875120928597748202677255893147048568537188363169955655493637 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (992755352553880944010436900714997824252297311791082369358026406875120928597748202677255893147048568537188363169955655493637 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G032082F04AtanDown ^ 2)) * q11EdgeS003G032082F04AtanH1)) = q11EdgeS003G032082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082F04AtanDown ^ 2) 0 5 q11EdgeS003G032082F04AtanH1 q11EdgeS003G032082F04AtanH0 q11EdgeS003G032082F04AtanH1_exact hBridge33
theorem q11EdgeS003G032082F04AtanP0_exact : (q11EdgeS003G032082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G032082F04AtanP0 := by
  have hBridge1 : q11EdgeS003G032082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G032082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4403491c9780a291 : q11EdgeS003G032082F04AtanP1 = N3.frac (5160041164023903927081) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G032082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082F04AtanP1_exact : (q11EdgeS003G032082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G032082F04AtanP1 := by
  have hBridge1 : q11EdgeS003G032082F04AtanP1 = N3.frac (5160041164023903927081) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4403491c9780a291
  have hBridge2 : q11EdgeS003G032082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G032082F04AtanDown = N3.frac (71833426509) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (71833426509 : Int) * (71833426509 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5160041164023903927081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G032082F04AtanDown * q11EdgeS003G032082F04AtanDown) = N3.frac (5160041164023903927081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082F04AtanDown ^ 2) = (q11EdgeS003G032082F04AtanDown * q11EdgeS003G032082F04AtanDown) := pow_two q11EdgeS003G032082F04AtanDown
  have hBridge10 : (q11EdgeS003G032082F04AtanDown ^ 2) = N3.frac (5160041164023903927081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5160041164023903927081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5160041164023903927081 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082F04AtanP0 * (q11EdgeS003G032082F04AtanDown ^ 2)) = N3.frac (5160041164023903927081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5160041164023903927081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (5160041164023903927081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082F04AtanP0 * (q11EdgeS003G032082F04AtanDown ^ 2)) = q11EdgeS003G032082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082F04AtanDown ^ 2) 0 q11EdgeS003G032082F04AtanP0 q11EdgeS003G032082F04AtanP1 q11EdgeS003G032082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_bda202658518a761 : q11EdgeS003G032082F04AtanP2 = N3.frac (26626024814421165391439000122297893765180561) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G032082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082F04AtanP2_exact : (q11EdgeS003G032082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G032082F04AtanP2 := by
  have hBridge1 : q11EdgeS003G032082F04AtanP2 = N3.frac (26626024814421165391439000122297893765180561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bda202658518a761
  have hBridge2 : q11EdgeS003G032082F04AtanP1 = N3.frac (5160041164023903927081) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4403491c9780a291
  have hBridge3 : q11EdgeS003G032082F04AtanDown = N3.frac (71833426509) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (71833426509 : Int) * (71833426509 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5160041164023903927081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G032082F04AtanDown * q11EdgeS003G032082F04AtanDown) = N3.frac (5160041164023903927081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082F04AtanDown ^ 2) = (q11EdgeS003G032082F04AtanDown * q11EdgeS003G032082F04AtanDown) := pow_two q11EdgeS003G032082F04AtanDown
  have hBridge10 : (q11EdgeS003G032082F04AtanDown ^ 2) = N3.frac (5160041164023903927081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5160041164023903927081 : Int) * (5160041164023903927081 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (26626024814421165391439000122297893765180561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082F04AtanP1 * (q11EdgeS003G032082F04AtanDown ^ 2)) = N3.frac (26626024814421165391439000122297893765180561) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26626024814421165391439000122297893765180561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (26626024814421165391439000122297893765180561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082F04AtanP1 * (q11EdgeS003G032082F04AtanDown ^ 2)) = q11EdgeS003G032082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082F04AtanDown ^ 2) 1 q11EdgeS003G032082F04AtanP1 q11EdgeS003G032082F04AtanP2 q11EdgeS003G032082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_90c91afa8b1d453e : q11EdgeS003G032082F04AtanP3 = N3.frac (137391384076735140808298233920798164779413603587335764666942672441) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G032082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082F04AtanP3_exact : (q11EdgeS003G032082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G032082F04AtanP3 := by
  have hBridge1 : q11EdgeS003G032082F04AtanP3 = N3.frac (137391384076735140808298233920798164779413603587335764666942672441) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_90c91afa8b1d453e
  have hBridge2 : q11EdgeS003G032082F04AtanP2 = N3.frac (26626024814421165391439000122297893765180561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bda202658518a761
  have hBridge3 : q11EdgeS003G032082F04AtanDown = N3.frac (71833426509) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (71833426509 : Int) * (71833426509 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5160041164023903927081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G032082F04AtanDown * q11EdgeS003G032082F04AtanDown) = N3.frac (5160041164023903927081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082F04AtanDown ^ 2) = (q11EdgeS003G032082F04AtanDown * q11EdgeS003G032082F04AtanDown) := pow_two q11EdgeS003G032082F04AtanDown
  have hBridge10 : (q11EdgeS003G032082F04AtanDown ^ 2) = N3.frac (5160041164023903927081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26626024814421165391439000122297893765180561 : Int) * (5160041164023903927081 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (137391384076735140808298233920798164779413603587335764666942672441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082F04AtanP2 * (q11EdgeS003G032082F04AtanDown ^ 2)) = N3.frac (137391384076735140808298233920798164779413603587335764666942672441) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (137391384076735140808298233920798164779413603587335764666942672441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (137391384076735140808298233920798164779413603587335764666942672441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082F04AtanP2 * (q11EdgeS003G032082F04AtanDown ^ 2)) = q11EdgeS003G032082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082F04AtanDown ^ 2) 2 q11EdgeS003G032082F04AtanP2 q11EdgeS003G032082F04AtanP3 q11EdgeS003G032082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d39c5297a94de4cc : q11EdgeS003G032082F04AtanP4 = N3.frac (708945197418171654922683061134251474380773014352436340000932053957390335217236932274721) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G032082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082F04AtanP4_exact : (q11EdgeS003G032082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G032082F04AtanP4 := by
  have hBridge1 : q11EdgeS003G032082F04AtanP4 = N3.frac (708945197418171654922683061134251474380773014352436340000932053957390335217236932274721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d39c5297a94de4cc
  have hBridge2 : q11EdgeS003G032082F04AtanP3 = N3.frac (137391384076735140808298233920798164779413603587335764666942672441) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_90c91afa8b1d453e
  have hBridge3 : q11EdgeS003G032082F04AtanDown = N3.frac (71833426509) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (71833426509 : Int) * (71833426509 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5160041164023903927081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G032082F04AtanDown * q11EdgeS003G032082F04AtanDown) = N3.frac (5160041164023903927081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082F04AtanDown ^ 2) = (q11EdgeS003G032082F04AtanDown * q11EdgeS003G032082F04AtanDown) := pow_two q11EdgeS003G032082F04AtanDown
  have hBridge10 : (q11EdgeS003G032082F04AtanDown ^ 2) = N3.frac (5160041164023903927081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (137391384076735140808298233920798164779413603587335764666942672441 : Int) * (5160041164023903927081 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (708945197418171654922683061134251474380773014352436340000932053957390335217236932274721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082F04AtanP3 * (q11EdgeS003G032082F04AtanDown ^ 2)) = N3.frac (708945197418171654922683061134251474380773014352436340000932053957390335217236932274721) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (708945197418171654922683061134251474380773014352436340000932053957390335217236932274721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (708945197418171654922683061134251474380773014352436340000932053957390335217236932274721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082F04AtanP3 * (q11EdgeS003G032082F04AtanDown ^ 2)) = q11EdgeS003G032082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082F04AtanDown ^ 2) 3 q11EdgeS003G032082F04AtanP3 q11EdgeS003G032082F04AtanP4 q11EdgeS003G032082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_cc7bfeb18a4fe964 : q11EdgeS003G032082F04AtanP5 = N3.frac (3658186401714818835322556957481879048718707176594049055857802401493280035026534468932727494538639066243619401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G032082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082F04AtanP5_exact : (q11EdgeS003G032082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G032082F04AtanP5 := by
  have hBridge1 : q11EdgeS003G032082F04AtanP5 = N3.frac (3658186401714818835322556957481879048718707176594049055857802401493280035026534468932727494538639066243619401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cc7bfeb18a4fe964
  have hBridge2 : q11EdgeS003G032082F04AtanP4 = N3.frac (708945197418171654922683061134251474380773014352436340000932053957390335217236932274721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d39c5297a94de4cc
  have hBridge3 : q11EdgeS003G032082F04AtanDown = N3.frac (71833426509) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (71833426509 : Int) * (71833426509 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5160041164023903927081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G032082F04AtanDown * q11EdgeS003G032082F04AtanDown) = N3.frac (5160041164023903927081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082F04AtanDown ^ 2) = (q11EdgeS003G032082F04AtanDown * q11EdgeS003G032082F04AtanDown) := pow_two q11EdgeS003G032082F04AtanDown
  have hBridge10 : (q11EdgeS003G032082F04AtanDown ^ 2) = N3.frac (5160041164023903927081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (708945197418171654922683061134251474380773014352436340000932053957390335217236932274721 : Int) * (5160041164023903927081 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (3658186401714818835322556957481879048718707176594049055857802401493280035026534468932727494538639066243619401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082F04AtanP4 * (q11EdgeS003G032082F04AtanDown ^ 2)) = N3.frac (3658186401714818835322556957481879048718707176594049055857802401493280035026534468932727494538639066243619401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3658186401714818835322556957481879048718707176594049055857802401493280035026534468932727494538639066243619401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (3658186401714818835322556957481879048718707176594049055857802401493280035026534468932727494538639066243619401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082F04AtanP4 * (q11EdgeS003G032082F04AtanDown ^ 2)) = q11EdgeS003G032082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082F04AtanDown ^ 2) 4 q11EdgeS003G032082F04AtanP4 q11EdgeS003G032082F04AtanP5 q11EdgeS003G032082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_98c66853c019fb6a : q11EdgeS003G032082F04AtanP6 = N3.frac (18876392418520950400062227921137769424083806542246944068491491260853141854626481743426540424459463748279494415485488170743020898481) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G032082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082F04AtanP6_exact : (q11EdgeS003G032082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G032082F04AtanP6 := by
  have hBridge1 : q11EdgeS003G032082F04AtanP6 = N3.frac (18876392418520950400062227921137769424083806542246944068491491260853141854626481743426540424459463748279494415485488170743020898481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_98c66853c019fb6a
  have hBridge2 : q11EdgeS003G032082F04AtanP5 = N3.frac (3658186401714818835322556957481879048718707176594049055857802401493280035026534468932727494538639066243619401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cc7bfeb18a4fe964
  have hBridge3 : q11EdgeS003G032082F04AtanDown = N3.frac (71833426509) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (71833426509 : Int) * (71833426509 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5160041164023903927081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G032082F04AtanDown * q11EdgeS003G032082F04AtanDown) = N3.frac (5160041164023903927081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082F04AtanDown ^ 2) = (q11EdgeS003G032082F04AtanDown * q11EdgeS003G032082F04AtanDown) := pow_two q11EdgeS003G032082F04AtanDown
  have hBridge10 : (q11EdgeS003G032082F04AtanDown ^ 2) = N3.frac (5160041164023903927081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3658186401714818835322556957481879048718707176594049055857802401493280035026534468932727494538639066243619401 : Int) * (5160041164023903927081 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (18876392418520950400062227921137769424083806542246944068491491260853141854626481743426540424459463748279494415485488170743020898481 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082F04AtanP5 * (q11EdgeS003G032082F04AtanDown ^ 2)) = N3.frac (18876392418520950400062227921137769424083806542246944068491491260853141854626481743426540424459463748279494415485488170743020898481) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18876392418520950400062227921137769424083806542246944068491491260853141854626481743426540424459463748279494415485488170743020898481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (18876392418520950400062227921137769424083806542246944068491491260853141854626481743426540424459463748279494415485488170743020898481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082F04AtanP5 * (q11EdgeS003G032082F04AtanDown ^ 2)) = q11EdgeS003G032082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082F04AtanDown ^ 2) 5 q11EdgeS003G032082F04AtanP5 q11EdgeS003G032082F04AtanP6 q11EdgeS003G032082F04AtanP5_exact hBridge19
def q11EdgeS003G032082F04AtanSeries : QI := ⟨((86212149531640442312420027335517494270963695353670588627849422714363136561239736304663761443051637249144823954912305013214370984043392616495925428475483676303 : Rat) / (385 * 2 ^ 520)), ((86212149532842395818605500819175178479221200372961633037064388168315493901394733908619665296703357443335866348843262452484397962211914946700100608954458415473 : Rat) / (385 * 2 ^ 520))⟩
def q11EdgeS003G032082F04AtanShifted : QI := ⟨((86212149531640442312420027335517494270963695353670588627849422714363136561239736304663761443051637249144823954912305013214370984043392616495925428475483676303 : Rat) / (385 * 2 ^ 520)), ((86212149532842395818605500819175178479221200372961633037064388168315493901394733908619665296703357443335866348843262452484397962211914946700100608954458415473 : Rat) / (385 * 2 ^ 520))⟩
def q11EdgeS003G032082F04AtanPositive : QI := ⟨((37947724306037997380714173915811259056427701147907343018083630911352328645135699106452602005402536958524042118457335505738597533514600960490574091204587790023224566847735571 : Rat) / (7343292236328125 * 2 ^ 520)), ((37947724306060922824607469990326285073787007188450076885363385491475091111503366660991748222132120014866338834156867202982014790401709241741812057626262556732353948070082797 : Rat) / (7343292236328125 * 2 ^ 520))⟩
def q11EdgeS003G032082F04AtanValue : QI := ⟨((1655377340597 : Rat) / 1099511627776), ((1655377340599 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_11dc4005917a81db : q11EdgeS003G032082F04AtanSeries.lo = N3.frac (86212149531640442312420027335517494270963695353670588627849422714363136561239736304663761443051637249144823954912305013214370984043392616495925428475483676303) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G032082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ce19f13b1c0abd68 : q11EdgeS003G032082F04AtanSeries.hi = N3.frac (86212149532842395818605500819175178479221200372961633037064388168315493901394733908619665296703357443335866348843262452484397962211914946700100608954458415473) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G032082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082F04AtanSeries_exact : atser q11EdgeS003G032082F04AtanRatio = q11EdgeS003G032082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G032082F04AtanRatio q11EdgeS003G032082F04AtanDown q11EdgeS003G032082F04AtanUp q11EdgeS003G032082F04AtanH0 q11EdgeS003G032082F04AtanP6 q11EdgeS003G032082F04AtanSeries
    q11EdgeS003G032082F04AtanDown_exact q11EdgeS003G032082F04AtanUp_exact q11EdgeS003G032082F04AtanH0_exact q11EdgeS003G032082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082F04AtanDown = N3.frac (71833426509) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G032082F04AtanUp = N3.frac (35916713255) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G032082F04AtanH0 = N3.frac (992755352553880944010436900714997824252297311791082369358026406875120928597748202677255893147048568537188363169955655493637) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c2304bd8fd88913b
  have hBridge7 : q11EdgeS003G032082F04AtanP6 = N3.frac (18876392418520950400062227921137769424083806542246944068491491260853141854626481743426540424459463748279494415485488170743020898481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_98c66853c019fb6a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (71833426509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 71833426509 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G032082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (71833426509 : Int) * (992755352553880944010436900714997824252297311791082369358026406875120928597748202677255893147048568537188363169955655493637 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (71313018659095592254309262836492525762522296820962974540845383407545331564914181939903498246165670078269769919259011855691095556623233 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G032082F04AtanDown * q11EdgeS003G032082F04AtanH0) = N3.frac (71313018659095592254309262836492525762522296820962974540845383407545331564914181939903498246165670078269769919259011855691095556623233) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (71833426509 : Int) * (18876392418520950400062227921137769424083806542246944068491491260853141854626481743426540424459463748279494415485488170743020898481 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1355955947550869461039704198399857807589111371909469260473816999978309914056063337961660585420526555211584737286452726069057635635686063232829 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G032082F04AtanDown * q11EdgeS003G032082F04AtanP6) = N3.frac (1355955947550869461039704198399857807589111371909469260473816999978309914056063337961660585420526555211584737286452726069057635635686063232829) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1355955947550869461039704198399857807589111371909469260473816999978309914056063337961660585420526555211584737286452726069057635635686063232829 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (104304303657759189310746476799989062122239336300728404651832076921408454927389487535512352724655888862429595175880978928389048895052774094833 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G032082F04AtanDown * q11EdgeS003G032082F04AtanP6) / (13 : Rat)) = N3.frac (104304303657759189310746476799989062122239336300728404651832076921408454927389487535512352724655888862429595175880978928389048895052774094833) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : ((71313018659095592254309262836492525762522296820962974540845383407545331564914181939903498246165670078269769919259011855691095556623233 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (104304303657759189310746476799989062122239336300728404651832076921408454927389487535512352724655888862429595175880978928389048895052774094833 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (86212149531640442312420027335517494270963695353670588627849422714363136561239736304663761443051637249144823954912305013214370984043392616495925428475483676303 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G032082F04AtanDown * q11EdgeS003G032082F04AtanH0) - ((q11EdgeS003G032082F04AtanDown * q11EdgeS003G032082F04AtanP6) / (13 : Rat))) = N3.frac (86212149531640442312420027335517494270963695353670588627849422714363136561239736304663761443051637249144823954912305013214370984043392616495925428475483676303) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt37 : ((71313018659095592254309262836492525762522296820962974540845383407545331564914181939903498246165670078269769919259011855691095556623233 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (104304303657759189310746476799989062122239336300728404651832076921408454927389487535512352724655888862429595175880978928389048895052774094833 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (86212149531640522626733843810093263545750831345248422752138374275234718471938965789174055532957039593656421939946729084002656412397167476063574619111536697713 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G032082F04AtanDown * q11EdgeS003G032082F04AtanH0) + ((q11EdgeS003G032082F04AtanDown * q11EdgeS003G032082F04AtanP6) / (13 : Rat))) = N3.frac (86212149531640522626733843810093263545750831345248422752138374275234718471938965789174055532957039593656421939946729084002656412397167476063574619111536697713) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((35916713255 : Int) * 1099511627776 - (71833426509 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G032082F04AtanUp - q11EdgeS003G032082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt47 : ((86212149531640522626733843810093263545750831345248422752138374275234718471938965789174055532957039593656421939946729084002656412397167476063574619111536697713 : Int) * 1099511627776 + (1 : Int) * ((385 * 2 ^ 520 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (86212149532842395818605500819175178479221200372961633037064388168315493901394733908619665296703357443335866348843262452484397962211914946700100608954458415473 : Int) * ((385 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G032082F04AtanDown * q11EdgeS003G032082F04AtanH0) + ((q11EdgeS003G032082F04AtanDown * q11EdgeS003G032082F04AtanP6) / (13 : Rat))) + (q11EdgeS003G032082F04AtanUp - q11EdgeS003G032082F04AtanDown)) = N3.frac (86212149532842395818605500819175178479221200372961633037064388168315493901394733908619665296703357443335866348843262452484397962211914946700100608954458415473) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G032082F04AtanSeries.lo = N3.frac (86212149531640442312420027335517494270963695353670588627849422714363136561239736304663761443051637249144823954912305013214370984043392616495925428475483676303) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_11dc4005917a81db
  have hBridge52 : q11EdgeS003G032082F04AtanSeries.hi = N3.frac (86212149532842395818605500819175178479221200372961633037064388168315493901394733908619665296703357443335866348843262452484397962211914946700100608954458415473) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ce19f13b1c0abd68
  have hInt53 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt54 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt55 : (86212149531640442312420027335517494270963695353670588627849422714363136561239736304663761443051637249144823954912305013214370984043392616495925428475483676303 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (86212149531640442312420027335517494270963695353670588627849422714363136561239736304663761443051637249144823954912305013214370984043392616495925428475483676303 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G032082F04AtanDown * q11EdgeS003G032082F04AtanH0) - ((q11EdgeS003G032082F04AtanDown * q11EdgeS003G032082F04AtanP6) / (13 : Rat))) = q11EdgeS003G032082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt58 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt59 : (86212149532842395818605500819175178479221200372961633037064388168315493901394733908619665296703357443335866348843262452484397962211914946700100608954458415473 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (86212149532842395818605500819175178479221200372961633037064388168315493901394733908619665296703357443335866348843262452484397962211914946700100608954458415473 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G032082F04AtanDown * q11EdgeS003G032082F04AtanH0) + ((q11EdgeS003G032082F04AtanDown * q11EdgeS003G032082F04AtanP6) / (13 : Rat))) + (q11EdgeS003G032082F04AtanUp - q11EdgeS003G032082F04AtanDown)) = q11EdgeS003G032082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_6733b8ff85a501fd : q11EdgeS003G032082F04AtanShifted.lo = N3.frac (86212149531640442312420027335517494270963695353670588627849422714363136561239736304663761443051637249144823954912305013214370984043392616495925428475483676303) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G032082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4d271a7c1d978fcf : q11EdgeS003G032082F04AtanShifted.hi = N3.frac (86212149532842395818605500819175178479221200372961633037064388168315493901394733908619665296703357443335866348843262452484397962211914946700100608954458415473) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G032082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082F04AtanShifted_exact : atanS q11EdgeS003G032082F04AtanReduced = q11EdgeS003G032082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G032082F04AtanReduced q11EdgeS003G032082F04AtanRatio q11EdgeS003G032082F04AtanIndex q11EdgeS003G032082F04AtanSeries q11EdgeS003G032082F04AtanShifted
    q11EdgeS003G032082F04AtanIndex_exact q11EdgeS003G032082F04AtanRatio_exact q11EdgeS003G032082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082F04AtanSeries.lo = N3.frac (86212149531640442312420027335517494270963695353670588627849422714363136561239736304663761443051637249144823954912305013214370984043392616495925428475483676303) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_11dc4005917a81db
  have hBridge5 : q11EdgeS003G032082F04AtanSeries.hi = N3.frac (86212149532842395818605500819175178479221200372961633037064388168315493901394733908619665296703357443335866348843262452484397962211914946700100608954458415473) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ce19f13b1c0abd68
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt8 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt9 : ((0 : Int) * ((385 * 2 ^ 520 : Nat) : Int) + (86212149531640442312420027335517494270963695353670588627849422714363136561239736304663761443051637249144823954912305013214370984043392616495925428475483676303 : Int) * 1) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (86212149531640442312420027335517494270963695353670588627849422714363136561239736304663761443051637249144823954912305013214370984043392616495925428475483676303 : Int) * 1 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G032082F04AtanSeries.lo) = N3.frac (86212149531640442312420027335517494270963695353670588627849422714363136561239736304663761443051637249144823954912305013214370984043392616495925428475483676303) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt13 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : ((0 : Int) * ((385 * 2 ^ 520 : Nat) : Int) + (86212149532842395818605500819175178479221200372961633037064388168315493901394733908619665296703357443335866348843262452484397962211914946700100608954458415473 : Int) * 1) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (86212149532842395818605500819175178479221200372961633037064388168315493901394733908619665296703357443335866348843262452484397962211914946700100608954458415473 : Int) * 1 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G032082F04AtanSeries.hi) = N3.frac (86212149532842395818605500819175178479221200372961633037064388168315493901394733908619665296703357443335866348843262452484397962211914946700100608954458415473) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G032082F04AtanShifted.lo = N3.frac (86212149531640442312420027335517494270963695353670588627849422714363136561239736304663761443051637249144823954912305013214370984043392616495925428475483676303) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6733b8ff85a501fd
  have hBridge17 : q11EdgeS003G032082F04AtanShifted.hi = N3.frac (86212149532842395818605500819175178479221200372961633037064388168315493901394733908619665296703357443335866348843262452484397962211914946700100608954458415473) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4d271a7c1d978fcf
  have hInt18 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt19 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt20 : (86212149531640442312420027335517494270963695353670588627849422714363136561239736304663761443051637249144823954912305013214370984043392616495925428475483676303 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (86212149531640442312420027335517494270963695353670588627849422714363136561239736304663761443051637249144823954912305013214370984043392616495925428475483676303 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G032082F04AtanSeries.lo) = q11EdgeS003G032082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt24 : (86212149532842395818605500819175178479221200372961633037064388168315493901394733908619665296703357443335866348843262452484397962211914946700100608954458415473 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (86212149532842395818605500819175178479221200372961633037064388168315493901394733908619665296703357443335866348843262452484397962211914946700100608954458415473 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G032082F04AtanSeries.hi) = q11EdgeS003G032082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G032082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_ca229559889c793b : q11EdgeS003G032082F04AtanPositive.lo = N3.frac (37947724306037997380714173915811259056427701147907343018083630911352328645135699106452602005402536958524042118457335505738597533514600960490574091204587790023224566847735571) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G032082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_961587953ab06667 : q11EdgeS003G032082F04AtanPositive.hi = N3.frac (37947724306060922824607469990326285073787007188450076885363385491475091111503366660991748222132120014866338834156867202982014790401709241741812057626262556732353948070082797) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G032082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082F04AtanPositive_exact : atanP q11EdgeS003G032082F04AtanMagnitude = q11EdgeS003G032082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G032082F04AtanMagnitude q11EdgeS003G032082F04AtanReduced q11EdgeS003G032082F04AtanShifted q11EdgeS003G032082F04AtanPositive
    q11EdgeS003G032082F04AtanReduced_exact q11EdgeS003G032082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082F04AtanMagnitude = N3.frac (8855089342829610801181) (578521766825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (578521766825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 578521766824999999999 rfl
  have hInt7 : (1 : Int) * 578521766825000000000 < (8855089342829610801181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8276567576004610801180 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G032082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G032082F04AtanShifted.lo = N3.frac (86212149531640442312420027335517494270963695353670588627849422714363136561239736304663761443051637249144823954912305013214370984043392616495925428475483676303) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6733b8ff85a501fd
  have hBridge24 : q11EdgeS003G032082F04AtanShifted.hi = N3.frac (86212149532842395818605500819175178479221200372961633037064388168315493901394733908619665296703357443335866348843262452484397962211914946700100608954458415473) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4d271a7c1d978fcf
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt33 : ((157079632679489661923 : Int) * ((385 * 2 ^ 520 : Nat) : Int) - (86212149532842395818605500819175178479221200372961633037064388168315493901394733908619665296703357443335866348843262452484397962211914946700100608954458415473 : Int) * 100000000000000000000) * (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) = (37947724306037997380714173915811259056427701147907343018083630911352328645135699106452602005402536958524042118457335505738597533514600960490574091204587790023224566847735571 : Int) * 100000000000000000000 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G032082F04AtanShifted.hi) = N3.frac (37947724306037997380714173915811259056427701147907343018083630911352328645135699106452602005402536958524042118457335505738597533514600960490574091204587790023224566847735571) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt42 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt43 : ((314159265358979323847 : Int) * ((385 * 2 ^ 520 : Nat) : Int) - (86212149531640442312420027335517494270963695353670588627849422714363136561239736304663761443051637249144823954912305013214370984043392616495925428475483676303 : Int) * 200000000000000000000) * (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) = (37947724306060922824607469990326285073787007188450076885363385491475091111503366660991748222132120014866338834156867202982014790401709241741812057626262556732353948070082797 : Int) * 200000000000000000000 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G032082F04AtanShifted.lo) = N3.frac (37947724306060922824607469990326285073787007188450076885363385491475091111503366660991748222132120014866338834156867202982014790401709241741812057626262556732353948070082797) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G032082F04AtanPositive.lo = N3.frac (37947724306037997380714173915811259056427701147907343018083630911352328645135699106452602005402536958524042118457335505738597533514600960490574091204587790023224566847735571) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ca229559889c793b
  have hBridge46 : q11EdgeS003G032082F04AtanPositive.hi = N3.frac (37947724306060922824607469990326285073787007188450076885363385491475091111503366660991748222132120014866338834156867202982014790401709241741812057626262556732353948070082797) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_961587953ab06667
  have hInt47 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt48 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt49 : (37947724306037997380714173915811259056427701147907343018083630911352328645135699106452602005402536958524042118457335505738597533514600960490574091204587790023224566847735571 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) = (37947724306037997380714173915811259056427701147907343018083630911352328645135699106452602005402536958524042118457335505738597533514600960490574091204587790023224566847735571 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G032082F04AtanShifted.hi) = q11EdgeS003G032082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt52 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt53 : (37947724306060922824607469990326285073787007188450076885363385491475091111503366660991748222132120014866338834156867202982014790401709241741812057626262556732353948070082797 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) = (37947724306060922824607469990326285073787007188450076885363385491475091111503366660991748222132120014866338834156867202982014790401709241741812057626262556732353948070082797 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G032082F04AtanShifted.lo) = q11EdgeS003G032082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G032082F04AtanValue_exact : atanI q11EdgeS003G032082F04AtanArgument = q11EdgeS003G032082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G032082F04AtanArgument q11EdgeS003G032082F04AtanMagnitude q11EdgeS003G032082F04AtanPositive q11EdgeS003G032082F04AtanValue
    q11EdgeS003G032082F04AtanMagnitude_exact q11EdgeS003G032082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082F04AtanArgument = N3.frac (8855089342829610801181) (578521766825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (578521766825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 578521766824999999999 rfl
  have hInt7 : (0 : Int) * 578521766825000000000 ≤ (8855089342829610801181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8855089342829610801181 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G032082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G032082F04AtanPositive.lo = N3.frac (37947724306037997380714173915811259056427701147907343018083630911352328645135699106452602005402536958524042118457335505738597533514600960490574091204587790023224566847735571) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ca229559889c793b
  have hBridge10 : q11EdgeS003G032082F04AtanPositive.hi = N3.frac (37947724306060922824607469990326285073787007188450076885363385491475091111503366660991748222132120014866338834156867202982014790401709241741812057626262556732353948070082797) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_961587953ab06667
  have hInt11 : 0 < ((7343292236328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt12 : (1655377340597 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) ≤ (37947724306037997380714173915811259056427701147907343018083630911352328645135699106452602005402536958524042118457335505738597533514600960490574091204587790023224566847735571 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 22512097091531304881108782867724874854453538079623633563318159101315432892492923900646866926619738933042672668066005106411615505758006866204812595159601939146262809826820096 rfl
  have hInt13 : (37947724306037997380714173915811259056427701147907343018083630911352328645135699106452602005402536958524042118457335505738597533514600960490574091204587790023224566847735571 : Int) * 1099511627776 < ((1655377340597 : Int)+1) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2693010589268987517992777797847638617614605674907965315703184433024797339823070171954312784289723077019154799716207440359357369645310660305817067278593260853737190173179903 rfl
  have hBridge14 : (rdn q11EdgeS003G032082F04AtanPositive.lo) = N3.frac (1655377340597) 1099511627776 := root129_rdn_cert (1655377340597 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((7343292236328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt16 : ((1655377340599 : Int)-1) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) < (37947724306060922824607469990326285073787007188450076885363385491475091111503366660991748222132120014866338834156867202982014790401709241741812057626262556732353948070082797 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 22513781543336338225934468319873379081276159227018538244866788872685809647934844097661636708418059440151636157301512780353815618472967815121835685141307406716909856564969471 rfl
  have hInt17 : (37947724306060922824607469990326285073787007188450076885363385491475091111503366660991748222132120014866338834156867202982014790401709241741812057626262556732353948070082797 : Int) * 1099511627776 ≤ (1655377340599 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2691326137463954173167092345699134390791984527513060634154554661654420584381149974939543002491402569910191310480699766417157256930349711388793977296887793283090143435030528 rfl
  have hBridge18 : (rup q11EdgeS003G032082F04AtanPositive.hi) = N3.frac (1655377340599) 1099511627776 := root129_rup_cert (1655377340599 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G032082F04AtanValue.lo = N3.frac (1655377340597) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G032082F04AtanValue.hi = N3.frac (1655377340599) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1655377340597 : Int) * 1099511627776 = (1655377340597 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G032082F04AtanPositive.lo) = q11EdgeS003G032082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1655377340599 : Int) * 1099511627776 = (1655377340599 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G032082F04AtanPositive.hi) = q11EdgeS003G032082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G032082F04 : EV := ⟨⟨((1905086034507 : Rat) / 274877906944), ((1905086034659 : Rat) / 274877906944)⟩, ⟨((4222002973317 : Rat) / 2199023255552), ((4222002973495 : Rat) / 2199023255552)⟩, ⟨((1655377340597 : Rat) / 1099511627776), ((1655377340599 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G032082F04AtU_exact : edge q11EdgeS003G032082F04U q11EdgeS003G032082Y = q11EdgeS003G032082F04 := by
  refine q11Edge082_exact q11EdgeS003G032082F04U q11EdgeS003G032082Y q11EdgeS003G032082F04LogArgument q11EdgeS003G032082F04AtanArgument q11EdgeS003G032082F04LogValue q11EdgeS003G032082F04AtanValue q11EdgeS003G032082F04
    q11EdgeS003G032082F04LogArgument_exact q11EdgeS003G032082F04AtanArgument_exact q11EdgeS003G032082F04LogValue_exact q11EdgeS003G032082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082F04U = N3.frac (8855089342829610801181) (1301057368805372845000) := rfl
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
  have hInt18 : (0 : Int) * 1301057368805372845000 ≤ (8855089342829610801181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8855089342829610801181 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G032082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (260211473761074569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260211473761074568 rfl
  have hInt22 : (0 : Int) * 260211473761074569 ≤ (115704353365000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 115704353365000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G032082F04LogValue.lo = N3.frac (4222002973317) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G032082F04LogValue.hi = N3.frac (4222002973495) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4222002973317 : Int) * (2199023255552 : Int) = (4222002973317 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082F04LogValue.lo) = N3.frac (4222002973317) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4222002973495 : Int) * (2199023255552 : Int) = (4222002973495 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082F04LogValue.hi) = N3.frac (4222002973495) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G032082F04AtanValue.lo = N3.frac (1655377340597) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G032082F04AtanValue.hi = N3.frac (1655377340599) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4222002973317 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2022979717765 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082F04LogValue.lo) - (1 : Rat)) = N3.frac (2022979717765) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (572211082162062024536215257088000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8855089342829610801181 : Int) * (2022979717765 : Int) * (572211082162062024536215257088000 : Int) = (3582733227908261077011586981736093 : Int) * 1301057368805372845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G032082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082F04LogValue.lo) - (1 : Rat))) = N3.frac (3582733227908261077011586981736093) (572211082162062024536215257088000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (260211473761074569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4470399079391109566689181696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (115704353365000000 : Int) * (1655377340597 : Int) * (4470399079391109566689181696 : Int) = (2992724449513269500920390625 : Int) * 260211473761074569 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G032082Y * q11EdgeS003G032082F04AtanValue.lo) = N3.frac (2992724449513269500920390625) (4470399079391109566689181696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (572211082162062024536215257088000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4470399079391109566689181696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (572211082162062024536215257088000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((3582733227908261077011586981736093 : Int) * 4470399079391109566689181696 + (2992724449513269500920390625 : Int) * 572211082162062024536215257088000) * (572211082162062024536215257088000 : Int) = (3965801957445959573129396981736093 : Int) * 572211082162062024536215257088000 * 4470399079391109566689181696 := rfl
  have hBridge57 : ((q11EdgeS003G032082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082F04AtanValue.lo)) = N3.frac (3965801957445959573129396981736093) (572211082162062024536215257088000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4222002973495 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2022979717943 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082F04LogValue.hi) - (1 : Rat)) = N3.frac (2022979717943) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2861055410810310122681076285440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8855089342829610801181 : Int) * (2022979717943 : Int) * (2861055410810310122681076285440000 : Int) = (17913666141117511288081605631290683 : Int) * 1301057368805372845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G032082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082F04LogValue.hi) - (1 : Rat))) = N3.frac (17913666141117511288081605631290683) (2861055410810310122681076285440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (260211473761074569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4470399079391109566689181696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (115704353365000000 : Int) * (1655377340599 : Int) * (4470399079391109566689181696 : Int) = (2992724449516885261963046875 : Int) * 260211473761074569 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G032082Y * q11EdgeS003G032082F04AtanValue.hi) = N3.frac (2992724449516885261963046875) (4470399079391109566689181696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2861055410810310122681076285440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4470399079391109566689181696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2861055410810310122681076285440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((17913666141117511288081605631290683 : Int) * 4470399079391109566689181696 + (2992724449516885261963046875 : Int) * 2861055410810310122681076285440000) * (2861055410810310122681076285440000 : Int) = (19829009788808317855737955631290683 : Int) * 2861055410810310122681076285440000 * 4470399079391109566689181696 := rfl
  have hBridge77 : ((q11EdgeS003G032082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082F04AtanValue.hi)) = N3.frac (19829009788808317855737955631290683) (2861055410810310122681076285440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (572211082162062024536215257088000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7620344138028 : Int) * 572211082162062024536215257088000 ≤ (3965801957445959573129396981736093 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 326468838295545922235179538055168 rfl
  have hInt80 : (3965801957445959573129396981736093 : Int) * 1099511627776 < ((7620344138028 : Int)+1) * 572211082162062024536215257088000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 245742243866516102301035719032831 rfl
  have hBridge81 : (rdn ((q11EdgeS003G032082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082F04AtanValue.lo))) = N3.frac (7620344138028) 1099511627776 := root129_rdn_cert (7620344138028 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2861055410810310122681076285440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7620344138636 : Int)-1) * 2861055410810310122681076285440000 < (19829009788808317855737955631290683 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 572793611498094680882353178411007 rfl
  have hInt84 : (19829009788808317855737955631290683 : Int) * 1099511627776 ≤ (7620344138636 : Int) * 2861055410810310122681076285440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2288261799312215441798723107028992 rfl
  have hBridge85 : (rup ((q11EdgeS003G032082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082F04AtanValue.hi))) = N3.frac (7620344138636) 1099511627776 := root129_rup_cert (7620344138636 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G032082F04.g.lo = N3.frac (1905086034507) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7620344138028 : Int) * 274877906944 = (1905086034507 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G032082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082F04AtanValue.lo))) = q11EdgeS003G032082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G032082F04.g.hi = N3.frac (1905086034659) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7620344138636 : Int) * 274877906944 = (1905086034659 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G032082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082F04AtanValue.hi))) = q11EdgeS003G032082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G032082F04.l.lo = N3.frac (4222002973317) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4222002973317 : Int) * 2199023255552 = (4222002973317 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082F04LogValue.lo) = q11EdgeS003G032082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G032082F04.l.hi = N3.frac (4222002973495) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4222002973495 : Int) * 2199023255552 = (4222002973495 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082F04LogValue.hi) = q11EdgeS003G032082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G032082F04.a.lo = N3.frac (1655377340597) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1655377340597 : Int) * 1099511627776 = (1655377340597 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G032082F04AtanValue.lo = q11EdgeS003G032082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G032082F04.a.hi = N3.frac (1655377340599) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1655377340599 : Int) * 1099511627776 = (1655377340599 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G032082F04AtanValue.hi = q11EdgeS003G032082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G032082F04_exact : edge (q11EdgeS003G032082X + frequencyEdge 4) q11EdgeS003G032082Y = q11EdgeS003G032082F04 := by
  rw [q11EdgeS003G032082F04U_exact]
  exact q11EdgeS003G032082F04AtU_exact

end Li2Lean.P0.Q11Data
end
