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
def q11EdgeS003G032082F02U : Rat := ((6252974605218865111181 : Rat) / 1301057368805372845000)
def q11EdgeS003G032082F02LogArgument : Rat := ((39434378848202341659899116053902271491214761 : Rat) / 1692750276922759972597369339463394025000000)
def q11EdgeS003G032082F02AtanArgument : Rat := ((6252974605218865111181 : Rat) / 578521766825000000000)
theorem q11EdgeS003G032082F02U_exact : q11EdgeS003G032082X + frequencyEdge 2 = q11EdgeS003G032082F02U := by
  have hBridge1 : q11EdgeS003G032082X = N3.frac (3000331183205432998681) (1301057368805372845000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3000331183205432998681 : Int) * 2 + (5 : Int) * 1301057368805372845000) * (1301057368805372845000 : Int) = (6252974605218865111181 : Int) * 1301057368805372845000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G032082X + frequencyEdge 2) = N3.frac (6252974605218865111181) (1301057368805372845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G032082F02U = N3.frac (6252974605218865111181) (1301057368805372845000) := rfl
  have hInt9 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6252974605218865111181 : Int) * 1301057368805372845000 = (6252974605218865111181 : Int) * 1301057368805372845000 := rfl
  have hBridge12 : (q11EdgeS003G032082X + frequencyEdge 2) = q11EdgeS003G032082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G032082F02LogArgument_exact : q11EdgeS003G032082F02U ^ 2 + q11EdgeS003G032082Y ^ 2 = q11EdgeS003G032082F02LogArgument := by
  have hBridge1 : q11EdgeS003G032082F02U = N3.frac (6252974605218865111181) (1301057368805372845000) := rfl
  have hInt2 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1692750276922759972597369339463394025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6252974605218865111181 : Int) * (6252974605218865111181 : Int) * (1692750276922759972597369339463394025000000 : Int) = (39099691413512021989318491053902271491214761 : Int) * 1301057368805372845000 * 1301057368805372845000 := rfl
  have hBridge6 : (q11EdgeS003G032082F02U * q11EdgeS003G032082F02U) = N3.frac (39099691413512021989318491053902271491214761) (1692750276922759972597369339463394025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082F02U ^ 2) = (q11EdgeS003G032082F02U * q11EdgeS003G032082F02U) := pow_two q11EdgeS003G032082F02U
  have hBridge8 : (q11EdgeS003G032082F02U ^ 2) = N3.frac (39099691413512021989318491053902271491214761) (1692750276922759972597369339463394025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((39099691413512021989318491053902271491214761 : Int) * 67710011076910398903894773578535761 + (13387497387612786823225000000000000 : Int) * 1692750276922759972597369339463394025000000) * (1692750276922759972597369339463394025000000 : Int) = (39434378848202341659899116053902271491214761 : Int) * 1692750276922759972597369339463394025000000 * 67710011076910398903894773578535761 := rfl
  have hBridge21 : ((q11EdgeS003G032082F02U ^ 2) + (q11EdgeS003G032082Y ^ 2)) = N3.frac (39434378848202341659899116053902271491214761) (1692750276922759972597369339463394025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G032082F02LogArgument = N3.frac (39434378848202341659899116053902271491214761) (1692750276922759972597369339463394025000000) := rfl
  have hInt23 : (1692750276922759972597369339463394025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1692750276922759972597369339463394025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39434378848202341659899116053902271491214761 : Int) * 1692750276922759972597369339463394025000000 = (39434378848202341659899116053902271491214761 : Int) * 1692750276922759972597369339463394025000000 := rfl
  have hBridge26 : ((q11EdgeS003G032082F02U ^ 2) + (q11EdgeS003G032082Y ^ 2)) = q11EdgeS003G032082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G032082F02AtanArgument_exact : q11EdgeS003G032082F02U / q11EdgeS003G032082Y = q11EdgeS003G032082F02AtanArgument := by
  have hBridge1 : q11EdgeS003G032082F02U = N3.frac (6252974605218865111181) (1301057368805372845000) := rfl
  have hBridge2 : q11EdgeS003G032082Y = N3.frac (115704353365000000) (260211473761074569) := rfl
  have hInt3 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (260211473761074569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (578521766825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (115704353365000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6252974605218865111181 : Int) * 260211473761074569 * (578521766825000000000 : Int) = (6252974605218865111181 : Int) * 1301057368805372845000 * (115704353365000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G032082F02U / q11EdgeS003G032082Y) = N3.frac (6252974605218865111181) (578521766825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G032082F02AtanArgument = N3.frac (6252974605218865111181) (578521766825000000000) := rfl
  have hInt10 : (578521766825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (578521766825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6252974605218865111181 : Int) * 578521766825000000000 = (6252974605218865111181 : Int) * 578521766825000000000 := rfl
  have hBridge13 : (q11EdgeS003G032082F02U / q11EdgeS003G032082Y) = q11EdgeS003G032082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G032082F02LogK : Int := 5
def q11EdgeS003G032082F02LogDown : Rat := ((800445853355 : Rat) / 1099511627776)
def q11EdgeS003G032082F02LogUp : Rat := ((200111463339 : Rat) / 274877906944)
def q11EdgeS003G032082F02LogY : Rat := ((-299065774421 : Rat) / 1899957481131)
theorem q11EdgeS003G032082F02LogK_exact : logRed q11EdgeS003G032082F02LogArgument = q11EdgeS003G032082F02LogK := by
  have hBridge1 : q11EdgeS003G032082F02LogArgument = N3.frac (39434378848202341659899116053902271491214761) (1692750276922759972597369339463394025000000) := rfl
  have hInt2 : (1692750276922759972597369339463394025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (607331812900483766755720206352487143626841 : Int) * 39434378848202341659899116053902271491214761 + (-14148426453086348515653768721684447303684495 : Int) * 1692750276922759972597369339463394025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G032082F02LogArgument.num = (39434378848202341659899116053902271491214761 : Int) ∧ q11EdgeS003G032082F02LogArgument.den = (1692750276922759972597369339463394025000000 : Nat) := N3.canonical hInt2 (607331812900483766755720206352487143626841) (-14148426453086348515653768721684447303684495) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 39434378848202341659899116053902271491214761 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (39434378848202341659899116053902271491214761 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 39434378848202341659899116053902271491214761 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1692750276922759972597369339463394025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1692750276922759972597369339463394025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1692750276922759972597369339463394025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (1692750276922759972597369339463394025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (27084004430764159561557909431414304400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39434378848202341659899116053902271491214761 : Int) * 1 * (27084004430764159561557909431414304400000000 : Int) = (39434378848202341659899116053902271491214761 : Int) * 1692750276922759972597369339463394025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS003G032082F02LogArgument / pow2z (4 : Int)) = N3.frac (39434378848202341659899116053902271491214761) (27084004430764159561557909431414304400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (27084004430764159561557909431414304400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27084004430764159561557909431414304399999999 rfl
  have hInt41 : (4 : Int) * 27084004430764159561557909431414304400000000 < (39434378848202341659899116053902271491214761 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9967118821550386733465710436049596873644282 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G032082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (144 : Int) - 140 = 4 := rfl
  have he : (Nat.log2 q11EdgeS003G032082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G032082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 39434378848202341659899116053902271491214761 : Int) - (Nat.log2 1692750276922759972597369339463394025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G032082F02LogArgument (4) he hBridge42
theorem q11EdgeS003G032082F02LogDown_exact : rdn (q11EdgeS003G032082F02LogArgument / pow2z q11EdgeS003G032082F02LogK) = q11EdgeS003G032082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G032082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G032082F02LogK]
  have hBridge8 : pow2z q11EdgeS003G032082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082F02LogArgument = N3.frac (39434378848202341659899116053902271491214761) (1692750276922759972597369339463394025000000) := rfl
  have hInt10 : (1692750276922759972597369339463394025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (54168008861528319123115818862828608800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39434378848202341659899116053902271491214761 : Int) * 1 * (54168008861528319123115818862828608800000000 : Int) = (39434378848202341659899116053902271491214761 : Int) * 1692750276922759972597369339463394025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082F02LogArgument / pow2z q11EdgeS003G032082F02LogK) = N3.frac (39434378848202341659899116053902271491214761) (54168008861528319123115818862828608800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (54168008861528319123115818862828608800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (800445853355 : Int) * 54168008861528319123115818862828608800000000 ≤ (39434378848202341659899116053902271491214761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15183259889367940213168824105958226708801536 rfl
  have hInt18 : (39434378848202341659899116053902271491214761 : Int) * 1099511627776 < ((800445853355 : Int)+1) * 54168008861528319123115818862828608800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38984748972160378909946994756870382091198463 rfl
  have hBridge19 : (rdn (q11EdgeS003G032082F02LogArgument / pow2z q11EdgeS003G032082F02LogK)) = N3.frac (800445853355) 1099511627776 := root129_rdn_cert (800445853355 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G032082F02LogDown = N3.frac (800445853355) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (800445853355 : Int) * 1099511627776 = (800445853355 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G032082F02LogArgument / pow2z q11EdgeS003G032082F02LogK)) = q11EdgeS003G032082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G032082F02LogUp_exact : rup (q11EdgeS003G032082F02LogArgument / pow2z q11EdgeS003G032082F02LogK) = q11EdgeS003G032082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G032082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G032082F02LogK]
  have hBridge8 : pow2z q11EdgeS003G032082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082F02LogArgument = N3.frac (39434378848202341659899116053902271491214761) (1692750276922759972597369339463394025000000) := rfl
  have hInt10 : (1692750276922759972597369339463394025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (54168008861528319123115818862828608800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39434378848202341659899116053902271491214761 : Int) * 1 * (54168008861528319123115818862828608800000000 : Int) = (39434378848202341659899116053902271491214761 : Int) * 1692750276922759972597369339463394025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082F02LogArgument / pow2z q11EdgeS003G032082F02LogK) = N3.frac (39434378848202341659899116053902271491214761) (54168008861528319123115818862828608800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (54168008861528319123115818862828608800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((800445853356 : Int)-1) * 54168008861528319123115818862828608800000000 < (39434378848202341659899116053902271491214761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15183259889367940213168824105958226708801535 rfl
  have hInt18 : (39434378848202341659899116053902271491214761 : Int) * 1099511627776 ≤ (800445853356 : Int) * 54168008861528319123115818862828608800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38984748972160378909946994756870382091198464 rfl
  have hBridge19 : (rup (q11EdgeS003G032082F02LogArgument / pow2z q11EdgeS003G032082F02LogK)) = N3.frac (800445853356) 1099511627776 := root129_rup_cert (800445853356 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G032082F02LogUp = N3.frac (200111463339) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (800445853356 : Int) * 274877906944 = (200111463339 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G032082F02LogArgument / pow2z q11EdgeS003G032082F02LogK)) = q11EdgeS003G032082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G032082F02LogY_exact : logCoordinate q11EdgeS003G032082F02LogDown = q11EdgeS003G032082F02LogY := by
  have hBridge1 : q11EdgeS003G032082F02LogDown = N3.frac (800445853355) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((800445853355 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-299065774421 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G032082F02LogDown - (1 : Rat)) = N3.frac (-299065774421) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((800445853355 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1899957481131 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G032082F02LogDown + (1 : Rat)) = N3.frac (1899957481131) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1899957481131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1899957481131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-299065774421 : Int) * 1099511627776 * (1899957481131 : Int) = (-299065774421 : Int) * 1099511627776 * (1899957481131 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G032082F02LogDown - (1 : Rat)) / (q11EdgeS003G032082F02LogDown + (1 : Rat))) = N3.frac (-299065774421) (1899957481131) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G032082F02LogDown = ((q11EdgeS003G032082F02LogDown - (1 : Rat)) / (q11EdgeS003G032082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G032082F02LogDown = N3.frac (-299065774421) (1899957481131) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G032082F02LogY = N3.frac (-299065774421) (1899957481131) := rfl
  have hInt23 : (1899957481131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1899957481131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-299065774421 : Int) * 1899957481131 = (-299065774421 : Int) * 1899957481131 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G032082F02LogDown = q11EdgeS003G032082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G032082F02LogH0 : Rat := ((26441309458283317534027552798568745475534427896999670678949918777603602347337173887462202870836609853200024341296343715724748 : Rat) / 26221470336449871476520447155066862758369287769077014779456029686656327354487495044740595210605976609024286107990503258949265)
def q11EdgeS003G032082F02LogH1 : Rat := ((2457941552439045599453386270349272016395257088539361177685268361423915904821597643069358511204313363 : Rat) / 7263890294303950552646158546876923901789238300203631297633086176507741950499455395496284028243075865)
def q11EdgeS003G032082F02LogH2 : Rat := ((409712091031953338602629078172768750129301703135965952146577408344803592288 : Rat) / 2012248036843950396354949887276964495744286431297551921988827435705180906465)
def q11EdgeS003G032082F02LogH3 : Rat := ((16239839588808724326367004642829927780849803165839 : Rat) / 111486875427001041786698526141690510622133284440213)
def q11EdgeS003G032082F02LogH4 : Rat := ((500162787259660352498740 : Rat) / 4412024747906910714603419)
def q11EdgeS003G032082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G032082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G032082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G032082F02LogP1 : Rat := ((89440337430032457885241 : Rat) / 3609838430105654221039161)
def q11EdgeS003G032082F02LogP2 : Rat := ((7999573959598065093316439567255574317925628081 : Rat) / 13030933491467654234808918639937851890898695583921)
def q11EdgeS003G032082F02LogP3 : Rat := ((715484594242951778374884318628826258995282966341852148715425945052521 : Rat) / 47039564497650788486219607754526442757658643848514200773764797198302930281)
def q11EdgeS003G032082F02LogP4 : Rat := ((63993183535079465573919871673473444390073386209135585150760083474292511873051978698335742561 : Rat) / 169805227659053389542377732264655363937930245978786186178435780749531630011675580673939107153734241)
def q11EdgeS003G032082F02LogP5 : Rat := ((5723571928599504726202849790249177547789811252689669281713623681764321746921382465632362145170470916319733457442201 : Rat) / 612969436436490502048529933495069519026814519277125020818452642025732327767240143903026901027152699951217077849128647611801)
def q11EdgeS003G032082F02LogP6 : Rat := ((511918204599001345083289739637743692878479737882215811118401082463171978477024477667913623469124128464641949928674836184508797117448455441 : Rat) / 2212720628128648476952287995003971904173937110267764903645323610903115494926431601459010831063317387807616887724603239407842626090288072031146738961)
theorem q11EdgeS003G032082F02LogH6_exact : hsum (q11EdgeS003G032082F02LogY ^ 2) 6 0 = q11EdgeS003G032082F02LogH6 := by
  have hBridge1 : q11EdgeS003G032082F02LogY = N3.frac (-299065774421) (1899957481131) := rfl
  have hInt2 : (1899957481131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1899957481131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3609838430105654221039161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-299065774421 : Int) * (-299065774421 : Int) * (3609838430105654221039161 : Int) = (89440337430032457885241 : Int) * 1899957481131 * 1899957481131 := rfl
  have hBridge6 : (q11EdgeS003G032082F02LogY * q11EdgeS003G032082F02LogY) = N3.frac (89440337430032457885241) (3609838430105654221039161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082F02LogY ^ 2) = (q11EdgeS003G032082F02LogY * q11EdgeS003G032082F02LogY) := pow_two q11EdgeS003G032082F02LogY
  have hBridge8 : (q11EdgeS003G032082F02LogY ^ 2) = N3.frac (89440337430032457885241) (3609838430105654221039161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G032082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G032082F02LogH5_exact : hsum (q11EdgeS003G032082F02LogY ^ 2) 5 1 = q11EdgeS003G032082F02LogH5 := by
  have hBridge1 : q11EdgeS003G032082F02LogY = N3.frac (-299065774421) (1899957481131) := rfl
  have hInt2 : (1899957481131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1899957481131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3609838430105654221039161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-299065774421 : Int) * (-299065774421 : Int) * (3609838430105654221039161 : Int) = (89440337430032457885241 : Int) * 1899957481131 * 1899957481131 := rfl
  have hBridge6 : (q11EdgeS003G032082F02LogY * q11EdgeS003G032082F02LogY) = N3.frac (89440337430032457885241) (3609838430105654221039161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082F02LogY ^ 2) = (q11EdgeS003G032082F02LogY * q11EdgeS003G032082F02LogY) := pow_two q11EdgeS003G032082F02LogY
  have hBridge8 : (q11EdgeS003G032082F02LogY ^ 2) = N3.frac (89440337430032457885241) (3609838430105654221039161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3609838430105654221039161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (89440337430032457885241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3609838430105654221039161 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G032082F02LogY ^ 2) * q11EdgeS003G032082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G032082F02LogY ^ 2) * q11EdgeS003G032082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G032082F02LogY ^ 2) * q11EdgeS003G032082F02LogH6)) = q11EdgeS003G032082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082F02LogY ^ 2) 5 0 q11EdgeS003G032082F02LogH6 q11EdgeS003G032082F02LogH5 q11EdgeS003G032082F02LogH6_exact hBridge32
theorem q11EdgeS003G032082F02LogH4_exact : hsum (q11EdgeS003G032082F02LogY ^ 2) 4 2 = q11EdgeS003G032082F02LogH4 := by
  have hBridge1 : q11EdgeS003G032082F02LogY = N3.frac (-299065774421) (1899957481131) := rfl
  have hInt2 : (1899957481131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1899957481131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3609838430105654221039161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-299065774421 : Int) * (-299065774421 : Int) * (3609838430105654221039161 : Int) = (89440337430032457885241 : Int) * 1899957481131 * 1899957481131 := rfl
  have hBridge6 : (q11EdgeS003G032082F02LogY * q11EdgeS003G032082F02LogY) = N3.frac (89440337430032457885241) (3609838430105654221039161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082F02LogY ^ 2) = (q11EdgeS003G032082F02LogY * q11EdgeS003G032082F02LogY) := pow_two q11EdgeS003G032082F02LogY
  have hBridge8 : (q11EdgeS003G032082F02LogY ^ 2) = N3.frac (89440337430032457885241) (3609838430105654221039161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082F02LogH4 = N3.frac (500162787259660352498740) (4412024747906910714603419) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3609838430105654221039161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39708222731162196431430771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (89440337430032457885241 : Int) * (1 : Int) * (39708222731162196431430771 : Int) = (89440337430032457885241 : Int) * 3609838430105654221039161 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G032082F02LogY ^ 2) * q11EdgeS003G032082F02LogH5) = N3.frac (89440337430032457885241) (39708222731162196431430771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39708222731162196431430771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4412024747906910714603419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39708222731162196431430771 + (89440337430032457885241 : Int) * 9) * (4412024747906910714603419 : Int) = (500162787259660352498740 : Int) * 9 * 39708222731162196431430771 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G032082F02LogY ^ 2) * q11EdgeS003G032082F02LogH5)) = N3.frac (500162787259660352498740) (4412024747906910714603419) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4412024747906910714603419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4412024747906910714603419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (500162787259660352498740 : Int) * 4412024747906910714603419 = (500162787259660352498740 : Int) * 4412024747906910714603419 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G032082F02LogY ^ 2) * q11EdgeS003G032082F02LogH5)) = q11EdgeS003G032082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082F02LogY ^ 2) 4 1 q11EdgeS003G032082F02LogH5 q11EdgeS003G032082F02LogH4 q11EdgeS003G032082F02LogH5_exact hBridge32
theorem q11EdgeS003G032082F02LogH3_exact : hsum (q11EdgeS003G032082F02LogY ^ 2) 3 3 = q11EdgeS003G032082F02LogH3 := by
  have hBridge1 : q11EdgeS003G032082F02LogY = N3.frac (-299065774421) (1899957481131) := rfl
  have hInt2 : (1899957481131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1899957481131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3609838430105654221039161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-299065774421 : Int) * (-299065774421 : Int) * (3609838430105654221039161 : Int) = (89440337430032457885241 : Int) * 1899957481131 * 1899957481131 := rfl
  have hBridge6 : (q11EdgeS003G032082F02LogY * q11EdgeS003G032082F02LogY) = N3.frac (89440337430032457885241) (3609838430105654221039161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082F02LogY ^ 2) = (q11EdgeS003G032082F02LogY * q11EdgeS003G032082F02LogY) := pow_two q11EdgeS003G032082F02LogY
  have hBridge8 : (q11EdgeS003G032082F02LogY ^ 2) = N3.frac (89440337430032457885241) (3609838430105654221039161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082F02LogH3 = N3.frac (16239839588808724326367004642829927780849803165839) (111486875427001041786698526141690510622133284440213) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082F02LogH4 = N3.frac (500162787259660352498740) (4412024747906910714603419) := rfl
  have hInt19 : (3609838430105654221039161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4412024747906910714603419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15926696489571577398099789448812930088876183491459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (89440337430032457885241 : Int) * (500162787259660352498740 : Int) * (15926696489571577398099789448812930088876183491459 : Int) = (44734728462449561181030742002428241710517096340 : Int) * 3609838430105654221039161 * 4412024747906910714603419 := rfl
  have hBridge23 : ((q11EdgeS003G032082F02LogY ^ 2) * q11EdgeS003G032082F02LogH4) = N3.frac (44734728462449561181030742002428241710517096340) (15926696489571577398099789448812930088876183491459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15926696489571577398099789448812930088876183491459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (111486875427001041786698526141690510622133284440213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15926696489571577398099789448812930088876183491459 + (44734728462449561181030742002428241710517096340 : Int) * 7) * (111486875427001041786698526141690510622133284440213 : Int) = (16239839588808724326367004642829927780849803165839 : Int) * 7 * 15926696489571577398099789448812930088876183491459 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G032082F02LogY ^ 2) * q11EdgeS003G032082F02LogH4)) = N3.frac (16239839588808724326367004642829927780849803165839) (111486875427001041786698526141690510622133284440213) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (111486875427001041786698526141690510622133284440213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (111486875427001041786698526141690510622133284440213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16239839588808724326367004642829927780849803165839 : Int) * 111486875427001041786698526141690510622133284440213 = (16239839588808724326367004642829927780849803165839 : Int) * 111486875427001041786698526141690510622133284440213 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G032082F02LogY ^ 2) * q11EdgeS003G032082F02LogH4)) = q11EdgeS003G032082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082F02LogY ^ 2) 3 2 q11EdgeS003G032082F02LogH4 q11EdgeS003G032082F02LogH3 q11EdgeS003G032082F02LogH4_exact hBridge32
theorem q11EdgeS003G032082F02LogH2_exact : hsum (q11EdgeS003G032082F02LogY ^ 2) 2 4 = q11EdgeS003G032082F02LogH2 := by
  have hBridge1 : q11EdgeS003G032082F02LogY = N3.frac (-299065774421) (1899957481131) := rfl
  have hInt2 : (1899957481131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1899957481131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3609838430105654221039161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-299065774421 : Int) * (-299065774421 : Int) * (3609838430105654221039161 : Int) = (89440337430032457885241 : Int) * 1899957481131 * 1899957481131 := rfl
  have hBridge6 : (q11EdgeS003G032082F02LogY * q11EdgeS003G032082F02LogY) = N3.frac (89440337430032457885241) (3609838430105654221039161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082F02LogY ^ 2) = (q11EdgeS003G032082F02LogY * q11EdgeS003G032082F02LogY) := pow_two q11EdgeS003G032082F02LogY
  have hBridge8 : (q11EdgeS003G032082F02LogY ^ 2) = N3.frac (89440337430032457885241) (3609838430105654221039161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082F02LogH2 = N3.frac (409712091031953338602629078172768750129301703135965952146577408344803592288) (2012248036843950396354949887276964495744286431297551921988827435705180906465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082F02LogH3 = N3.frac (16239839588808724326367004642829927780849803165839) (111486875427001041786698526141690510622133284440213) := rfl
  have hInt19 : (3609838430105654221039161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (111486875427001041786698526141690510622133284440213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (402449607368790079270989977455392899148857286259510384397765487141036181293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (89440337430032457885241 : Int) * (16239839588808724326367004642829927780849803165839 : Int) * (402449607368790079270989977455392899148857286259510384397765487141036181293 : Int) = (1452496732632651866327820143475170196088883375291113549762384240753482199 : Int) * 3609838430105654221039161 * 111486875427001041786698526141690510622133284440213 := rfl
  have hBridge23 : ((q11EdgeS003G032082F02LogY ^ 2) * q11EdgeS003G032082F02LogH3) = N3.frac (1452496732632651866327820143475170196088883375291113549762384240753482199) (402449607368790079270989977455392899148857286259510384397765487141036181293) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (402449607368790079270989977455392899148857286259510384397765487141036181293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2012248036843950396354949887276964495744286431297551921988827435705180906465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 402449607368790079270989977455392899148857286259510384397765487141036181293 + (1452496732632651866327820143475170196088883375291113549762384240753482199 : Int) * 5) * (2012248036843950396354949887276964495744286431297551921988827435705180906465 : Int) = (409712091031953338602629078172768750129301703135965952146577408344803592288 : Int) * 5 * 402449607368790079270989977455392899148857286259510384397765487141036181293 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G032082F02LogY ^ 2) * q11EdgeS003G032082F02LogH3)) = N3.frac (409712091031953338602629078172768750129301703135965952146577408344803592288) (2012248036843950396354949887276964495744286431297551921988827435705180906465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2012248036843950396354949887276964495744286431297551921988827435705180906465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2012248036843950396354949887276964495744286431297551921988827435705180906465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (409712091031953338602629078172768750129301703135965952146577408344803592288 : Int) * 2012248036843950396354949887276964495744286431297551921988827435705180906465 = (409712091031953338602629078172768750129301703135965952146577408344803592288 : Int) * 2012248036843950396354949887276964495744286431297551921988827435705180906465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G032082F02LogY ^ 2) * q11EdgeS003G032082F02LogH3)) = q11EdgeS003G032082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082F02LogY ^ 2) 2 3 q11EdgeS003G032082F02LogH3 q11EdgeS003G032082F02LogH2 q11EdgeS003G032082F02LogH3_exact hBridge32
theorem q11EdgeS003G032082F02LogH1_exact : hsum (q11EdgeS003G032082F02LogY ^ 2) 1 5 = q11EdgeS003G032082F02LogH1 := by
  have hBridge1 : q11EdgeS003G032082F02LogY = N3.frac (-299065774421) (1899957481131) := rfl
  have hInt2 : (1899957481131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1899957481131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3609838430105654221039161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-299065774421 : Int) * (-299065774421 : Int) * (3609838430105654221039161 : Int) = (89440337430032457885241 : Int) * 1899957481131 * 1899957481131 := rfl
  have hBridge6 : (q11EdgeS003G032082F02LogY * q11EdgeS003G032082F02LogY) = N3.frac (89440337430032457885241) (3609838430105654221039161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082F02LogY ^ 2) = (q11EdgeS003G032082F02LogY * q11EdgeS003G032082F02LogY) := pow_two q11EdgeS003G032082F02LogY
  have hBridge8 : (q11EdgeS003G032082F02LogY ^ 2) = N3.frac (89440337430032457885241) (3609838430105654221039161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082F02LogH1 = N3.frac (2457941552439045599453386270349272016395257088539361177685268361423915904821597643069358511204313363) (7263890294303950552646158546876923901789238300203631297633086176507741950499455395496284028243075865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082F02LogH2 = N3.frac (409712091031953338602629078172768750129301703135965952146577408344803592288) (2012248036843950396354949887276964495744286431297551921988827435705180906465) := rfl
  have hInt19 : (3609838430105654221039161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2012248036843950396354949887276964495744286431297551921988827435705180906465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7263890294303950552646158546876923901789238300203631297633086176507741950499455395496284028243075865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (89440337430032457885241 : Int) * (409712091031953338602629078172768750129301703135965952146577408344803592288 : Int) * (7263890294303950552646158546876923901789238300203631297633086176507741950499455395496284028243075865 : Int) = (36644787671062081904666754723630715798844321804817411807572969254668587988445844570597168456621408 : Int) * 3609838430105654221039161 * 2012248036843950396354949887276964495744286431297551921988827435705180906465 := rfl
  have hBridge23 : ((q11EdgeS003G032082F02LogY ^ 2) * q11EdgeS003G032082F02LogH2) = N3.frac (36644787671062081904666754723630715798844321804817411807572969254668587988445844570597168456621408) (7263890294303950552646158546876923901789238300203631297633086176507741950499455395496284028243075865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7263890294303950552646158546876923901789238300203631297633086176507741950499455395496284028243075865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7263890294303950552646158546876923901789238300203631297633086176507741950499455395496284028243075865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7263890294303950552646158546876923901789238300203631297633086176507741950499455395496284028243075865 + (36644787671062081904666754723630715798844321804817411807572969254668587988445844570597168456621408 : Int) * 3) * (7263890294303950552646158546876923901789238300203631297633086176507741950499455395496284028243075865 : Int) = (2457941552439045599453386270349272016395257088539361177685268361423915904821597643069358511204313363 : Int) * 3 * 7263890294303950552646158546876923901789238300203631297633086176507741950499455395496284028243075865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G032082F02LogY ^ 2) * q11EdgeS003G032082F02LogH2)) = N3.frac (2457941552439045599453386270349272016395257088539361177685268361423915904821597643069358511204313363) (7263890294303950552646158546876923901789238300203631297633086176507741950499455395496284028243075865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7263890294303950552646158546876923901789238300203631297633086176507741950499455395496284028243075865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7263890294303950552646158546876923901789238300203631297633086176507741950499455395496284028243075865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2457941552439045599453386270349272016395257088539361177685268361423915904821597643069358511204313363 : Int) * 7263890294303950552646158546876923901789238300203631297633086176507741950499455395496284028243075865 = (2457941552439045599453386270349272016395257088539361177685268361423915904821597643069358511204313363 : Int) * 7263890294303950552646158546876923901789238300203631297633086176507741950499455395496284028243075865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G032082F02LogY ^ 2) * q11EdgeS003G032082F02LogH2)) = q11EdgeS003G032082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082F02LogY ^ 2) 1 4 q11EdgeS003G032082F02LogH2 q11EdgeS003G032082F02LogH1 q11EdgeS003G032082F02LogH2_exact hBridge32
theorem q11EdgeS003G032082F02LogH0_exact : hsum (q11EdgeS003G032082F02LogY ^ 2) 0 6 = q11EdgeS003G032082F02LogH0 := by
  have hBridge1 : q11EdgeS003G032082F02LogY = N3.frac (-299065774421) (1899957481131) := rfl
  have hInt2 : (1899957481131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1899957481131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3609838430105654221039161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-299065774421 : Int) * (-299065774421 : Int) * (3609838430105654221039161 : Int) = (89440337430032457885241 : Int) * 1899957481131 * 1899957481131 := rfl
  have hBridge6 : (q11EdgeS003G032082F02LogY * q11EdgeS003G032082F02LogY) = N3.frac (89440337430032457885241) (3609838430105654221039161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082F02LogY ^ 2) = (q11EdgeS003G032082F02LogY * q11EdgeS003G032082F02LogY) := pow_two q11EdgeS003G032082F02LogY
  have hBridge8 : (q11EdgeS003G032082F02LogY ^ 2) = N3.frac (89440337430032457885241) (3609838430105654221039161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082F02LogH0 = N3.frac (26441309458283317534027552798568745475534427896999670678949918777603602347337173887462202870836609853200024341296343715724748) (26221470336449871476520447155066862758369287769077014779456029686656327354487495044740595210605976609024286107990503258949265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082F02LogH1 = N3.frac (2457941552439045599453386270349272016395257088539361177685268361423915904821597643069358511204313363) (7263890294303950552646158546876923901789238300203631297633086176507741950499455395496284028243075865) := rfl
  have hInt19 : (3609838430105654221039161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7263890294303950552646158546876923901789238300203631297633086176507741950499455395496284028243075865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26221470336449871476520447155066862758369287769077014779456029686656327354487495044740595210605976609024286107990503258949265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (89440337430032457885241 : Int) * (2457941552439045599453386270349272016395257088539361177685268361423915904821597643069358511204313363 : Int) * (26221470336449871476520447155066862758369287769077014779456029686656327354487495044740595210605976609024286107990503258949265 : Int) = (219839121833446057507105643501882717165140127922655899493889090947274992849678842721607660230633244175738233305840456775483 : Int) * 3609838430105654221039161 * 7263890294303950552646158546876923901789238300203631297633086176507741950499455395496284028243075865 := rfl
  have hBridge23 : ((q11EdgeS003G032082F02LogY ^ 2) * q11EdgeS003G032082F02LogH1) = N3.frac (219839121833446057507105643501882717165140127922655899493889090947274992849678842721607660230633244175738233305840456775483) (26221470336449871476520447155066862758369287769077014779456029686656327354487495044740595210605976609024286107990503258949265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26221470336449871476520447155066862758369287769077014779456029686656327354487495044740595210605976609024286107990503258949265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (26221470336449871476520447155066862758369287769077014779456029686656327354487495044740595210605976609024286107990503258949265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 26221470336449871476520447155066862758369287769077014779456029686656327354487495044740595210605976609024286107990503258949265 + (219839121833446057507105643501882717165140127922655899493889090947274992849678842721607660230633244175738233305840456775483 : Int) * 1) * (26221470336449871476520447155066862758369287769077014779456029686656327354487495044740595210605976609024286107990503258949265 : Int) = (26441309458283317534027552798568745475534427896999670678949918777603602347337173887462202870836609853200024341296343715724748 : Int) * 1 * 26221470336449871476520447155066862758369287769077014779456029686656327354487495044740595210605976609024286107990503258949265 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G032082F02LogY ^ 2) * q11EdgeS003G032082F02LogH1)) = N3.frac (26441309458283317534027552798568745475534427896999670678949918777603602347337173887462202870836609853200024341296343715724748) (26221470336449871476520447155066862758369287769077014779456029686656327354487495044740595210605976609024286107990503258949265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (26221470336449871476520447155066862758369287769077014779456029686656327354487495044740595210605976609024286107990503258949265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26221470336449871476520447155066862758369287769077014779456029686656327354487495044740595210605976609024286107990503258949265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (26441309458283317534027552798568745475534427896999670678949918777603602347337173887462202870836609853200024341296343715724748 : Int) * 26221470336449871476520447155066862758369287769077014779456029686656327354487495044740595210605976609024286107990503258949265 = (26441309458283317534027552798568745475534427896999670678949918777603602347337173887462202870836609853200024341296343715724748 : Int) * 26221470336449871476520447155066862758369287769077014779456029686656327354487495044740595210605976609024286107990503258949265 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G032082F02LogY ^ 2) * q11EdgeS003G032082F02LogH1)) = q11EdgeS003G032082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082F02LogY ^ 2) 0 5 q11EdgeS003G032082F02LogH1 q11EdgeS003G032082F02LogH0 q11EdgeS003G032082F02LogH1_exact hBridge32
theorem q11EdgeS003G032082F02LogP0_exact : (q11EdgeS003G032082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G032082F02LogP0 := by
  have hBridge1 : q11EdgeS003G032082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G032082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G032082F02LogP1_exact : (q11EdgeS003G032082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G032082F02LogP1 := by
  have hBridge1 : q11EdgeS003G032082F02LogP1 = N3.frac (89440337430032457885241) (3609838430105654221039161) := rfl
  have hBridge2 : q11EdgeS003G032082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G032082F02LogY = N3.frac (-299065774421) (1899957481131) := rfl
  have hInt4 : (1899957481131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1899957481131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3609838430105654221039161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-299065774421 : Int) * (-299065774421 : Int) * (3609838430105654221039161 : Int) = (89440337430032457885241 : Int) * 1899957481131 * 1899957481131 := rfl
  have hBridge8 : (q11EdgeS003G032082F02LogY * q11EdgeS003G032082F02LogY) = N3.frac (89440337430032457885241) (3609838430105654221039161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082F02LogY ^ 2) = (q11EdgeS003G032082F02LogY * q11EdgeS003G032082F02LogY) := pow_two q11EdgeS003G032082F02LogY
  have hBridge10 : (q11EdgeS003G032082F02LogY ^ 2) = N3.frac (89440337430032457885241) (3609838430105654221039161) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3609838430105654221039161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3609838430105654221039161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (89440337430032457885241 : Int) * (3609838430105654221039161 : Int) = (89440337430032457885241 : Int) * 1 * 3609838430105654221039161 := rfl
  have hBridge15 : (q11EdgeS003G032082F02LogP0 * (q11EdgeS003G032082F02LogY ^ 2)) = N3.frac (89440337430032457885241) (3609838430105654221039161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3609838430105654221039161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3609838430105654221039161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (89440337430032457885241 : Int) * 3609838430105654221039161 = (89440337430032457885241 : Int) * 3609838430105654221039161 := rfl
  have hBridge19 : (q11EdgeS003G032082F02LogP0 * (q11EdgeS003G032082F02LogY ^ 2)) = q11EdgeS003G032082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082F02LogY ^ 2) 0 q11EdgeS003G032082F02LogP0 q11EdgeS003G032082F02LogP1 q11EdgeS003G032082F02LogP0_exact hBridge19
theorem q11EdgeS003G032082F02LogP2_exact : (q11EdgeS003G032082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G032082F02LogP2 := by
  have hBridge1 : q11EdgeS003G032082F02LogP2 = N3.frac (7999573959598065093316439567255574317925628081) (13030933491467654234808918639937851890898695583921) := rfl
  have hBridge2 : q11EdgeS003G032082F02LogP1 = N3.frac (89440337430032457885241) (3609838430105654221039161) := rfl
  have hBridge3 : q11EdgeS003G032082F02LogY = N3.frac (-299065774421) (1899957481131) := rfl
  have hInt4 : (1899957481131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1899957481131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3609838430105654221039161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-299065774421 : Int) * (-299065774421 : Int) * (3609838430105654221039161 : Int) = (89440337430032457885241 : Int) * 1899957481131 * 1899957481131 := rfl
  have hBridge8 : (q11EdgeS003G032082F02LogY * q11EdgeS003G032082F02LogY) = N3.frac (89440337430032457885241) (3609838430105654221039161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082F02LogY ^ 2) = (q11EdgeS003G032082F02LogY * q11EdgeS003G032082F02LogY) := pow_two q11EdgeS003G032082F02LogY
  have hBridge10 : (q11EdgeS003G032082F02LogY ^ 2) = N3.frac (89440337430032457885241) (3609838430105654221039161) := hBridge9.trans hBridge8
  have hInt11 : (3609838430105654221039161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3609838430105654221039161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13030933491467654234808918639937851890898695583921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (89440337430032457885241 : Int) * (89440337430032457885241 : Int) * (13030933491467654234808918639937851890898695583921 : Int) = (7999573959598065093316439567255574317925628081 : Int) * 3609838430105654221039161 * 3609838430105654221039161 := rfl
  have hBridge15 : (q11EdgeS003G032082F02LogP1 * (q11EdgeS003G032082F02LogY ^ 2)) = N3.frac (7999573959598065093316439567255574317925628081) (13030933491467654234808918639937851890898695583921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13030933491467654234808918639937851890898695583921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13030933491467654234808918639937851890898695583921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7999573959598065093316439567255574317925628081 : Int) * 13030933491467654234808918639937851890898695583921 = (7999573959598065093316439567255574317925628081 : Int) * 13030933491467654234808918639937851890898695583921 := rfl
  have hBridge19 : (q11EdgeS003G032082F02LogP1 * (q11EdgeS003G032082F02LogY ^ 2)) = q11EdgeS003G032082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082F02LogY ^ 2) 1 q11EdgeS003G032082F02LogP1 q11EdgeS003G032082F02LogP2 q11EdgeS003G032082F02LogP1_exact hBridge19
theorem q11EdgeS003G032082F02LogP3_exact : (q11EdgeS003G032082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G032082F02LogP3 := by
  have hBridge1 : q11EdgeS003G032082F02LogP3 = N3.frac (715484594242951778374884318628826258995282966341852148715425945052521) (47039564497650788486219607754526442757658643848514200773764797198302930281) := rfl
  have hBridge2 : q11EdgeS003G032082F02LogP2 = N3.frac (7999573959598065093316439567255574317925628081) (13030933491467654234808918639937851890898695583921) := rfl
  have hBridge3 : q11EdgeS003G032082F02LogY = N3.frac (-299065774421) (1899957481131) := rfl
  have hInt4 : (1899957481131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1899957481131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3609838430105654221039161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-299065774421 : Int) * (-299065774421 : Int) * (3609838430105654221039161 : Int) = (89440337430032457885241 : Int) * 1899957481131 * 1899957481131 := rfl
  have hBridge8 : (q11EdgeS003G032082F02LogY * q11EdgeS003G032082F02LogY) = N3.frac (89440337430032457885241) (3609838430105654221039161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082F02LogY ^ 2) = (q11EdgeS003G032082F02LogY * q11EdgeS003G032082F02LogY) := pow_two q11EdgeS003G032082F02LogY
  have hBridge10 : (q11EdgeS003G032082F02LogY ^ 2) = N3.frac (89440337430032457885241) (3609838430105654221039161) := hBridge9.trans hBridge8
  have hInt11 : (13030933491467654234808918639937851890898695583921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3609838430105654221039161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (47039564497650788486219607754526442757658643848514200773764797198302930281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7999573959598065093316439567255574317925628081 : Int) * (89440337430032457885241 : Int) * (47039564497650788486219607754526442757658643848514200773764797198302930281 : Int) = (715484594242951778374884318628826258995282966341852148715425945052521 : Int) * 13030933491467654234808918639937851890898695583921 * 3609838430105654221039161 := rfl
  have hBridge15 : (q11EdgeS003G032082F02LogP2 * (q11EdgeS003G032082F02LogY ^ 2)) = N3.frac (715484594242951778374884318628826258995282966341852148715425945052521) (47039564497650788486219607754526442757658643848514200773764797198302930281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (47039564497650788486219607754526442757658643848514200773764797198302930281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (47039564497650788486219607754526442757658643848514200773764797198302930281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (715484594242951778374884318628826258995282966341852148715425945052521 : Int) * 47039564497650788486219607754526442757658643848514200773764797198302930281 = (715484594242951778374884318628826258995282966341852148715425945052521 : Int) * 47039564497650788486219607754526442757658643848514200773764797198302930281 := rfl
  have hBridge19 : (q11EdgeS003G032082F02LogP2 * (q11EdgeS003G032082F02LogY ^ 2)) = q11EdgeS003G032082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082F02LogY ^ 2) 2 q11EdgeS003G032082F02LogP2 q11EdgeS003G032082F02LogP3 q11EdgeS003G032082F02LogP2_exact hBridge19
theorem q11EdgeS003G032082F02LogP4_exact : (q11EdgeS003G032082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G032082F02LogP4 := by
  have hBridge1 : q11EdgeS003G032082F02LogP4 = N3.frac (63993183535079465573919871673473444390073386209135585150760083474292511873051978698335742561) (169805227659053389542377732264655363937930245978786186178435780749531630011675580673939107153734241) := rfl
  have hBridge2 : q11EdgeS003G032082F02LogP3 = N3.frac (715484594242951778374884318628826258995282966341852148715425945052521) (47039564497650788486219607754526442757658643848514200773764797198302930281) := rfl
  have hBridge3 : q11EdgeS003G032082F02LogY = N3.frac (-299065774421) (1899957481131) := rfl
  have hInt4 : (1899957481131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1899957481131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3609838430105654221039161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-299065774421 : Int) * (-299065774421 : Int) * (3609838430105654221039161 : Int) = (89440337430032457885241 : Int) * 1899957481131 * 1899957481131 := rfl
  have hBridge8 : (q11EdgeS003G032082F02LogY * q11EdgeS003G032082F02LogY) = N3.frac (89440337430032457885241) (3609838430105654221039161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082F02LogY ^ 2) = (q11EdgeS003G032082F02LogY * q11EdgeS003G032082F02LogY) := pow_two q11EdgeS003G032082F02LogY
  have hBridge10 : (q11EdgeS003G032082F02LogY ^ 2) = N3.frac (89440337430032457885241) (3609838430105654221039161) := hBridge9.trans hBridge8
  have hInt11 : (47039564497650788486219607754526442757658643848514200773764797198302930281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3609838430105654221039161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (169805227659053389542377732264655363937930245978786186178435780749531630011675580673939107153734241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (715484594242951778374884318628826258995282966341852148715425945052521 : Int) * (89440337430032457885241 : Int) * (169805227659053389542377732264655363937930245978786186178435780749531630011675580673939107153734241 : Int) = (63993183535079465573919871673473444390073386209135585150760083474292511873051978698335742561 : Int) * 47039564497650788486219607754526442757658643848514200773764797198302930281 * 3609838430105654221039161 := rfl
  have hBridge15 : (q11EdgeS003G032082F02LogP3 * (q11EdgeS003G032082F02LogY ^ 2)) = N3.frac (63993183535079465573919871673473444390073386209135585150760083474292511873051978698335742561) (169805227659053389542377732264655363937930245978786186178435780749531630011675580673939107153734241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (169805227659053389542377732264655363937930245978786186178435780749531630011675580673939107153734241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (169805227659053389542377732264655363937930245978786186178435780749531630011675580673939107153734241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63993183535079465573919871673473444390073386209135585150760083474292511873051978698335742561 : Int) * 169805227659053389542377732264655363937930245978786186178435780749531630011675580673939107153734241 = (63993183535079465573919871673473444390073386209135585150760083474292511873051978698335742561 : Int) * 169805227659053389542377732264655363937930245978786186178435780749531630011675580673939107153734241 := rfl
  have hBridge19 : (q11EdgeS003G032082F02LogP3 * (q11EdgeS003G032082F02LogY ^ 2)) = q11EdgeS003G032082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082F02LogY ^ 2) 3 q11EdgeS003G032082F02LogP3 q11EdgeS003G032082F02LogP4 q11EdgeS003G032082F02LogP3_exact hBridge19
theorem q11EdgeS003G032082F02LogP5_exact : (q11EdgeS003G032082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G032082F02LogP5 := by
  have hBridge1 : q11EdgeS003G032082F02LogP5 = N3.frac (5723571928599504726202849790249177547789811252689669281713623681764321746921382465632362145170470916319733457442201) (612969436436490502048529933495069519026814519277125020818452642025732327767240143903026901027152699951217077849128647611801) := rfl
  have hBridge2 : q11EdgeS003G032082F02LogP4 = N3.frac (63993183535079465573919871673473444390073386209135585150760083474292511873051978698335742561) (169805227659053389542377732264655363937930245978786186178435780749531630011675580673939107153734241) := rfl
  have hBridge3 : q11EdgeS003G032082F02LogY = N3.frac (-299065774421) (1899957481131) := rfl
  have hInt4 : (1899957481131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1899957481131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3609838430105654221039161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-299065774421 : Int) * (-299065774421 : Int) * (3609838430105654221039161 : Int) = (89440337430032457885241 : Int) * 1899957481131 * 1899957481131 := rfl
  have hBridge8 : (q11EdgeS003G032082F02LogY * q11EdgeS003G032082F02LogY) = N3.frac (89440337430032457885241) (3609838430105654221039161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082F02LogY ^ 2) = (q11EdgeS003G032082F02LogY * q11EdgeS003G032082F02LogY) := pow_two q11EdgeS003G032082F02LogY
  have hBridge10 : (q11EdgeS003G032082F02LogY ^ 2) = N3.frac (89440337430032457885241) (3609838430105654221039161) := hBridge9.trans hBridge8
  have hInt11 : (169805227659053389542377732264655363937930245978786186178435780749531630011675580673939107153734241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3609838430105654221039161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (612969436436490502048529933495069519026814519277125020818452642025732327767240143903026901027152699951217077849128647611801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (63993183535079465573919871673473444390073386209135585150760083474292511873051978698335742561 : Int) * (89440337430032457885241 : Int) * (612969436436490502048529933495069519026814519277125020818452642025732327767240143903026901027152699951217077849128647611801 : Int) = (5723571928599504726202849790249177547789811252689669281713623681764321746921382465632362145170470916319733457442201 : Int) * 169805227659053389542377732264655363937930245978786186178435780749531630011675580673939107153734241 * 3609838430105654221039161 := rfl
  have hBridge15 : (q11EdgeS003G032082F02LogP4 * (q11EdgeS003G032082F02LogY ^ 2)) = N3.frac (5723571928599504726202849790249177547789811252689669281713623681764321746921382465632362145170470916319733457442201) (612969436436490502048529933495069519026814519277125020818452642025732327767240143903026901027152699951217077849128647611801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (612969436436490502048529933495069519026814519277125020818452642025732327767240143903026901027152699951217077849128647611801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (612969436436490502048529933495069519026814519277125020818452642025732327767240143903026901027152699951217077849128647611801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5723571928599504726202849790249177547789811252689669281713623681764321746921382465632362145170470916319733457442201 : Int) * 612969436436490502048529933495069519026814519277125020818452642025732327767240143903026901027152699951217077849128647611801 = (5723571928599504726202849790249177547789811252689669281713623681764321746921382465632362145170470916319733457442201 : Int) * 612969436436490502048529933495069519026814519277125020818452642025732327767240143903026901027152699951217077849128647611801 := rfl
  have hBridge19 : (q11EdgeS003G032082F02LogP4 * (q11EdgeS003G032082F02LogY ^ 2)) = q11EdgeS003G032082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082F02LogY ^ 2) 4 q11EdgeS003G032082F02LogP4 q11EdgeS003G032082F02LogP5 q11EdgeS003G032082F02LogP4_exact hBridge19
theorem q11EdgeS003G032082F02LogP6_exact : (q11EdgeS003G032082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G032082F02LogP6 := by
  have hBridge1 : q11EdgeS003G032082F02LogP6 = N3.frac (511918204599001345083289739637743692878479737882215811118401082463171978477024477667913623469124128464641949928674836184508797117448455441) (2212720628128648476952287995003971904173937110267764903645323610903115494926431601459010831063317387807616887724603239407842626090288072031146738961) := rfl
  have hBridge2 : q11EdgeS003G032082F02LogP5 = N3.frac (5723571928599504726202849790249177547789811252689669281713623681764321746921382465632362145170470916319733457442201) (612969436436490502048529933495069519026814519277125020818452642025732327767240143903026901027152699951217077849128647611801) := rfl
  have hBridge3 : q11EdgeS003G032082F02LogY = N3.frac (-299065774421) (1899957481131) := rfl
  have hInt4 : (1899957481131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1899957481131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3609838430105654221039161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-299065774421 : Int) * (-299065774421 : Int) * (3609838430105654221039161 : Int) = (89440337430032457885241 : Int) * 1899957481131 * 1899957481131 := rfl
  have hBridge8 : (q11EdgeS003G032082F02LogY * q11EdgeS003G032082F02LogY) = N3.frac (89440337430032457885241) (3609838430105654221039161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082F02LogY ^ 2) = (q11EdgeS003G032082F02LogY * q11EdgeS003G032082F02LogY) := pow_two q11EdgeS003G032082F02LogY
  have hBridge10 : (q11EdgeS003G032082F02LogY ^ 2) = N3.frac (89440337430032457885241) (3609838430105654221039161) := hBridge9.trans hBridge8
  have hInt11 : (612969436436490502048529933495069519026814519277125020818452642025732327767240143903026901027152699951217077849128647611801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3609838430105654221039161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2212720628128648476952287995003971904173937110267764903645323610903115494926431601459010831063317387807616887724603239407842626090288072031146738961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5723571928599504726202849790249177547789811252689669281713623681764321746921382465632362145170470916319733457442201 : Int) * (89440337430032457885241 : Int) * (2212720628128648476952287995003971904173937110267764903645323610903115494926431601459010831063317387807616887724603239407842626090288072031146738961 : Int) = (511918204599001345083289739637743692878479737882215811118401082463171978477024477667913623469124128464641949928674836184508797117448455441 : Int) * 612969436436490502048529933495069519026814519277125020818452642025732327767240143903026901027152699951217077849128647611801 * 3609838430105654221039161 := rfl
  have hBridge15 : (q11EdgeS003G032082F02LogP5 * (q11EdgeS003G032082F02LogY ^ 2)) = N3.frac (511918204599001345083289739637743692878479737882215811118401082463171978477024477667913623469124128464641949928674836184508797117448455441) (2212720628128648476952287995003971904173937110267764903645323610903115494926431601459010831063317387807616887724603239407842626090288072031146738961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2212720628128648476952287995003971904173937110267764903645323610903115494926431601459010831063317387807616887724603239407842626090288072031146738961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2212720628128648476952287995003971904173937110267764903645323610903115494926431601459010831063317387807616887724603239407842626090288072031146738961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (511918204599001345083289739637743692878479737882215811118401082463171978477024477667913623469124128464641949928674836184508797117448455441 : Int) * 2212720628128648476952287995003971904173937110267764903645323610903115494926431601459010831063317387807616887724603239407842626090288072031146738961 = (511918204599001345083289739637743692878479737882215811118401082463171978477024477667913623469124128464641949928674836184508797117448455441 : Int) * 2212720628128648476952287995003971904173937110267764903645323610903115494926431601459010831063317387807616887724603239407842626090288072031146738961 := rfl
  have hBridge19 : (q11EdgeS003G032082F02LogP5 * (q11EdgeS003G032082F02LogY ^ 2)) = q11EdgeS003G032082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082F02LogY ^ 2) 5 q11EdgeS003G032082F02LogP5 q11EdgeS003G032082F02LogP6 q11EdgeS003G032082F02LogP5_exact hBridge19
def q11EdgeS003G032082F02LogPositive : QI := ⟨((865393553217 : Rat) / 274877906944), ((3461574213035 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G032082F02LogPositive_exact : logPos q11EdgeS003G032082F02LogArgument q11EdgeS003G032082F02LogK = q11EdgeS003G032082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G032082F02LogArgument q11EdgeS003G032082F02LogK q11EdgeS003G032082F02LogDown q11EdgeS003G032082F02LogUp q11EdgeS003G032082F02LogY q11EdgeS003G032082F02LogH0 q11EdgeS003G032082F02LogP6 q11EdgeS003G032082F02LogPositive
    q11EdgeS003G032082F02LogDown_exact q11EdgeS003G032082F02LogUp_exact q11EdgeS003G032082F02LogY_exact q11EdgeS003G032082F02LogH0_exact q11EdgeS003G032082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082F02LogDown = N3.frac (800445853355) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G032082F02LogUp = N3.frac (200111463339) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G032082F02LogY = N3.frac (-299065774421) (1899957481131) := rfl
  have hBridge7 : q11EdgeS003G032082F02LogH0 = N3.frac (26441309458283317534027552798568745475534427896999670678949918777603602347337173887462202870836609853200024341296343715724748) (26221470336449871476520447155066862758369287769077014779456029686656327354487495044740595210605976609024286107990503258949265) := rfl
  have hBridge8 : q11EdgeS003G032082F02LogP6 = N3.frac (511918204599001345083289739637743692878479737882215811118401082463171978477024477667913623469124128464641949928674836184508797117448455441) (2212720628128648476952287995003971904173937110267764903645323610903115494926431601459010831063317387807616887724603239407842626090288072031146738961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (800445853355 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 800445853354 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G032082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1899957481131 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1899957481130 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-299065774421 : Int) * 1 < (0 : Int) * 1899957481131 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 299065774420 rfl
  have hBridge16 : q11EdgeS003G032082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G032082F02LogY) = N3.frac (299065774421) (1899957481131) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-299065774421) (1899957481131))
  have hInt18 : (1899957481131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (26221470336449871476520447155066862758369287769077014779456029686656327354487495044740595210605976609024286107990503258949265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (49819678731992532907378472585158631530277782678846051393124137649829514922095434014643185425644613774216087437343112023942292163123818715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-299065774421 : Int) * (26441309458283317534027552798568745475534427896999670678949918777603602347337173887462202870836609853200024341296343715724748 : Int) * (49819678731992532907378472585158631530277782678846051393124137649829514922095434014643185425644613774216087437343112023942292163123818715 : Int) = (-7907690689846812351538998096855427686047143587863392933982124322299071006565725335855422803933360161905504404645841444399018435895070908 : Int) * 1899957481131 * 26221470336449871476520447155066862758369287769077014779456029686656327354487495044740595210605976609024286107990503258949265 := rfl
  have hBridge22 : (q11EdgeS003G032082F02LogY * q11EdgeS003G032082F02LogH0) = N3.frac (-7907690689846812351538998096855427686047143587863392933982124322299071006565725335855422803933360161905504404645841444399018435895070908) (49819678731992532907378472585158631530277782678846051393124137649829514922095434014643185425644613774216087437343112023942292163123818715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (49819678731992532907378472585158631530277782678846051393124137649829514922095434014643185425644613774216087437343112023942292163123818715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49819678731992532907378472585158631530277782678846051393124137649829514922095434014643185425644613774216087437343112023942292163123818715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-7907690689846812351538998096855427686047143587863392933982124322299071006565725335855422803933360161905504404645841444399018435895070908 : Int) * (49819678731992532907378472585158631530277782678846051393124137649829514922095434014643185425644613774216087437343112023942292163123818715 : Int) = (-15815381379693624703077996193710855372094287175726785867964248644598142013131450671710845607866720323811008809291682888798036871790141816 : Int) * 1 * 49819678731992532907378472585158631530277782678846051393124137649829514922095434014643185425644613774216087437343112023942292163123818715 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G032082F02LogY * q11EdgeS003G032082F02LogH0)) = N3.frac (-15815381379693624703077996193710855372094287175726785867964248644598142013131450671710845607866720323811008809291682888798036871790141816) (49819678731992532907378472585158631530277782678846051393124137649829514922095434014643185425644613774216087437343112023942292163123818715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1899957481131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2212720628128648476952287995003971904173937110267764903645323610903115494926431601459010831063317387807616887724603239407842626090288072031146738961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4204075111065911106489608606655036771394607257323547603275253967578844843820799395662220683129907474511754472417094804761687631873355987918471849133786340044891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (299065774421 : Int) * (511918204599001345083289739637743692878479737882215811118401082463171978477024477667913623469124128464641949928674836184508797117448455441 : Int) * (4204075111065911106489608606655036771394607257323547603275253967578844843820799395662220683129907474511754472417094804761687631873355987918471849133786340044891 : Int) = (153097214298608261030554706731085277511810925454901962035575281850133209955338069569527607866129808061854834471902645597815436253416894818012976074661 : Int) * 1899957481131 * 2212720628128648476952287995003971904173937110267764903645323610903115494926431601459010831063317387807616887724603239407842626090288072031146738961 := rfl
  have hBridge32 : ((-q11EdgeS003G032082F02LogY) * q11EdgeS003G032082F02LogP6) = N3.frac (153097214298608261030554706731085277511810925454901962035575281850133209955338069569527607866129808061854834471902645597815436253416894818012976074661) (4204075111065911106489608606655036771394607257323547603275253967578844843820799395662220683129907474511754472417094804761687631873355987918471849133786340044891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1899957481131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1899957481131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3609838430105654221039161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-299065774421 : Int) * (-299065774421 : Int) * (3609838430105654221039161 : Int) = (89440337430032457885241 : Int) * 1899957481131 * 1899957481131 := rfl
  have hBridge37 : (q11EdgeS003G032082F02LogY * q11EdgeS003G032082F02LogY) = N3.frac (89440337430032457885241) (3609838430105654221039161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G032082F02LogY ^ 2) = (q11EdgeS003G032082F02LogY * q11EdgeS003G032082F02LogY) := pow_two q11EdgeS003G032082F02LogY
  have hBridge39 : (q11EdgeS003G032082F02LogY ^ 2) = N3.frac (89440337430032457885241) (3609838430105654221039161) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3609838430105654221039161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3609838430105654221039161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3609838430105654221039161 - (89440337430032457885241 : Int) * 1) * (3609838430105654221039161 : Int) = (3520398092675621763153920 : Int) * 1 * 3609838430105654221039161 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G032082F02LogY ^ 2)) = N3.frac (3520398092675621763153920) (3609838430105654221039161) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4204075111065911106489608606655036771394607257323547603275253967578844843820799395662220683129907474511754472417094804761687631873355987918471849133786340044891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3609838430105654221039161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4099911474993165616910330621613824508573273112411828863844083376971685137139304150693558659167440232254907229412720345640061150341332390842812951676411466219520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3520398092675621763153920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (153097214298608261030554706731085277511810925454901962035575281850133209955338069569527607866129808061854834471902645597815436253416894818012976074661 : Int) * 3609838430105654221039161 * (4099911474993165616910330621613824508573273112411828863844083376971685137139304150693558659167440232254907229412720345640061150341332390842812951676411466219520 : Int) = (153097214298608261030554706731085277511810925454901962035575281850133209955338069569527607866129808061854834471902645597815436253416894818012976074661 : Int) * 4204075111065911106489608606655036771394607257323547603275253967578844843820799395662220683129907474511754472417094804761687631873355987918471849133786340044891 * (3520398092675621763153920 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G032082F02LogY) * q11EdgeS003G032082F02LogP6) / ((1 : Rat) - (q11EdgeS003G032082F02LogY ^ 2))) = N3.frac (153097214298608261030554706731085277511810925454901962035575281850133209955338069569527607866129808061854834471902645597815436253416894818012976074661) (4099911474993165616910330621613824508573273112411828863844083376971685137139304150693558659167440232254907229412720345640061150341332390842812951676411466219520) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4099911474993165616910330621613824508573273112411828863844083376971685137139304150693558659167440232254907229412720345640061150341332390842812951676411466219520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2049955737496582808455165310806912254286636556205914431922041688485842568569652075346779329583720116127453614706360172820030575170666195421406475838205733109760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (153097214298608261030554706731085277511810925454901962035575281850133209955338069569527607866129808061854834471902645597815436253416894818012976074661 : Int) * (2049955737496582808455165310806912254286636556205914431922041688485842568569652075346779329583720116127453614706360172820030575170666195421406475838205733109760 : Int) = (153097214298608261030554706731085277511810925454901962035575281850133209955338069569527607866129808061854834471902645597815436253416894818012976074661 : Int) * 1 * 4099911474993165616910330621613824508573273112411828863844083376971685137139304150693558659167440232254907229412720345640061150341332390842812951676411466219520 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G032082F02LogY) * q11EdgeS003G032082F02LogP6) / ((1 : Rat) - (q11EdgeS003G032082F02LogY ^ 2)))) = N3.frac (153097214298608261030554706731085277511810925454901962035575281850133209955338069569527607866129808061854834471902645597815436253416894818012976074661) (2049955737496582808455165310806912254286636556205914431922041688485842568569652075346779329583720116127453614706360172820030575170666195421406475838205733109760) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS003G032082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS003G032082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G032082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G032082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((200111463339 : Int) * 1099511627776 - (800445853355 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G032082F02LogUp - q11EdgeS003G032082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (800445853355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (800445853355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (800445853355 : Int) = (1 : Int) * 1099511627776 * (800445853355 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G032082F02LogUp - q11EdgeS003G032082F02LogDown) / q11EdgeS003G032082F02LogDown) = N3.frac (1) (800445853355) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (49819678731992532907378472585158631530277782678846051393124137649829514922095434014643185425644613774216087437343112023942292163123818715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2049955737496582808455165310806912254286636556205914431922041688485842568569652075346779329583720116127453614706360172820030575170666195421406475838205733109760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (31569318357447375250209545786426448716014202965571082251599442002681975555972641960340401675589289788362785666477946661428470857628259409489659727908368289890304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-15815381379693624703077996193710855372094287175726785867964248644598142013131450671710845607866720323811008809291682888798036871790141816 : Int) * 2049955737496582808455165310806912254286636556205914431922041688485842568569652075346779329583720116127453614706360172820030575170666195421406475838205733109760 - (153097214298608261030554706731085277511810925454901962035575281850133209955338069569527607866129808061854834471902645597815436253416894818012976074661 : Int) * 49819678731992532907378472585158631530277782678846051393124137649829514922095434014643185425644613774216087437343112023942292163123818715) * (31569318357447375250209545786426448716014202965571082251599442002681975555972641960340401675589289788362785666477946661428470857628259409489659727908368289890304 : Int) = (-10021758922279673464554990071093617866204272327553345344220596509000663084236737624757443994027431548597482258530692910943129283118288136974964687866738274087149 : Int) * 49819678731992532907378472585158631530277782678846051393124137649829514922095434014643185425644613774216087437343112023942292163123818715 * 2049955737496582808455165310806912254286636556205914431922041688485842568569652075346779329583720116127453614706360172820030575170666195421406475838205733109760 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G032082F02LogY * q11EdgeS003G032082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G032082F02LogY) * q11EdgeS003G032082F02LogP6) / ((1 : Rat) - (q11EdgeS003G032082F02LogY ^ 2))))) = N3.frac (-10021758922279673464554990071093617866204272327553345344220596509000663084236737624757443994027431548597482258530692910943129283118288136974964687866738274087149) (31569318357447375250209545786426448716014202965571082251599442002681975555972641960340401675589289788362785666477946661428470857628259409489659727908368289890304) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G032082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (31569318357447375250209545786426448716014202965571082251599442002681975555972641960340401675589289788362785666477946661428470857628259409489659727908368289890304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (3010684810394990468045191362993855353928966805035694337043708992260167651746048160585441749152115801655081335685534158842894635927987996052709553519093350400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-10021758922279673464554990071093617866204272327553345344220596509000663084236737624757443994027431548597482258530692910943129283118288136974964687866738274087149 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 31569318357447375250209545786426448716014202965571082251599442002681975555972641960340401675589289788362785666477946661428470857628259409489659727908368289890304) * (3010684810394990468045191362993855353928966805035694337043708992260167651746048160585441749152115801655081335685534158842894635927987996052709553519093350400000000000000000000 : Int) = (9478489030460375402411552332638141413281725685607728445970260172563475500078356911442787202628263666234433830410742351644029568669290124983335977456919835151268119453877175459 : Int) * 31569318357447375250209545786426448716014202965571082251599442002681975555972641960340401675589289788362785666477946661428470857628259409489659727908368289890304 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G032082F02LogY * q11EdgeS003G032082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G032082F02LogY) * q11EdgeS003G032082F02LogP6) / ((1 : Rat) - (q11EdgeS003G032082F02LogY ^ 2))))) + ((q11EdgeS003G032082F02LogK : Rat) * L2.lo)) = N3.frac (9478489030460375402411552332638141413281725685607728445970260172563475500078356911442787202628263666234433830410742351644029568669290124983335977456919835151268119453877175459) (3010684810394990468045191362993855353928966805035694337043708992260167651746048160585441749152115801655081335685534158842894635927987996052709553519093350400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (49819678731992532907378472585158631530277782678846051393124137649829514922095434014643185425644613774216087437343112023942292163123818715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2049955737496582808455165310806912254286636556205914431922041688485842568569652075346779329583720116127453614706360172820030575170666195421406475838205733109760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (157846591787236876251047728932132243580071014827855411257997210013409877779863209801702008377946448941813928332389733307142354288141297047448298639541841449451520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-15815381379693624703077996193710855372094287175726785867964248644598142013131450671710845607866720323811008809291682888798036871790141816 : Int) * 2049955737496582808455165310806912254286636556205914431922041688485842568569652075346779329583720116127453614706360172820030575170666195421406475838205733109760 + (153097214298608261030554706731085277511810925454901962035575281850133209955338069569527607866129808061854834471902645597815436253416894818012976074661 : Int) * 49819678731992532907378472585158631530277782678846051393124137649829514922095434014643185425644613774216087437343112023942292163123818715) * (157846591787236876251047728932132243580071014827855411257997210013409877779863209801702008377946448941813928332389733307142354288141297047448298639541841449451520 : Int) = (-50108794587821396320789278156762664494434228900947844201048080391524722016263173790665157256429906131603420851127820046042638993527863501848621637359693054937951 : Int) * 49819678731992532907378472585158631530277782678846051393124137649829514922095434014643185425644613774216087437343112023942292163123818715 * 2049955737496582808455165310806912254286636556205914431922041688485842568569652075346779329583720116127453614706360172820030575170666195421406475838205733109760 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G032082F02LogY * q11EdgeS003G032082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G032082F02LogY) * q11EdgeS003G032082F02LogP6) / ((1 : Rat) - (q11EdgeS003G032082F02LogY ^ 2))))) = N3.frac (-50108794587821396320789278156762664494434228900947844201048080391524722016263173790665157256429906131603420851127820046042638993527863501848621637359693054937951) (157846591787236876251047728932132243580071014827855411257997210013409877779863209801702008377946448941813928332389733307142354288141297047448298639541841449451520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (157846591787236876251047728932132243580071014827855411257997210013409877779863209801702008377946448941813928332389733307142354288141297047448298639541841449451520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (800445853355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (157846591787236876251047728932132243580071014827855411257997210013409877779863209801702008377946448941813928332389733307142354288141297047448298639541841449451520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-50108794587821396320789278156762664494434228900947844201048080391524722016263173790665157256429906131603420851127820046042638993527863501848621637359693054937951 : Int) * 800445853355 + (1 : Int) * 157846591787236876251047728932132243580071014827855411257997210013409877779863209801702008377946448941813928332389733307142354288141297047448298639541841449451520) * (157846591787236876251047728932132243580071014827855411257997210013409877779863209801702008377946448941813928332389733307142354288141297047448298639541841449451520 : Int) = (-50108794587624197982980872437745136273595398813108927839462482792213891353170132577317983379493779032865586139789909465590882343291624794701148220428772637477727 : Int) * 157846591787236876251047728932132243580071014827855411257997210013409877779863209801702008377946448941813928332389733307142354288141297047448298639541841449451520 * 800445853355 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G032082F02LogY * q11EdgeS003G032082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G032082F02LogY) * q11EdgeS003G032082F02LogP6) / ((1 : Rat) - (q11EdgeS003G032082F02LogY ^ 2))))) + ((q11EdgeS003G032082F02LogUp - q11EdgeS003G032082F02LogDown) / q11EdgeS003G032082F02LogDown)) = N3.frac (-50108794587624197982980872437745136273595398813108927839462482792213891353170132577317983379493779032865586139789909465590882343291624794701148220428772637477727) (157846591787236876251047728932132243580071014827855411257997210013409877779863209801702008377946448941813928332389733307142354288141297047448298639541841449451520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G032082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (157846591787236876251047728932132243580071014827855411257997210013409877779863209801702008377946448941813928332389733307142354288141297047448298639541841449451520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (3010684810394990468045191362993855353928966805035694337043708992260167651746048160585441749152115801655081335685534158842894635927987996052709553519093350400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-50108794587624197982980872437745136273595398813108927839462482792213891353170132577317983379493779032865586139789909465590882343291624794701148220428772637477727 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 157846591787236876251047728932132243580071014827855411257997210013409877779863209801702008377946448941813928332389733307142354288141297047448298639541841449451520) * (3010684810394990468045191362993855353928966805035694337043708992260167651746048160585441749152115801655081335685534158842894635927987996052709553519093350400000000000000000000 : Int) = (9478489030913831696291696659356646079394266912363222756340530993694775494056924828246839288114536378162426368762817686838308928753094533184732671456126859118920621384070298461 : Int) * 157846591787236876251047728932132243580071014827855411257997210013409877779863209801702008377946448941813928332389733307142354288141297047448298639541841449451520 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G032082F02LogY * q11EdgeS003G032082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G032082F02LogY) * q11EdgeS003G032082F02LogP6) / ((1 : Rat) - (q11EdgeS003G032082F02LogY ^ 2))))) + ((q11EdgeS003G032082F02LogUp - q11EdgeS003G032082F02LogDown) / q11EdgeS003G032082F02LogDown)) + ((q11EdgeS003G032082F02LogK : Rat) * L2.hi)) = N3.frac (9478489030913831696291696659356646079394266912363222756340530993694775494056924828246839288114536378162426368762817686838308928753094533184732671456126859118920621384070298461) (3010684810394990468045191362993855353928966805035694337043708992260167651746048160585441749152115801655081335685534158842894635927987996052709553519093350400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (3010684810394990468045191362993855353928966805035694337043708992260167651746048160585441749152115801655081335685534158842894635927987996052709553519093350400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3461574212868 : Int) * 3010684810394990468045191362993855353928966805035694337043708992260167651746048160585441749152115801655081335685534158842894635927987996052709553519093350400000000000000000000 ≤ (9478489030460375402411552332638141413281725685607728445970260172563475500078356911442787202628263666234433830410742351644029568669290124983335977456919835151268119453877175459 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1764451779660742118085767003356535330928676038617581027246258412507215939789052974883366574966923088507068661949659722361875375719461686882685042419480264146905343298249949184 rfl
  have hInt115 : (9478489030460375402411552332638141413281725685607728445970260172563475500078356911442787202628263666234433830410742351644029568669290124983335977456919835151268119453877175459 : Int) * 1099511627776 < ((3461574212868 : Int)+1) * 3010684810394990468045191362993855353928966805035694337043708992260167651746048160585441749152115801655081335685534158842894635927987996052709553519093350400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1246233030734248349959424359637320023000290766418113309797450579752951711956995185702075174185192713148012673735874436481019260208526309170024511099613086253094656701750050815 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G032082F02LogY * q11EdgeS003G032082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G032082F02LogY) * q11EdgeS003G032082F02LogP6) / ((1 : Rat) - (q11EdgeS003G032082F02LogY ^ 2))))) + ((q11EdgeS003G032082F02LogK : Rat) * L2.lo))) = N3.frac (3461574212868) 1099511627776 := root129_rdn_cert (3461574212868 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (3010684810394990468045191362993855353928966805035694337043708992260167651746048160585441749152115801655081335685534158842894635927987996052709553519093350400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3461574213035 : Int)-1) * 3010684810394990468045191362993855353928966805035694337043708992260167651746048160585441749152115801655081335685534158842894635927987996052709553519093350400000000000000000000 < (9478489030913831696291696659356646079394266912363222756340530993694775494056924828246839288114536378162426368762817686838308928753094533184732671456126859118920621384070298461 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 571241063522040138658634724428136816561658749415348898022359899673594412537710463399250210712707157236027325393909763464790447995497797905985334136232464532527937268257652735 rfl
  have hInt119 : (9478489030913831696291696659356646079394266912363222756340530993694775494056924828246839288114536378162426368762817686838308928753094533184732671456126859118920621384070298461 : Int) * 1099511627776 ≤ (3461574213035 : Int) * 3010684810394990468045191362993855353928966805035694337043708992260167651746048160585441749152115801655081335685534158842894635927987996052709553519093350400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2439443746872950329386556638565718537367308055620345439021349092586573239208337697186191538439408644419054010291624395378104187932490198146724219382860885867472062731742347264 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G032082F02LogY * q11EdgeS003G032082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G032082F02LogY) * q11EdgeS003G032082F02LogP6) / ((1 : Rat) - (q11EdgeS003G032082F02LogY ^ 2))))) + ((q11EdgeS003G032082F02LogUp - q11EdgeS003G032082F02LogDown) / q11EdgeS003G032082F02LogDown)) + ((q11EdgeS003G032082F02LogK : Rat) * L2.hi))) = N3.frac (3461574213035) 1099511627776 := root129_rup_cert (3461574213035 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G032082F02LogPositive.lo = N3.frac (865393553217) (274877906944) := rfl
  have hBridge122 : q11EdgeS003G032082F02LogPositive.hi = N3.frac (3461574213035) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3461574212868 : Int) * 274877906944 = (865393553217 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G032082F02LogY * q11EdgeS003G032082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G032082F02LogY) * q11EdgeS003G032082F02LogP6) / ((1 : Rat) - (q11EdgeS003G032082F02LogY ^ 2))))) + ((q11EdgeS003G032082F02LogK : Rat) * L2.lo))) = q11EdgeS003G032082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3461574213035 : Int) * 1099511627776 = (3461574213035 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G032082F02LogY * q11EdgeS003G032082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G032082F02LogY) * q11EdgeS003G032082F02LogP6) / ((1 : Rat) - (q11EdgeS003G032082F02LogY ^ 2))))) + ((q11EdgeS003G032082F02LogUp - q11EdgeS003G032082F02LogDown) / q11EdgeS003G032082F02LogDown)) + ((q11EdgeS003G032082F02LogK : Rat) * L2.hi))) = q11EdgeS003G032082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G032082F02LogValue : QI := ⟨((865393553217 : Rat) / 274877906944), ((3461574213035 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G032082F02LogValue_exact : logI q11EdgeS003G032082F02LogArgument = q11EdgeS003G032082F02LogValue := by
  refine q11LogI082_exact q11EdgeS003G032082F02LogArgument q11EdgeS003G032082F02LogK q11EdgeS003G032082F02LogPositive q11EdgeS003G032082F02LogValue q11EdgeS003G032082F02LogK_exact q11EdgeS003G032082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082F02LogArgument = N3.frac (39434378848202341659899116053902271491214761) (1692750276922759972597369339463394025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1692750276922759972597369339463394025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1692750276922759972597369339463394024999999 rfl
  have hInt7 : (0 : Int) * 1692750276922759972597369339463394025000000 < (39434378848202341659899116053902271491214761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39434378848202341659899116053902271491214760 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G032082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G032082F02LogPositive.lo = N3.frac (865393553217) (274877906944) := rfl
  have hBridge10 : q11EdgeS003G032082F02LogPositive.hi = N3.frac (3461574213035) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G032082F02LogValue.lo = N3.frac (865393553217) (274877906944) := rfl
  have hBridge12 : q11EdgeS003G032082F02LogValue.hi = N3.frac (3461574213035) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (865393553217 : Int) * 274877906944 = (865393553217 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS003G032082F02LogPositive.lo = q11EdgeS003G032082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3461574213035 : Int) * 1099511627776 = (3461574213035 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G032082F02LogPositive.hi = q11EdgeS003G032082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G032082F02AtanMagnitude : Rat := ((6252974605218865111181 : Rat) / 578521766825000000000)
def q11EdgeS003G032082F02AtanReduced : Rat := ((578521766825000000000 : Rat) / 6252974605218865111181)
def q11EdgeS003G032082F02AtanRatio : Rat := ((578521766825000000000 : Rat) / 6252974605218865111181)
def q11EdgeS003G032082F02AtanDown : Rat := ((25431552569 : Rat) / 274877906944)
def q11EdgeS003G032082F02AtanUp : Rat := ((101726210277 : Rat) / 1099511627776)
def q11EdgeS003G032082F02AtanIndex : Nat := 0
theorem q11EdgeS003G032082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G032082F02AtanArgument = q11EdgeS003G032082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS003G032082F02AtanArgument = N3.frac (6252974605218865111181) (578521766825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (578521766825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 578521766824999999999 rfl
  have hInt5 : (0 : Int) * 578521766825000000000 ≤ (6252974605218865111181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6252974605218865111181 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G032082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G032082F02AtanMagnitude = N3.frac (6252974605218865111181) (578521766825000000000) := rfl
  have hInt8 : (578521766825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (578521766825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6252974605218865111181 : Int) * 578521766825000000000 = (6252974605218865111181 : Int) * 578521766825000000000 := rfl
  have hBridge11 : q11EdgeS003G032082F02AtanArgument = q11EdgeS003G032082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G032082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS003G032082F02AtanMagnitude = q11EdgeS003G032082F02AtanReduced := by
  have hBridge1 : q11EdgeS003G032082F02AtanMagnitude = N3.frac (6252974605218865111181) (578521766825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (578521766825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 578521766824999999999 rfl
  have hInt5 : (1 : Int) * 578521766825000000000 < (6252974605218865111181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5674452838393865111180 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G032082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (578521766825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6252974605218865111181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6252974605218865111181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 578521766825000000000 * (6252974605218865111181 : Int) = (578521766825000000000 : Int) * 1 * (6252974605218865111181 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G032082F02AtanMagnitude) = N3.frac (578521766825000000000) (6252974605218865111181) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G032082F02AtanReduced = N3.frac (578521766825000000000) (6252974605218865111181) := rfl
  have hInt14 : (6252974605218865111181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (6252974605218865111181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (578521766825000000000 : Int) * 6252974605218865111181 = (578521766825000000000 : Int) * 6252974605218865111181 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G032082F02AtanMagnitude) = q11EdgeS003G032082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G032082F02AtanIndex_exact : atIdx q11EdgeS003G032082F02AtanReduced = q11EdgeS003G032082F02AtanIndex := by
  have hBridge1 : q11EdgeS003G032082F02AtanReduced = N3.frac (578521766825000000000) (6252974605218865111181) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (6252974605218865111181 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6252974605218865111180 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (578521766825000000000 : Int) * 8 < (1 : Int) * 6252974605218865111181 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1624800470618865111180 rfl
  have hBridge13 : q11EdgeS003G032082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G032082F02AtanIndex]
theorem q11EdgeS003G032082F02AtanRatio_exact : (q11EdgeS003G032082F02AtanReduced - (q11EdgeS003G032082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS003G032082F02AtanReduced * ((q11EdgeS003G032082F02AtanIndex : Rat) / 4)) = q11EdgeS003G032082F02AtanRatio := by
  have hBridge1 : q11EdgeS003G032082F02AtanReduced = N3.frac (578521766825000000000) (6252974605218865111181) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G032082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G032082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G032082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G032082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (6252974605218865111181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6252974605218865111181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((578521766825000000000 : Int) * 1 - (0 : Int) * 6252974605218865111181) * (6252974605218865111181 : Int) = (578521766825000000000 : Int) * 6252974605218865111181 * 1 := rfl
  have hBridge16 : (q11EdgeS003G032082F02AtanReduced - ((q11EdgeS003G032082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (578521766825000000000) (6252974605218865111181) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (6252974605218865111181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (578521766825000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6252974605218865111181 * 1 := rfl
  have hBridge22 : (q11EdgeS003G032082F02AtanReduced * ((q11EdgeS003G032082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G032082F02AtanReduced * ((q11EdgeS003G032082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (6252974605218865111181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6252974605218865111181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (578521766825000000000 : Int) * 1 * (6252974605218865111181 : Int) = (578521766825000000000 : Int) * 6252974605218865111181 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G032082F02AtanReduced - ((q11EdgeS003G032082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G032082F02AtanReduced * ((q11EdgeS003G032082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (578521766825000000000) (6252974605218865111181) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G032082F02AtanRatio = N3.frac (578521766825000000000) (6252974605218865111181) := rfl
  have hInt35 : (6252974605218865111181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (6252974605218865111181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (578521766825000000000 : Int) * 6252974605218865111181 = (578521766825000000000 : Int) * 6252974605218865111181 := rfl
  have hBridge38 : ((q11EdgeS003G032082F02AtanReduced - ((q11EdgeS003G032082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G032082F02AtanReduced * ((q11EdgeS003G032082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G032082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G032082F02AtanDown_exact : rdn q11EdgeS003G032082F02AtanRatio = q11EdgeS003G032082F02AtanDown := by
  have hBridge1 : q11EdgeS003G032082F02AtanRatio = N3.frac (578521766825000000000) (6252974605218865111181) := rfl
  have hInt2 : 0 < (6252974605218865111181 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (101726210276 : Int) * 6252974605218865111181 ≤ (578521766825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4620906029121475304044 rfl
  have hInt4 : (578521766825000000000 : Int) * 1099511627776 < ((101726210276 : Int)+1) * 6252974605218865111181 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1632068576097389807136 rfl
  have hBridge5 : (rdn q11EdgeS003G032082F02AtanRatio) = N3.frac (101726210276) 1099511627776 := root129_rdn_cert (101726210276 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G032082F02AtanDown = N3.frac (25431552569) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (101726210276 : Int) * 274877906944 = (25431552569 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G032082F02AtanRatio) = q11EdgeS003G032082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G032082F02AtanUp_exact : rup q11EdgeS003G032082F02AtanRatio = q11EdgeS003G032082F02AtanUp := by
  have hBridge1 : q11EdgeS003G032082F02AtanRatio = N3.frac (578521766825000000000) (6252974605218865111181) := rfl
  have hInt2 : 0 < (6252974605218865111181 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((101726210277 : Int)-1) * 6252974605218865111181 < (578521766825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4620906029121475304043 rfl
  have hInt4 : (578521766825000000000 : Int) * 1099511627776 ≤ (101726210277 : Int) * 6252974605218865111181 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1632068576097389807137 rfl
  have hBridge5 : (rup q11EdgeS003G032082F02AtanRatio) = N3.frac (101726210277) 1099511627776 := root129_rup_cert (101726210277 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G032082F02AtanUp = N3.frac (101726210277) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (101726210277 : Int) * 1099511627776 = (101726210277 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G032082F02AtanRatio) = q11EdgeS003G032082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G032082F02AtanH0 : Rat := ((8508774197925933636479567260447964563847249022850709623726115070021806270006346870533670128054748935009331689721828853 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS003G032082F02AtanH1 : Rat := ((37452260788686681031705689046207518922755345444345301876888218426970490818356978612504838387067 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS003G032082F02AtanH2 : Rat := ((297116249153412056409895024626270630804045437527786843944201380598541333 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS003G032082F02AtanH3 : Rat := ((561453596035700872847934960839615870061000621535 : Rat) / (693 * 2 ^ 152))
def q11EdgeS003G032082F02AtanH4 : Rat := ((825315626190429263112647 : Rat) / (99 * 2 ^ 76))
def q11EdgeS003G032082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G032082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G032082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G032082F02AtanP1 : Rat := ((646763866069810499761 : Rat) / (1 * 2 ^ 76))
def q11EdgeS003G032082F02AtanP2 : Rat := ((418303498453567773430506377928880581057121 : Rat) / (1 * 2 ^ 152))
def q11EdgeS003G032082F02AtanP3 : Rat := ((270543587850356490915744644243607545303343038268671686697848081 : Rat) / (1 * 2 ^ 228))
def q11EdgeS003G032082F02AtanP4 : Rat := ((174977816818493976617828280692628651945265680722008872618997117386248736337864808641 : Rat) / (1 * 2 ^ 304))
def q11EdgeS003G032082F02AtanP5 : Rat := ((113169329281984273454247998879956505412120245481974851730489423392994425658844532174804429344882841234801 : Rat) / (1 * 2 ^ 380))
def q11EdgeS003G032082F02AtanP6 : Rat := ((73193832926943560285263103301947877922436745113554304023710796262303254383753551883868998997945615139086793475261076155382561 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS003G032082F02AtanH6_exact : hsum (-q11EdgeS003G032082F02AtanDown ^ 2) 6 0 = q11EdgeS003G032082F02AtanH6 := by
  have hBridge1 : q11EdgeS003G032082F02AtanDown = N3.frac (25431552569) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25431552569 : Int) * (25431552569 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (646763866069810499761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G032082F02AtanDown * q11EdgeS003G032082F02AtanDown) = N3.frac (646763866069810499761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082F02AtanDown ^ 2) = (q11EdgeS003G032082F02AtanDown * q11EdgeS003G032082F02AtanDown) := pow_two q11EdgeS003G032082F02AtanDown
  have hBridge8 : (q11EdgeS003G032082F02AtanDown ^ 2) = N3.frac (646763866069810499761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082F02AtanDown ^ 2)) = N3.frac (-646763866069810499761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (646763866069810499761) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G032082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G032082F02AtanH5_exact : hsum (-q11EdgeS003G032082F02AtanDown ^ 2) 5 1 = q11EdgeS003G032082F02AtanH5 := by
  have hBridge1 : q11EdgeS003G032082F02AtanDown = N3.frac (25431552569) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25431552569 : Int) * (25431552569 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (646763866069810499761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G032082F02AtanDown * q11EdgeS003G032082F02AtanDown) = N3.frac (646763866069810499761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082F02AtanDown ^ 2) = (q11EdgeS003G032082F02AtanDown * q11EdgeS003G032082F02AtanDown) := pow_two q11EdgeS003G032082F02AtanDown
  have hBridge8 : (q11EdgeS003G032082F02AtanDown ^ 2) = N3.frac (646763866069810499761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082F02AtanDown ^ 2)) = N3.frac (-646763866069810499761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (646763866069810499761) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-646763866069810499761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G032082F02AtanDown ^ 2)) * q11EdgeS003G032082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G032082F02AtanDown ^ 2)) * q11EdgeS003G032082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G032082F02AtanDown ^ 2)) * q11EdgeS003G032082F02AtanH6)) = q11EdgeS003G032082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082F02AtanDown ^ 2) 5 0 q11EdgeS003G032082F02AtanH6 q11EdgeS003G032082F02AtanH5 q11EdgeS003G032082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_68eb8bb98327197a : q11EdgeS003G032082F02AtanH4 = N3.frac (825315626190429263112647) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G032082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082F02AtanH4_exact : hsum (-q11EdgeS003G032082F02AtanDown ^ 2) 4 2 = q11EdgeS003G032082F02AtanH4 := by
  have hBridge1 : q11EdgeS003G032082F02AtanDown = N3.frac (25431552569) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25431552569 : Int) * (25431552569 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (646763866069810499761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G032082F02AtanDown * q11EdgeS003G032082F02AtanDown) = N3.frac (646763866069810499761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082F02AtanDown ^ 2) = (q11EdgeS003G032082F02AtanDown * q11EdgeS003G032082F02AtanDown) := pow_two q11EdgeS003G032082F02AtanDown
  have hBridge8 : (q11EdgeS003G032082F02AtanDown ^ 2) = N3.frac (646763866069810499761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082F02AtanDown ^ 2)) = N3.frac (-646763866069810499761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (646763866069810499761) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082F02AtanH4 = N3.frac (825315626190429263112647) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_68eb8bb98327197a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-646763866069810499761 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-646763866069810499761 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G032082F02AtanDown ^ 2)) * q11EdgeS003G032082F02AtanH5) = N3.frac (-646763866069810499761) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-646763866069810499761 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (825315626190429263112647 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G032082F02AtanDown ^ 2)) * q11EdgeS003G032082F02AtanH5)) = N3.frac (825315626190429263112647) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (825315626190429263112647 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (825315626190429263112647 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G032082F02AtanDown ^ 2)) * q11EdgeS003G032082F02AtanH5)) = q11EdgeS003G032082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082F02AtanDown ^ 2) 4 1 q11EdgeS003G032082F02AtanH5 q11EdgeS003G032082F02AtanH4 q11EdgeS003G032082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5c9b45c8c61a906f : q11EdgeS003G032082F02AtanH3 = N3.frac (561453596035700872847934960839615870061000621535) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G032082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082F02AtanH3_exact : hsum (-q11EdgeS003G032082F02AtanDown ^ 2) 3 3 = q11EdgeS003G032082F02AtanH3 := by
  have hBridge1 : q11EdgeS003G032082F02AtanDown = N3.frac (25431552569) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25431552569 : Int) * (25431552569 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (646763866069810499761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G032082F02AtanDown * q11EdgeS003G032082F02AtanDown) = N3.frac (646763866069810499761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082F02AtanDown ^ 2) = (q11EdgeS003G032082F02AtanDown * q11EdgeS003G032082F02AtanDown) := pow_two q11EdgeS003G032082F02AtanDown
  have hBridge8 : (q11EdgeS003G032082F02AtanDown ^ 2) = N3.frac (646763866069810499761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082F02AtanDown ^ 2)) = N3.frac (-646763866069810499761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (646763866069810499761) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082F02AtanH3 = N3.frac (561453596035700872847934960839615870061000621535) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_5c9b45c8c61a906f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082F02AtanH4 = N3.frac (825315626190429263112647) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_68eb8bb98327197a
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-646763866069810499761 : Int) * (825315626190429263112647 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-533784325122748578735183294626314849509577367 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G032082F02AtanDown ^ 2)) * q11EdgeS003G032082F02AtanH4) = N3.frac (-533784325122748578735183294626314849509577367) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-533784325122748578735183294626314849509577367 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (561453596035700872847934960839615870061000621535 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G032082F02AtanDown ^ 2)) * q11EdgeS003G032082F02AtanH4)) = N3.frac (561453596035700872847934960839615870061000621535) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (561453596035700872847934960839615870061000621535 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (561453596035700872847934960839615870061000621535 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G032082F02AtanDown ^ 2)) * q11EdgeS003G032082F02AtanH4)) = q11EdgeS003G032082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082F02AtanDown ^ 2) 3 2 q11EdgeS003G032082F02AtanH4 q11EdgeS003G032082F02AtanH3 q11EdgeS003G032082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b93d78a25373e969 : q11EdgeS003G032082F02AtanH2 = N3.frac (297116249153412056409895024626270630804045437527786843944201380598541333) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G032082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082F02AtanH2_exact : hsum (-q11EdgeS003G032082F02AtanDown ^ 2) 2 4 = q11EdgeS003G032082F02AtanH2 := by
  have hBridge1 : q11EdgeS003G032082F02AtanDown = N3.frac (25431552569) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25431552569 : Int) * (25431552569 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (646763866069810499761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G032082F02AtanDown * q11EdgeS003G032082F02AtanDown) = N3.frac (646763866069810499761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082F02AtanDown ^ 2) = (q11EdgeS003G032082F02AtanDown * q11EdgeS003G032082F02AtanDown) := pow_two q11EdgeS003G032082F02AtanDown
  have hBridge8 : (q11EdgeS003G032082F02AtanDown ^ 2) = N3.frac (646763866069810499761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082F02AtanDown ^ 2)) = N3.frac (-646763866069810499761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (646763866069810499761) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082F02AtanH2 = N3.frac (297116249153412056409895024626270630804045437527786843944201380598541333) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_b93d78a25373e969
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082F02AtanH3 = N3.frac (561453596035700872847934960839615870061000621535) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_5c9b45c8c61a906f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-646763866069810499761 : Int) * (561453596035700872847934960839615870061000621535 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-363127898390847526674567731720606821048643965868604745255089968953135 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G032082F02AtanDown ^ 2)) * q11EdgeS003G032082F02AtanH3) = N3.frac (-363127898390847526674567731720606821048643965868604745255089968953135) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-363127898390847526674567731720606821048643965868604745255089968953135 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (297116249153412056409895024626270630804045437527786843944201380598541333 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G032082F02AtanDown ^ 2)) * q11EdgeS003G032082F02AtanH3)) = N3.frac (297116249153412056409895024626270630804045437527786843944201380598541333) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (297116249153412056409895024626270630804045437527786843944201380598541333 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (297116249153412056409895024626270630804045437527786843944201380598541333 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G032082F02AtanDown ^ 2)) * q11EdgeS003G032082F02AtanH3)) = q11EdgeS003G032082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082F02AtanDown ^ 2) 2 3 q11EdgeS003G032082F02AtanH3 q11EdgeS003G032082F02AtanH2 q11EdgeS003G032082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_70b81e9caff2d71d : q11EdgeS003G032082F02AtanH1 = N3.frac (37452260788686681031705689046207518922755345444345301876888218426970490818356978612504838387067) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G032082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082F02AtanH1_exact : hsum (-q11EdgeS003G032082F02AtanDown ^ 2) 1 5 = q11EdgeS003G032082F02AtanH1 := by
  have hBridge1 : q11EdgeS003G032082F02AtanDown = N3.frac (25431552569) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25431552569 : Int) * (25431552569 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (646763866069810499761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G032082F02AtanDown * q11EdgeS003G032082F02AtanDown) = N3.frac (646763866069810499761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082F02AtanDown ^ 2) = (q11EdgeS003G032082F02AtanDown * q11EdgeS003G032082F02AtanDown) := pow_two q11EdgeS003G032082F02AtanDown
  have hBridge8 : (q11EdgeS003G032082F02AtanDown ^ 2) = N3.frac (646763866069810499761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082F02AtanDown ^ 2)) = N3.frac (-646763866069810499761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (646763866069810499761) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082F02AtanH1 = N3.frac (37452260788686681031705689046207518922755345444345301876888218426970490818356978612504838387067) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_70b81e9caff2d71d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082F02AtanH2 = N3.frac (297116249153412056409895024626270630804045437527786843944201380598541333) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_b93d78a25373e969
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-646763866069810499761 : Int) * (297116249153412056409895024626270630804045437527786843944201380598541333 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-192164053974621842535187275597789493475790470601200034867657077098475601269483717764345121413 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G032082F02AtanDown ^ 2)) * q11EdgeS003G032082F02AtanH2) = N3.frac (-192164053974621842535187275597789493475790470601200034867657077098475601269483717764345121413) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-192164053974621842535187275597789493475790470601200034867657077098475601269483717764345121413 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37452260788686681031705689046207518922755345444345301876888218426970490818356978612504838387067 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G032082F02AtanDown ^ 2)) * q11EdgeS003G032082F02AtanH2)) = N3.frac (37452260788686681031705689046207518922755345444345301876888218426970490818356978612504838387067) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37452260788686681031705689046207518922755345444345301876888218426970490818356978612504838387067 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37452260788686681031705689046207518922755345444345301876888218426970490818356978612504838387067 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G032082F02AtanDown ^ 2)) * q11EdgeS003G032082F02AtanH2)) = q11EdgeS003G032082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082F02AtanDown ^ 2) 1 4 q11EdgeS003G032082F02AtanH2 q11EdgeS003G032082F02AtanH1 q11EdgeS003G032082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b971b8bcf9e25fb3 : q11EdgeS003G032082F02AtanH0 = N3.frac (8508774197925933636479567260447964563847249022850709623726115070021806270006346870533670128054748935009331689721828853) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G032082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082F02AtanH0_exact : hsum (-q11EdgeS003G032082F02AtanDown ^ 2) 0 6 = q11EdgeS003G032082F02AtanH0 := by
  have hBridge1 : q11EdgeS003G032082F02AtanDown = N3.frac (25431552569) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25431552569 : Int) * (25431552569 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (646763866069810499761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G032082F02AtanDown * q11EdgeS003G032082F02AtanDown) = N3.frac (646763866069810499761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082F02AtanDown ^ 2) = (q11EdgeS003G032082F02AtanDown * q11EdgeS003G032082F02AtanDown) := pow_two q11EdgeS003G032082F02AtanDown
  have hBridge8 : (q11EdgeS003G032082F02AtanDown ^ 2) = N3.frac (646763866069810499761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082F02AtanDown ^ 2)) = N3.frac (-646763866069810499761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (646763866069810499761) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082F02AtanH0 = N3.frac (8508774197925933636479567260447964563847249022850709623726115070021806270006346870533670128054748935009331689721828853) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_b971b8bcf9e25fb3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082F02AtanH1 = N3.frac (37452260788686681031705689046207518922755345444345301876888218426970490818356978612504838387067) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_70b81e9caff2d71d
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-646763866069810499761 : Int) * (37452260788686681031705689046207518922755345444345301876888218426970490818356978612504838387067 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-24222768980745767929612361239386800815332012909463670301437220335157851133517802500731907768765608452853684428990987 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G032082F02AtanDown ^ 2)) * q11EdgeS003G032082F02AtanH1) = N3.frac (-24222768980745767929612361239386800815332012909463670301437220335157851133517802500731907768765608452853684428990987) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-24222768980745767929612361239386800815332012909463670301437220335157851133517802500731907768765608452853684428990987 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8508774197925933636479567260447964563847249022850709623726115070021806270006346870533670128054748935009331689721828853 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G032082F02AtanDown ^ 2)) * q11EdgeS003G032082F02AtanH1)) = N3.frac (8508774197925933636479567260447964563847249022850709623726115070021806270006346870533670128054748935009331689721828853) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8508774197925933636479567260447964563847249022850709623726115070021806270006346870533670128054748935009331689721828853 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8508774197925933636479567260447964563847249022850709623726115070021806270006346870533670128054748935009331689721828853 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G032082F02AtanDown ^ 2)) * q11EdgeS003G032082F02AtanH1)) = q11EdgeS003G032082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082F02AtanDown ^ 2) 0 5 q11EdgeS003G032082F02AtanH1 q11EdgeS003G032082F02AtanH0 q11EdgeS003G032082F02AtanH1_exact hBridge33
theorem q11EdgeS003G032082F02AtanP0_exact : (q11EdgeS003G032082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G032082F02AtanP0 := by
  have hBridge1 : q11EdgeS003G032082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G032082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6fbc9334ae7367e2 : q11EdgeS003G032082F02AtanP1 = N3.frac (646763866069810499761) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G032082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082F02AtanP1_exact : (q11EdgeS003G032082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G032082F02AtanP1 := by
  have hBridge1 : q11EdgeS003G032082F02AtanP1 = N3.frac (646763866069810499761) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_6fbc9334ae7367e2
  have hBridge2 : q11EdgeS003G032082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G032082F02AtanDown = N3.frac (25431552569) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25431552569 : Int) * (25431552569 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (646763866069810499761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G032082F02AtanDown * q11EdgeS003G032082F02AtanDown) = N3.frac (646763866069810499761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082F02AtanDown ^ 2) = (q11EdgeS003G032082F02AtanDown * q11EdgeS003G032082F02AtanDown) := pow_two q11EdgeS003G032082F02AtanDown
  have hBridge10 : (q11EdgeS003G032082F02AtanDown ^ 2) = N3.frac (646763866069810499761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (646763866069810499761 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (646763866069810499761 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082F02AtanP0 * (q11EdgeS003G032082F02AtanDown ^ 2)) = N3.frac (646763866069810499761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (646763866069810499761 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (646763866069810499761 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082F02AtanP0 * (q11EdgeS003G032082F02AtanDown ^ 2)) = q11EdgeS003G032082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082F02AtanDown ^ 2) 0 q11EdgeS003G032082F02AtanP0 q11EdgeS003G032082F02AtanP1 q11EdgeS003G032082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_137c8bbfba9bd812 : q11EdgeS003G032082F02AtanP2 = N3.frac (418303498453567773430506377928880581057121) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G032082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082F02AtanP2_exact : (q11EdgeS003G032082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G032082F02AtanP2 := by
  have hBridge1 : q11EdgeS003G032082F02AtanP2 = N3.frac (418303498453567773430506377928880581057121) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_137c8bbfba9bd812
  have hBridge2 : q11EdgeS003G032082F02AtanP1 = N3.frac (646763866069810499761) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_6fbc9334ae7367e2
  have hBridge3 : q11EdgeS003G032082F02AtanDown = N3.frac (25431552569) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25431552569 : Int) * (25431552569 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (646763866069810499761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G032082F02AtanDown * q11EdgeS003G032082F02AtanDown) = N3.frac (646763866069810499761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082F02AtanDown ^ 2) = (q11EdgeS003G032082F02AtanDown * q11EdgeS003G032082F02AtanDown) := pow_two q11EdgeS003G032082F02AtanDown
  have hBridge10 : (q11EdgeS003G032082F02AtanDown ^ 2) = N3.frac (646763866069810499761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (646763866069810499761 : Int) * (646763866069810499761 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (418303498453567773430506377928880581057121 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082F02AtanP1 * (q11EdgeS003G032082F02AtanDown ^ 2)) = N3.frac (418303498453567773430506377928880581057121) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (418303498453567773430506377928880581057121 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (418303498453567773430506377928880581057121 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082F02AtanP1 * (q11EdgeS003G032082F02AtanDown ^ 2)) = q11EdgeS003G032082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082F02AtanDown ^ 2) 1 q11EdgeS003G032082F02AtanP1 q11EdgeS003G032082F02AtanP2 q11EdgeS003G032082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9be3baa21d4266ed : q11EdgeS003G032082F02AtanP3 = N3.frac (270543587850356490915744644243607545303343038268671686697848081) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G032082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082F02AtanP3_exact : (q11EdgeS003G032082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G032082F02AtanP3 := by
  have hBridge1 : q11EdgeS003G032082F02AtanP3 = N3.frac (270543587850356490915744644243607545303343038268671686697848081) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_9be3baa21d4266ed
  have hBridge2 : q11EdgeS003G032082F02AtanP2 = N3.frac (418303498453567773430506377928880581057121) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_137c8bbfba9bd812
  have hBridge3 : q11EdgeS003G032082F02AtanDown = N3.frac (25431552569) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25431552569 : Int) * (25431552569 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (646763866069810499761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G032082F02AtanDown * q11EdgeS003G032082F02AtanDown) = N3.frac (646763866069810499761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082F02AtanDown ^ 2) = (q11EdgeS003G032082F02AtanDown * q11EdgeS003G032082F02AtanDown) := pow_two q11EdgeS003G032082F02AtanDown
  have hBridge10 : (q11EdgeS003G032082F02AtanDown ^ 2) = N3.frac (646763866069810499761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (418303498453567773430506377928880581057121 : Int) * (646763866069810499761 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (270543587850356490915744644243607545303343038268671686697848081 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082F02AtanP2 * (q11EdgeS003G032082F02AtanDown ^ 2)) = N3.frac (270543587850356490915744644243607545303343038268671686697848081) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (270543587850356490915744644243607545303343038268671686697848081 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (270543587850356490915744644243607545303343038268671686697848081 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082F02AtanP2 * (q11EdgeS003G032082F02AtanDown ^ 2)) = q11EdgeS003G032082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082F02AtanDown ^ 2) 2 q11EdgeS003G032082F02AtanP2 q11EdgeS003G032082F02AtanP3 q11EdgeS003G032082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_79e3b5ffbffc2f64 : q11EdgeS003G032082F02AtanP4 = N3.frac (174977816818493976617828280692628651945265680722008872618997117386248736337864808641) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G032082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082F02AtanP4_exact : (q11EdgeS003G032082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G032082F02AtanP4 := by
  have hBridge1 : q11EdgeS003G032082F02AtanP4 = N3.frac (174977816818493976617828280692628651945265680722008872618997117386248736337864808641) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_79e3b5ffbffc2f64
  have hBridge2 : q11EdgeS003G032082F02AtanP3 = N3.frac (270543587850356490915744644243607545303343038268671686697848081) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_9be3baa21d4266ed
  have hBridge3 : q11EdgeS003G032082F02AtanDown = N3.frac (25431552569) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25431552569 : Int) * (25431552569 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (646763866069810499761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G032082F02AtanDown * q11EdgeS003G032082F02AtanDown) = N3.frac (646763866069810499761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082F02AtanDown ^ 2) = (q11EdgeS003G032082F02AtanDown * q11EdgeS003G032082F02AtanDown) := pow_two q11EdgeS003G032082F02AtanDown
  have hBridge10 : (q11EdgeS003G032082F02AtanDown ^ 2) = N3.frac (646763866069810499761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (270543587850356490915744644243607545303343038268671686697848081 : Int) * (646763866069810499761 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (174977816818493976617828280692628651945265680722008872618997117386248736337864808641 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082F02AtanP3 * (q11EdgeS003G032082F02AtanDown ^ 2)) = N3.frac (174977816818493976617828280692628651945265680722008872618997117386248736337864808641) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (174977816818493976617828280692628651945265680722008872618997117386248736337864808641 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (174977816818493976617828280692628651945265680722008872618997117386248736337864808641 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082F02AtanP3 * (q11EdgeS003G032082F02AtanDown ^ 2)) = q11EdgeS003G032082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082F02AtanDown ^ 2) 3 q11EdgeS003G032082F02AtanP3 q11EdgeS003G032082F02AtanP4 q11EdgeS003G032082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d812614f92879303 : q11EdgeS003G032082F02AtanP5 = N3.frac (113169329281984273454247998879956505412120245481974851730489423392994425658844532174804429344882841234801) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G032082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082F02AtanP5_exact : (q11EdgeS003G032082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G032082F02AtanP5 := by
  have hBridge1 : q11EdgeS003G032082F02AtanP5 = N3.frac (113169329281984273454247998879956505412120245481974851730489423392994425658844532174804429344882841234801) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_d812614f92879303
  have hBridge2 : q11EdgeS003G032082F02AtanP4 = N3.frac (174977816818493976617828280692628651945265680722008872618997117386248736337864808641) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_79e3b5ffbffc2f64
  have hBridge3 : q11EdgeS003G032082F02AtanDown = N3.frac (25431552569) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25431552569 : Int) * (25431552569 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (646763866069810499761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G032082F02AtanDown * q11EdgeS003G032082F02AtanDown) = N3.frac (646763866069810499761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082F02AtanDown ^ 2) = (q11EdgeS003G032082F02AtanDown * q11EdgeS003G032082F02AtanDown) := pow_two q11EdgeS003G032082F02AtanDown
  have hBridge10 : (q11EdgeS003G032082F02AtanDown ^ 2) = N3.frac (646763866069810499761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (174977816818493976617828280692628651945265680722008872618997117386248736337864808641 : Int) * (646763866069810499761 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (113169329281984273454247998879956505412120245481974851730489423392994425658844532174804429344882841234801 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082F02AtanP4 * (q11EdgeS003G032082F02AtanDown ^ 2)) = N3.frac (113169329281984273454247998879956505412120245481974851730489423392994425658844532174804429344882841234801) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (113169329281984273454247998879956505412120245481974851730489423392994425658844532174804429344882841234801 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (113169329281984273454247998879956505412120245481974851730489423392994425658844532174804429344882841234801 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082F02AtanP4 * (q11EdgeS003G032082F02AtanDown ^ 2)) = q11EdgeS003G032082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082F02AtanDown ^ 2) 4 q11EdgeS003G032082F02AtanP4 q11EdgeS003G032082F02AtanP5 q11EdgeS003G032082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a4844ecf398fa7e3 : q11EdgeS003G032082F02AtanP6 = N3.frac (73193832926943560285263103301947877922436745113554304023710796262303254383753551883868998997945615139086793475261076155382561) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS003G032082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082F02AtanP6_exact : (q11EdgeS003G032082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G032082F02AtanP6 := by
  have hBridge1 : q11EdgeS003G032082F02AtanP6 = N3.frac (73193832926943560285263103301947877922436745113554304023710796262303254383753551883868998997945615139086793475261076155382561) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_a4844ecf398fa7e3
  have hBridge2 : q11EdgeS003G032082F02AtanP5 = N3.frac (113169329281984273454247998879956505412120245481974851730489423392994425658844532174804429344882841234801) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_d812614f92879303
  have hBridge3 : q11EdgeS003G032082F02AtanDown = N3.frac (25431552569) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25431552569 : Int) * (25431552569 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (646763866069810499761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G032082F02AtanDown * q11EdgeS003G032082F02AtanDown) = N3.frac (646763866069810499761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082F02AtanDown ^ 2) = (q11EdgeS003G032082F02AtanDown * q11EdgeS003G032082F02AtanDown) := pow_two q11EdgeS003G032082F02AtanDown
  have hBridge10 : (q11EdgeS003G032082F02AtanDown ^ 2) = N3.frac (646763866069810499761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (113169329281984273454247998879956505412120245481974851730489423392994425658844532174804429344882841234801 : Int) * (646763866069810499761 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (73193832926943560285263103301947877922436745113554304023710796262303254383753551883868998997945615139086793475261076155382561 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082F02AtanP5 * (q11EdgeS003G032082F02AtanDown ^ 2)) = N3.frac (73193832926943560285263103301947877922436745113554304023710796262303254383753551883868998997945615139086793475261076155382561) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (73193832926943560285263103301947877922436745113554304023710796262303254383753551883868998997945615139086793475261076155382561 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (73193832926943560285263103301947877922436745113554304023710796262303254383753551883868998997945615139086793475261076155382561 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082F02AtanP5 * (q11EdgeS003G032082F02AtanDown ^ 2)) = q11EdgeS003G032082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082F02AtanDown ^ 2) 5 q11EdgeS003G032082F02AtanP5 q11EdgeS003G032082F02AtanP6 q11EdgeS003G032082F02AtanP5_exact hBridge19
def q11EdgeS003G032082F02AtanSeries : QI := ⟨((212550874271694493055650689614581477360367707635660277644931749063179527905859235155890533422742022770093144464052844450838788836783769037697643260464991 : Rat) / (45045 * 2 ^ 494)), ((212550874273802781606519979413457254456137881732674456591824377541193331771982668011320165870449758754552540011221135714409055331261365979446518909972641 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS003G032082F02AtanShifted : QI := ⟨((212550874271694493055650689614581477360367707635660277644931749063179527905859235155890533422742022770093144464052844450838788836783769037697643260464991 : Rat) / (45045 * 2 ^ 494)), ((212550874273802781606519979413457254456137881732674456591824377541193331771982668011320165870449758754552540011221135714409055331261365979446518909972641 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS003G032082F02AtanPositive : QI := ⟨((64972184250081059717211844800768113220960349949725896226466018886592924090755023292708864468720581816010298043269031720870766822515902975614804181321829681824102758563 : Rat) / (859165191650390625 * 2 ^ 494)), ((64972184250121272130282310111219936183364544957907499023872668901533702320779383115317975602221079732240555143601671058846389687799152568772864195025544481004859541341 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS003G032082F02AtanValue : QI := ⟨((1625671387889 : Rat) / 1099511627776), ((1625671387891 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_275166ca53c3e490 : q11EdgeS003G032082F02AtanSeries.lo = N3.frac (212550874271694493055650689614581477360367707635660277644931749063179527905859235155890533422742022770093144464052844450838788836783769037697643260464991) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G032082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_be041f79d721d416 : q11EdgeS003G032082F02AtanSeries.hi = N3.frac (212550874273802781606519979413457254456137881732674456591824377541193331771982668011320165870449758754552540011221135714409055331261365979446518909972641) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G032082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082F02AtanSeries_exact : atser q11EdgeS003G032082F02AtanRatio = q11EdgeS003G032082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G032082F02AtanRatio q11EdgeS003G032082F02AtanDown q11EdgeS003G032082F02AtanUp q11EdgeS003G032082F02AtanH0 q11EdgeS003G032082F02AtanP6 q11EdgeS003G032082F02AtanSeries
    q11EdgeS003G032082F02AtanDown_exact q11EdgeS003G032082F02AtanUp_exact q11EdgeS003G032082F02AtanH0_exact q11EdgeS003G032082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082F02AtanDown = N3.frac (25431552569) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G032082F02AtanUp = N3.frac (101726210277) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G032082F02AtanH0 = N3.frac (8508774197925933636479567260447964563847249022850709623726115070021806270006346870533670128054748935009331689721828853) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_b971b8bcf9e25fb3
  have hBridge7 : q11EdgeS003G032082F02AtanP6 = N3.frac (73193832926943560285263103301947877922436745113554304023710796262303254383753551883868998997945615139086793475261076155382561) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_a4844ecf398fa7e3
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (25431552569 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25431552569 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G032082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (25431552569 : Int) * (8508774197925933636479567260447964563847249022850709623726115070021806270006346870533670128054748935009331689721828853 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (216391338312304192044535450878453725294530470410661704034744905061402682132000218401625668946129309250786583372718287461890473357 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G032082F02AtanDown * q11EdgeS003G032082F02AtanH0) = N3.frac (216391338312304192044535450878453725294530470410661704034744905061402682132000218401625668946129309250786583372718287461890473357) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (25431552569 : Int) * (73193832926943560285263103301947877922436745113554304023710796262303254383753551883868998997945615139086793475261076155382561 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (1861432809808168289890689247619564937482444587932610157215209337597613926880208154275083431125662234412728034919748259245124012377349209 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G032082F02AtanDown * q11EdgeS003G032082F02AtanP6) = N3.frac (1861432809808168289890689247619564937482444587932610157215209337597613926880208154275083431125662234412728034919748259245124012377349209) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1861432809808168289890689247619564937482444587932610157215209337597613926880208154275083431125662234412728034919748259245124012377349209 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (1861432809808168289890689247619564937482444587932610157215209337597613926880208154275083431125662234412728034919748259245124012377349209 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G032082F02AtanDown * q11EdgeS003G032082F02AtanP6) / (13 : Rat)) = N3.frac (1861432809808168289890689247619564937482444587932610157215209337597613926880208154275083431125662234412728034919748259245124012377349209) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((216391338312304192044535450878453725294530470410661704034744905061402682132000218401625668946129309250786583372718287461890473357 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (1861432809808168289890689247619564937482444587932610157215209337597613926880208154275083431125662234412728034919748259245124012377349209 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (212550874271694493055650689614581477360367707635660277644931749063179527905859235155890533422742022770093144464052844450838788836783769037697643260464991 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G032082F02AtanDown * q11EdgeS003G032082F02AtanH0) - ((q11EdgeS003G032082F02AtanDown * q11EdgeS003G032082F02AtanP6) / (13 : Rat))) = N3.frac (212550874271694493055650689614581477360367707635660277644931749063179527905859235155890533422742022770093144464052844450838788836783769037697643260464991) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((216391338312304192044535450878453725294530470410661704034744905061402682132000218401625668946129309250786583372718287461890473357 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (1861432809808168289890689247619564937482444587932610157215209337597613926880208154275083431125662234412728034919748259245124012377349209 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (212550874271707392785022660220830419836853711220677030985926122051569029306568786620403813265251149098270845303337324656120782692220337747103418290483361 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G032082F02AtanDown * q11EdgeS003G032082F02AtanH0) + ((q11EdgeS003G032082F02AtanDown * q11EdgeS003G032082F02AtanP6) / (13 : Rat))) = N3.frac (212550874271707392785022660220830419836853711220677030985926122051569029306568786620403813265251149098270845303337324656120782692220337747103418290483361) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((101726210277 : Int) * 274877906944 - (25431552569 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS003G032082F02AtanUp - q11EdgeS003G032082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((212550874271707392785022660220830419836853711220677030985926122051569029306568786620403813265251149098270845303337324656120782692220337747103418290483361 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (212550874273802781606519979413457254456137881732674456591824377541193331771982668011320165870449758754552540011221135714409055331261365979446518909972641 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G032082F02AtanDown * q11EdgeS003G032082F02AtanH0) + ((q11EdgeS003G032082F02AtanDown * q11EdgeS003G032082F02AtanP6) / (13 : Rat))) + (q11EdgeS003G032082F02AtanUp - q11EdgeS003G032082F02AtanDown)) = N3.frac (212550874273802781606519979413457254456137881732674456591824377541193331771982668011320165870449758754552540011221135714409055331261365979446518909972641) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G032082F02AtanSeries.lo = N3.frac (212550874271694493055650689614581477360367707635660277644931749063179527905859235155890533422742022770093144464052844450838788836783769037697643260464991) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_275166ca53c3e490
  have hBridge52 : q11EdgeS003G032082F02AtanSeries.hi = N3.frac (212550874273802781606519979413457254456137881732674456591824377541193331771982668011320165870449758754552540011221135714409055331261365979446518909972641) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_be041f79d721d416
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (212550874271694493055650689614581477360367707635660277644931749063179527905859235155890533422742022770093144464052844450838788836783769037697643260464991 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (212550874271694493055650689614581477360367707635660277644931749063179527905859235155890533422742022770093144464052844450838788836783769037697643260464991 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G032082F02AtanDown * q11EdgeS003G032082F02AtanH0) - ((q11EdgeS003G032082F02AtanDown * q11EdgeS003G032082F02AtanP6) / (13 : Rat))) = q11EdgeS003G032082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (212550874273802781606519979413457254456137881732674456591824377541193331771982668011320165870449758754552540011221135714409055331261365979446518909972641 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (212550874273802781606519979413457254456137881732674456591824377541193331771982668011320165870449758754552540011221135714409055331261365979446518909972641 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G032082F02AtanDown * q11EdgeS003G032082F02AtanH0) + ((q11EdgeS003G032082F02AtanDown * q11EdgeS003G032082F02AtanP6) / (13 : Rat))) + (q11EdgeS003G032082F02AtanUp - q11EdgeS003G032082F02AtanDown)) = q11EdgeS003G032082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_dc26dd0512242de9 : q11EdgeS003G032082F02AtanShifted.lo = N3.frac (212550874271694493055650689614581477360367707635660277644931749063179527905859235155890533422742022770093144464052844450838788836783769037697643260464991) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G032082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b627137978ccb2b3 : q11EdgeS003G032082F02AtanShifted.hi = N3.frac (212550874273802781606519979413457254456137881732674456591824377541193331771982668011320165870449758754552540011221135714409055331261365979446518909972641) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G032082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082F02AtanShifted_exact : atanS q11EdgeS003G032082F02AtanReduced = q11EdgeS003G032082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G032082F02AtanReduced q11EdgeS003G032082F02AtanRatio q11EdgeS003G032082F02AtanIndex q11EdgeS003G032082F02AtanSeries q11EdgeS003G032082F02AtanShifted
    q11EdgeS003G032082F02AtanIndex_exact q11EdgeS003G032082F02AtanRatio_exact q11EdgeS003G032082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082F02AtanSeries.lo = N3.frac (212550874271694493055650689614581477360367707635660277644931749063179527905859235155890533422742022770093144464052844450838788836783769037697643260464991) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_275166ca53c3e490
  have hBridge5 : q11EdgeS003G032082F02AtanSeries.hi = N3.frac (212550874273802781606519979413457254456137881732674456591824377541193331771982668011320165870449758754552540011221135714409055331261365979446518909972641) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_be041f79d721d416
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (212550874271694493055650689614581477360367707635660277644931749063179527905859235155890533422742022770093144464052844450838788836783769037697643260464991 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (212550874271694493055650689614581477360367707635660277644931749063179527905859235155890533422742022770093144464052844450838788836783769037697643260464991 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G032082F02AtanSeries.lo) = N3.frac (212550874271694493055650689614581477360367707635660277644931749063179527905859235155890533422742022770093144464052844450838788836783769037697643260464991) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (212550874273802781606519979413457254456137881732674456591824377541193331771982668011320165870449758754552540011221135714409055331261365979446518909972641 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (212550874273802781606519979413457254456137881732674456591824377541193331771982668011320165870449758754552540011221135714409055331261365979446518909972641 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G032082F02AtanSeries.hi) = N3.frac (212550874273802781606519979413457254456137881732674456591824377541193331771982668011320165870449758754552540011221135714409055331261365979446518909972641) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G032082F02AtanShifted.lo = N3.frac (212550874271694493055650689614581477360367707635660277644931749063179527905859235155890533422742022770093144464052844450838788836783769037697643260464991) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_dc26dd0512242de9
  have hBridge17 : q11EdgeS003G032082F02AtanShifted.hi = N3.frac (212550874273802781606519979413457254456137881732674456591824377541193331771982668011320165870449758754552540011221135714409055331261365979446518909972641) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b627137978ccb2b3
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (212550874271694493055650689614581477360367707635660277644931749063179527905859235155890533422742022770093144464052844450838788836783769037697643260464991 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (212550874271694493055650689614581477360367707635660277644931749063179527905859235155890533422742022770093144464052844450838788836783769037697643260464991 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G032082F02AtanSeries.lo) = q11EdgeS003G032082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (212550874273802781606519979413457254456137881732674456591824377541193331771982668011320165870449758754552540011221135714409055331261365979446518909972641 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (212550874273802781606519979413457254456137881732674456591824377541193331771982668011320165870449758754552540011221135714409055331261365979446518909972641 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G032082F02AtanSeries.hi) = q11EdgeS003G032082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G032082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_0faccb43817b9431 : q11EdgeS003G032082F02AtanPositive.lo = N3.frac (64972184250081059717211844800768113220960349949725896226466018886592924090755023292708864468720581816010298043269031720870766822515902975614804181321829681824102758563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G032082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c3010a58f5cc9ced : q11EdgeS003G032082F02AtanPositive.hi = N3.frac (64972184250121272130282310111219936183364544957907499023872668901533702320779383115317975602221079732240555143601671058846389687799152568772864195025544481004859541341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G032082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082F02AtanPositive_exact : atanP q11EdgeS003G032082F02AtanMagnitude = q11EdgeS003G032082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G032082F02AtanMagnitude q11EdgeS003G032082F02AtanReduced q11EdgeS003G032082F02AtanShifted q11EdgeS003G032082F02AtanPositive
    q11EdgeS003G032082F02AtanReduced_exact q11EdgeS003G032082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082F02AtanMagnitude = N3.frac (6252974605218865111181) (578521766825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (578521766825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 578521766824999999999 rfl
  have hInt7 : (1 : Int) * 578521766825000000000 < (6252974605218865111181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5674452838393865111180 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G032082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G032082F02AtanShifted.lo = N3.frac (212550874271694493055650689614581477360367707635660277644931749063179527905859235155890533422742022770093144464052844450838788836783769037697643260464991) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_dc26dd0512242de9
  have hBridge24 : q11EdgeS003G032082F02AtanShifted.hi = N3.frac (212550874273802781606519979413457254456137881732674456591824377541193331771982668011320165870449758754552540011221135714409055331261365979446518909972641) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b627137978ccb2b3
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (212550874273802781606519979413457254456137881732674456591824377541193331771982668011320165870449758754552540011221135714409055331261365979446518909972641 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (64972184250081059717211844800768113220960349949725896226466018886592924090755023292708864468720581816010298043269031720870766822515902975614804181321829681824102758563 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G032082F02AtanShifted.hi) = N3.frac (64972184250081059717211844800768113220960349949725896226466018886592924090755023292708864468720581816010298043269031720870766822515902975614804181321829681824102758563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (212550874271694493055650689614581477360367707635660277644931749063179527905859235155890533422742022770093144464052844450838788836783769037697643260464991 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (64972184250121272130282310111219936183364544957907499023872668901533702320779383115317975602221079732240555143601671058846389687799152568772864195025544481004859541341 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G032082F02AtanShifted.lo) = N3.frac (64972184250121272130282310111219936183364544957907499023872668901533702320779383115317975602221079732240555143601671058846389687799152568772864195025544481004859541341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G032082F02AtanPositive.lo = N3.frac (64972184250081059717211844800768113220960349949725896226466018886592924090755023292708864468720581816010298043269031720870766822515902975614804181321829681824102758563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0faccb43817b9431
  have hBridge46 : q11EdgeS003G032082F02AtanPositive.hi = N3.frac (64972184250121272130282310111219936183364544957907499023872668901533702320779383115317975602221079732240555143601671058846389687799152568772864195025544481004859541341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c3010a58f5cc9ced
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (64972184250081059717211844800768113220960349949725896226466018886592924090755023292708864468720581816010298043269031720870766822515902975614804181321829681824102758563 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (64972184250081059717211844800768113220960349949725896226466018886592924090755023292708864468720581816010298043269031720870766822515902975614804181321829681824102758563 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G032082F02AtanShifted.hi) = q11EdgeS003G032082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (64972184250121272130282310111219936183364544957907499023872668901533702320779383115317975602221079732240555143601671058846389687799152568772864195025544481004859541341 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (64972184250121272130282310111219936183364544957907499023872668901533702320779383115317975602221079732240555143601671058846389687799152568772864195025544481004859541341 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G032082F02AtanShifted.lo) = q11EdgeS003G032082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G032082F02AtanValue_exact : atanI q11EdgeS003G032082F02AtanArgument = q11EdgeS003G032082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G032082F02AtanArgument q11EdgeS003G032082F02AtanMagnitude q11EdgeS003G032082F02AtanPositive q11EdgeS003G032082F02AtanValue
    q11EdgeS003G032082F02AtanMagnitude_exact q11EdgeS003G032082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082F02AtanArgument = N3.frac (6252974605218865111181) (578521766825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (578521766825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 578521766824999999999 rfl
  have hInt7 : (0 : Int) * 578521766825000000000 ≤ (6252974605218865111181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6252974605218865111181 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G032082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G032082F02AtanPositive.lo = N3.frac (64972184250081059717211844800768113220960349949725896226466018886592924090755023292708864468720581816010298043269031720870766822515902975614804181321829681824102758563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0faccb43817b9431
  have hBridge10 : q11EdgeS003G032082F02AtanPositive.hi = N3.frac (64972184250121272130282310111219936183364544957907499023872668901533702320779383115317975602221079732240555143601671058846389687799152568772864195025544481004859541341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c3010a58f5cc9ced
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1625671387889 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (64972184250081059717211844800768113220960349949725896226466018886592924090755023292708864468720581816010298043269031720870766822515902975614804181321829681824102758563 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 144551051331056308130509217666382871560385707399349398281744379234599773926893279778061780866265646132940503749327008165399818664841143512444906651384978296052645888 rfl
  have hInt13 : (64972184250081059717211844800768113220960349949725896226466018886592924090755023292708864468720581816010298043269031720870766822515902975614804181321829681824102758563 : Int) * 1099511627776 < ((1625671387889 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 43798937526476403086427005537343984704203865335208033567484107260241922093303213707196684598038420554146560781364348406936304576483140360119380398948615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS003G032082F02AtanPositive.lo) = N3.frac (1625671387889) 1099511627776 := root129_rdn_cert (1625671387889 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1625671387891 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (64972184250121272130282310111219936183364544957907499023872668901533702320779383115317975602221079732240555143601671058846389687799152568772864195025544481004859541341 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 415078225431808598198045882266919192483864258052875767185684674066102595975176056420224182787653455575468778543760808134614903625177761548945026346226466087675887615 rfl
  have hInt17 : (64972184250121272130282310111219936183364544957907499023872668901533702320779383115317975602221079732240555143601671058846389687799152568772864195025544481004859541341 : Int) * 1099511627776 ≤ (1625671387891 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 43528410352375650796359468872743448383280386784554507198580166965410419271254930930554522196117032744704032506569914606967089491522803742082880279253773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS003G032082F02AtanPositive.hi) = N3.frac (1625671387891) 1099511627776 := root129_rup_cert (1625671387891 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G032082F02AtanValue.lo = N3.frac (1625671387889) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G032082F02AtanValue.hi = N3.frac (1625671387891) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1625671387889 : Int) * 1099511627776 = (1625671387889 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G032082F02AtanPositive.lo) = q11EdgeS003G032082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1625671387891 : Int) * 1099511627776 = (1625671387891 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G032082F02AtanPositive.hi) = q11EdgeS003G032082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G032082F02 : EV := ⟨⟨((1878409030123 : Rat) / 549755813888), ((3756818060649 : Rat) / 1099511627776)⟩, ⟨((865393553217 : Rat) / 549755813888), ((3461574213035 : Rat) / 2199023255552)⟩, ⟨((1625671387889 : Rat) / 1099511627776), ((1625671387891 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G032082F02AtU_exact : edge q11EdgeS003G032082F02U q11EdgeS003G032082Y = q11EdgeS003G032082F02 := by
  refine q11Edge082_exact q11EdgeS003G032082F02U q11EdgeS003G032082Y q11EdgeS003G032082F02LogArgument q11EdgeS003G032082F02AtanArgument q11EdgeS003G032082F02LogValue q11EdgeS003G032082F02AtanValue q11EdgeS003G032082F02
    q11EdgeS003G032082F02LogArgument_exact q11EdgeS003G032082F02AtanArgument_exact q11EdgeS003G032082F02LogValue_exact q11EdgeS003G032082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082F02U = N3.frac (6252974605218865111181) (1301057368805372845000) := rfl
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
  have hInt18 : (0 : Int) * 1301057368805372845000 ≤ (6252974605218865111181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6252974605218865111181 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G032082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (260211473761074569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260211473761074568 rfl
  have hInt22 : (0 : Int) * 260211473761074569 ≤ (115704353365000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 115704353365000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G032082F02LogValue.lo = N3.frac (865393553217) (274877906944) := rfl
  have hBridge25 : q11EdgeS003G032082F02LogValue.hi = N3.frac (3461574213035) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (865393553217 : Int) * (549755813888 : Int) = (865393553217 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082F02LogValue.lo) = N3.frac (865393553217) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3461574213035 : Int) * (2199023255552 : Int) = (3461574213035 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082F02LogValue.hi) = N3.frac (3461574213035) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G032082F02AtanValue.lo = N3.frac (1625671387889) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G032082F02AtanValue.hi = N3.frac (1625671387891) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((865393553217 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (315637739329 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082F02LogValue.lo) - (1 : Rat)) = N3.frac (315637739329) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (715263852702577530670269071360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6252974605218865111181 : Int) * (315637739329 : Int) * (715263852702577530670269071360000 : Int) = (1973674768472928828956161081337549 : Int) * 1301057368805372845000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS003G032082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082F02LogValue.lo) - (1 : Rat))) = N3.frac (1973674768472928828956161081337549) (715263852702577530670269071360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (260211473761074569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4470399079391109566689181696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (115704353365000000 : Int) * (1625671387889 : Int) * (4470399079391109566689181696 : Int) = (2939019636244981834320078125 : Int) * 260211473761074569 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G032082Y * q11EdgeS003G032082F02AtanValue.lo) = N3.frac (2939019636244981834320078125) (4470399079391109566689181696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (715263852702577530670269071360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4470399079391109566689181696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (715263852702577530670269071360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1973674768472928828956161081337549 : Int) * 4470399079391109566689181696 + (2939019636244981834320078125 : Int) * 715263852702577530670269071360000) * (715263852702577530670269071360000 : Int) = (2443917910272125922447373581337549 : Int) * 715263852702577530670269071360000 * 4470399079391109566689181696 := rfl
  have hBridge57 : ((q11EdgeS003G032082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082F02AtanValue.lo)) = N3.frac (2443917910272125922447373581337549) (715263852702577530670269071360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3461574213035 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1262550957483 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082F02LogValue.hi) - (1 : Rat)) = N3.frac (1262550957483) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2861055410810310122681076285440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (6252974605218865111181 : Int) * (1262550957483 : Int) * (2861055410810310122681076285440000 : Int) = (7894699074935962074896194798917423 : Int) * 1301057368805372845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G032082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082F02LogValue.hi) - (1 : Rat))) = N3.frac (7894699074935962074896194798917423) (2861055410810310122681076285440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (260211473761074569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4470399079391109566689181696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (115704353365000000 : Int) * (1625671387891 : Int) * (4470399079391109566689181696 : Int) = (2939019636248597595362734375 : Int) * 260211473761074569 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G032082Y * q11EdgeS003G032082F02AtanValue.hi) = N3.frac (2939019636248597595362734375) (4470399079391109566689181696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2861055410810310122681076285440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4470399079391109566689181696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2861055410810310122681076285440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((7894699074935962074896194798917423 : Int) * 4470399079391109566689181696 + (2939019636248597595362734375 : Int) * 2861055410810310122681076285440000) * (2861055410810310122681076285440000 : Int) = (9775671642135064535928344798917423 : Int) * 2861055410810310122681076285440000 * 4470399079391109566689181696 := rfl
  have hBridge77 : ((q11EdgeS003G032082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082F02AtanValue.hi)) = N3.frac (9775671642135064535928344798917423) (2861055410810310122681076285440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (715263852702577530670269071360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3756818060246 : Int) * 715263852702577530670269071360000 ≤ (2443917910272125922447373581337549 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47500573052439222864283145601024 rfl
  have hInt80 : (2443917910272125922447373581337549 : Int) * 1099511627776 < ((3756818060246 : Int)+1) * 715263852702577530670269071360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 667763279650138307805985925758975 rfl
  have hBridge81 : (rdn ((q11EdgeS003G032082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082F02AtanValue.lo))) = N3.frac (3756818060246) 1099511627776 := root129_rdn_cert (3756818060246 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2861055410810310122681076285440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3756818060649 : Int)-1) * 2861055410810310122681076285440000 < (9775671642135064535928344798917423 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 751546651220456279034685972021247 rfl
  have hInt84 : (9775671642135064535928344798917423 : Int) * 1099511627776 ≤ (3756818060649 : Int) * 2861055410810310122681076285440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2109508759589853843646390313418752 rfl
  have hBridge85 : (rup ((q11EdgeS003G032082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082F02AtanValue.hi))) = N3.frac (3756818060649) 1099511627776 := root129_rup_cert (3756818060649 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G032082F02.g.lo = N3.frac (1878409030123) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3756818060246 : Int) * 549755813888 = (1878409030123 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G032082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082F02AtanValue.lo))) = q11EdgeS003G032082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G032082F02.g.hi = N3.frac (3756818060649) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3756818060649 : Int) * 1099511627776 = (3756818060649 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G032082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082F02AtanValue.hi))) = q11EdgeS003G032082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G032082F02.l.lo = N3.frac (865393553217) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (865393553217 : Int) * 549755813888 = (865393553217 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082F02LogValue.lo) = q11EdgeS003G032082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G032082F02.l.hi = N3.frac (3461574213035) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3461574213035 : Int) * 2199023255552 = (3461574213035 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082F02LogValue.hi) = q11EdgeS003G032082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G032082F02.a.lo = N3.frac (1625671387889) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1625671387889 : Int) * 1099511627776 = (1625671387889 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G032082F02AtanValue.lo = q11EdgeS003G032082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G032082F02.a.hi = N3.frac (1625671387891) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1625671387891 : Int) * 1099511627776 = (1625671387891 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G032082F02AtanValue.hi = q11EdgeS003G032082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G032082F02_exact : edge (q11EdgeS003G032082X + frequencyEdge 2) q11EdgeS003G032082Y = q11EdgeS003G032082F02 := by
  rw [q11EdgeS003G032082F02U_exact]
  exact q11EdgeS003G032082F02AtU_exact

end Li2Lean.P0.Q11Data
end
