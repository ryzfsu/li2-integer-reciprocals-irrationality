/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G015.Coordinates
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
def q11EdgeS004G015082P03U : Rat := ((2055741606589608231 : Rat) / 1373978331766501250)
def q11EdgeS004G015082P03LogArgument : Rat := ((5207263142668371144611009353687949361 : Rat) / 1887816456163857777956351666251562500)
def q11EdgeS004G015082P03AtanArgument : Rat := ((685247202196536077 : Rat) / 330183381640625000)
theorem q11EdgeS004G015082P03U_exact : q11EdgeS004G015082X - pinnedEdge 3 = q11EdgeS004G015082P03U := by
  have hBridge1 : q11EdgeS004G015082X = N3.frac (11657912255774686049) (5495913327066005000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1373978331766501250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11657912255774686049 : Int) * 32 - (20 : Int) * 5495913327066005000) * (1373978331766501250 : Int) = (2055741606589608231 : Int) * 5495913327066005000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G015082X - pinnedEdge 3) = N3.frac (2055741606589608231) (1373978331766501250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G015082P03U = N3.frac (2055741606589608231) (1373978331766501250) := rfl
  have hInt9 : (1373978331766501250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1373978331766501250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2055741606589608231 : Int) * 1373978331766501250 = (2055741606589608231 : Int) * 1373978331766501250 := rfl
  have hBridge12 : (q11EdgeS004G015082X - pinnedEdge 3) = q11EdgeS004G015082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G015082P03LogArgument_exact : q11EdgeS004G015082P03U ^ 2 + q11EdgeS004G015082Y ^ 2 = q11EdgeS004G015082P03LogArgument := by
  have hBridge1 : q11EdgeS004G015082P03U = N3.frac (2055741606589608231) (1373978331766501250) := rfl
  have hInt2 : (1373978331766501250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1373978331766501250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1887816456163857777956351666251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2055741606589608231 : Int) * (2055741606589608231 : Int) * (1887816456163857777956351666251562500 : Int) = (4226073553063623579761155838062949361 : Int) * 1373978331766501250 * 1373978331766501250 := rfl
  have hBridge6 : (q11EdgeS004G015082P03U * q11EdgeS004G015082P03U) = N3.frac (4226073553063623579761155838062949361) (1887816456163857777956351666251562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P03U ^ 2) = (q11EdgeS004G015082P03U * q11EdgeS004G015082P03U) := pow_two q11EdgeS004G015082P03U
  have hBridge8 : (q11EdgeS004G015082P03U ^ 2) = N3.frac (4226073553063623579761155838062949361) (1887816456163857777956351666251562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082Y = N3.frac (792440115937500) (1099182665413201) := rfl
  have hInt10 : (1099182665413201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099182665413201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1208202531944868977892065066401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (792440115937500 : Int) * (792440115937500 : Int) * (1208202531944868977892065066401 : Int) = (627961337347038441503906250000 : Int) * 1099182665413201 * 1099182665413201 := rfl
  have hBridge14 : (q11EdgeS004G015082Y * q11EdgeS004G015082Y) = N3.frac (627961337347038441503906250000) (1208202531944868977892065066401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G015082Y ^ 2) = (q11EdgeS004G015082Y * q11EdgeS004G015082Y) := pow_two q11EdgeS004G015082Y
  have hBridge16 : (q11EdgeS004G015082Y ^ 2) = N3.frac (627961337347038441503906250000) (1208202531944868977892065066401) := hBridge15.trans hBridge14
  have hInt17 : (1887816456163857777956351666251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1208202531944868977892065066401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1887816456163857777956351666251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4226073553063623579761155838062949361 : Int) * 1208202531944868977892065066401 + (627961337347038441503906250000 : Int) * 1887816456163857777956351666251562500) * (1887816456163857777956351666251562500 : Int) = (5207263142668371144611009353687949361 : Int) * 1887816456163857777956351666251562500 * 1208202531944868977892065066401 := rfl
  have hBridge21 : ((q11EdgeS004G015082P03U ^ 2) + (q11EdgeS004G015082Y ^ 2)) = N3.frac (5207263142668371144611009353687949361) (1887816456163857777956351666251562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G015082P03LogArgument = N3.frac (5207263142668371144611009353687949361) (1887816456163857777956351666251562500) := rfl
  have hInt23 : (1887816456163857777956351666251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1887816456163857777956351666251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5207263142668371144611009353687949361 : Int) * 1887816456163857777956351666251562500 = (5207263142668371144611009353687949361 : Int) * 1887816456163857777956351666251562500 := rfl
  have hBridge26 : ((q11EdgeS004G015082P03U ^ 2) + (q11EdgeS004G015082Y ^ 2)) = q11EdgeS004G015082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G015082P03AtanArgument_exact : q11EdgeS004G015082P03U / q11EdgeS004G015082Y = q11EdgeS004G015082P03AtanArgument := by
  have hBridge1 : q11EdgeS004G015082P03U = N3.frac (2055741606589608231) (1373978331766501250) := rfl
  have hBridge2 : q11EdgeS004G015082Y = N3.frac (792440115937500) (1099182665413201) := rfl
  have hInt3 : (1373978331766501250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1099182665413201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (330183381640625000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (792440115937500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2055741606589608231 : Int) * 1099182665413201 * (330183381640625000 : Int) = (685247202196536077 : Int) * 1373978331766501250 * (792440115937500 : Int) := rfl
  have hBridge8 : (q11EdgeS004G015082P03U / q11EdgeS004G015082Y) = N3.frac (685247202196536077) (330183381640625000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G015082P03AtanArgument = N3.frac (685247202196536077) (330183381640625000) := rfl
  have hInt10 : (330183381640625000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (330183381640625000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (685247202196536077 : Int) * 330183381640625000 = (685247202196536077 : Int) * 330183381640625000 := rfl
  have hBridge13 : (q11EdgeS004G015082P03U / q11EdgeS004G015082Y) = q11EdgeS004G015082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G015082P03LogK : Int := 2
def q11EdgeS004G015082P03LogDown : Rat := ((758210147437 : Rat) / 1099511627776)
def q11EdgeS004G015082P03LogUp : Rat := ((379105073719 : Rat) / 549755813888)
def q11EdgeS004G015082P03LogY : Rat := ((-341301480339 : Rat) / 1857721775213)
theorem q11EdgeS004G015082P03LogK_exact : logRed q11EdgeS004G015082P03LogArgument = q11EdgeS004G015082P03LogK := by
  have hBridge1 : q11EdgeS004G015082P03LogArgument = N3.frac (5207263142668371144611009353687949361) (1887816456163857777956351666251562500) := rfl
  have hInt2 : (1887816456163857777956351666251562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-86075608385446816411289368646460759 : Int) * 5207263142668371144611009353687949361 + (237426865077284584630568323782821482 : Int) * 1887816456163857777956351666251562500 = 1 := rfl
  have hBridge4 : q11EdgeS004G015082P03LogArgument.num = (5207263142668371144611009353687949361 : Int) ∧ q11EdgeS004G015082P03LogArgument.den = (1887816456163857777956351666251562500 : Nat) := N3.canonical hInt2 (-86075608385446816411289368646460759) (237426865077284584630568323782821482) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 121 ≤ 5207263142668371144611009353687949361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (5207263142668371144611009353687949361 : Nat) < 2 ^ (121 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 5207263142668371144611009353687949361 = 121 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 120 ≤ 1887816456163857777956351666251562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1887816456163857777956351666251562500 : Nat) < 2 ^ (120 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1887816456163857777956351666251562500 = 120 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1887816456163857777956351666251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3775632912327715555912703332503125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5207263142668371144611009353687949361 : Int) * 1 * (3775632912327715555912703332503125000 : Int) = (5207263142668371144611009353687949361 : Int) * 1887816456163857777956351666251562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G015082P03LogArgument / pow2z (1 : Int)) = N3.frac (5207263142668371144611009353687949361) (3775632912327715555912703332503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3775632912327715555912703332503125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3775632912327715555912703332503124999 rfl
  have hInt41 : (4 : Int) * 3775632912327715555912703332503125000 < (5207263142668371144611009353687949361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 519257778694251210182214731051348082 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G015082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (121 : Int) - 120 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G015082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G015082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5207263142668371144611009353687949361 : Int) - (Nat.log2 1887816456163857777956351666251562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G015082P03LogArgument (1) he hBridge42
theorem q11EdgeS004G015082P03LogDown_exact : rdn (q11EdgeS004G015082P03LogArgument / pow2z q11EdgeS004G015082P03LogK) = q11EdgeS004G015082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G015082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G015082P03LogK]
  have hBridge8 : pow2z q11EdgeS004G015082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082P03LogArgument = N3.frac (5207263142668371144611009353687949361) (1887816456163857777956351666251562500) := rfl
  have hInt10 : (1887816456163857777956351666251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7551265824655431111825406665006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5207263142668371144611009353687949361 : Int) * 1 * (7551265824655431111825406665006250000 : Int) = (5207263142668371144611009353687949361 : Int) * 1887816456163857777956351666251562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082P03LogArgument / pow2z q11EdgeS004G015082P03LogK) = N3.frac (5207263142668371144611009353687949361) (7551265824655431111825406665006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (7551265824655431111825406665006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (758210147437 : Int) * 7551265824655431111825406665006250000 ≤ (5207263142668371144611009353687949361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5296264341820763126927629642087801136 rfl
  have hInt18 : (5207263142668371144611009353687949361 : Int) * 1099511627776 < ((758210147437 : Int)+1) * 7551265824655431111825406665006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2255001482834667984897777022918448863 rfl
  have hBridge19 : (rdn (q11EdgeS004G015082P03LogArgument / pow2z q11EdgeS004G015082P03LogK)) = N3.frac (758210147437) 1099511627776 := root129_rdn_cert (758210147437 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G015082P03LogDown = N3.frac (758210147437) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (758210147437 : Int) * 1099511627776 = (758210147437 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G015082P03LogArgument / pow2z q11EdgeS004G015082P03LogK)) = q11EdgeS004G015082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G015082P03LogUp_exact : rup (q11EdgeS004G015082P03LogArgument / pow2z q11EdgeS004G015082P03LogK) = q11EdgeS004G015082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G015082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G015082P03LogK]
  have hBridge8 : pow2z q11EdgeS004G015082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082P03LogArgument = N3.frac (5207263142668371144611009353687949361) (1887816456163857777956351666251562500) := rfl
  have hInt10 : (1887816456163857777956351666251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7551265824655431111825406665006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5207263142668371144611009353687949361 : Int) * 1 * (7551265824655431111825406665006250000 : Int) = (5207263142668371144611009353687949361 : Int) * 1887816456163857777956351666251562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082P03LogArgument / pow2z q11EdgeS004G015082P03LogK) = N3.frac (5207263142668371144611009353687949361) (7551265824655431111825406665006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (7551265824655431111825406665006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((758210147438 : Int)-1) * 7551265824655431111825406665006250000 < (5207263142668371144611009353687949361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5296264341820763126927629642087801135 rfl
  have hInt18 : (5207263142668371144611009353687949361 : Int) * 1099511627776 ≤ (758210147438 : Int) * 7551265824655431111825406665006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2255001482834667984897777022918448864 rfl
  have hBridge19 : (rup (q11EdgeS004G015082P03LogArgument / pow2z q11EdgeS004G015082P03LogK)) = N3.frac (758210147438) 1099511627776 := root129_rup_cert (758210147438 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G015082P03LogUp = N3.frac (379105073719) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (758210147438 : Int) * 549755813888 = (379105073719 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G015082P03LogArgument / pow2z q11EdgeS004G015082P03LogK)) = q11EdgeS004G015082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G015082P03LogY_exact : logCoordinate q11EdgeS004G015082P03LogDown = q11EdgeS004G015082P03LogY := by
  have hBridge1 : q11EdgeS004G015082P03LogDown = N3.frac (758210147437) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((758210147437 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-341301480339 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G015082P03LogDown - (1 : Rat)) = N3.frac (-341301480339) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((758210147437 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1857721775213 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G015082P03LogDown + (1 : Rat)) = N3.frac (1857721775213) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1857721775213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1857721775213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-341301480339 : Int) * 1099511627776 * (1857721775213 : Int) = (-341301480339 : Int) * 1099511627776 * (1857721775213 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G015082P03LogDown - (1 : Rat)) / (q11EdgeS004G015082P03LogDown + (1 : Rat))) = N3.frac (-341301480339) (1857721775213) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G015082P03LogDown = ((q11EdgeS004G015082P03LogDown - (1 : Rat)) / (q11EdgeS004G015082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G015082P03LogDown = N3.frac (-341301480339) (1857721775213) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G015082P03LogY = N3.frac (-341301480339) (1857721775213) := rfl
  have hInt23 : (1857721775213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1857721775213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-341301480339 : Int) * 1857721775213 = (-341301480339 : Int) * 1857721775213 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G015082P03LogDown = q11EdgeS004G015082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G015082P03LogH0 : Rat := ((190645564916512960235127113775678102548559463739958480684230521158294037850714751587142548029213619552837066291701444656797548 : Rat) / 188480943210900390284948220012357684567711548246484982872353237863287649814647781973963082537839104168013051170918868003321865)
def q11EdgeS004G015082P03LogH1 : Rat := ((55747695573743790900172713717735203838621545490112147030734200275406812169649556991771002000693637569 : Rat) / 163842798686437617280681979084125886015944138875628534766050904829471498313615430782901378241487798755)
def q11EdgeS004G015082P03LogH2 : Rat := ((3243372677582639575449933260870346352270166641698122729458210216167693500768 : Rat) / 15825037931681544720792658757912227941246370935951721248869877354237534937465)
def q11EdgeS004G015082P03LogH3 : Rat := ((134547705312871938554126486623197342532464683142055 : Rat) / 917093070480697232730023971146249122004748442554397)
def q11EdgeS004G015082P03LogH4 : Rat := ((39010812439440276345143348 : Rat) / 341661889215953470018341531)
def q11EdgeS004G015082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G015082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G015082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G015082P03LogP1 : Rat := ((116486700481592803554921 : Rat) / 3451130194100540101195369)
def q11EdgeS004G015082P03LogP2 : Rat := ((13569151389088313091653660537288728975063316241 : Rat) / 11910299616632431593896415209691547039022707046161)
def q11EdgeS004G015082P03LogP3 : Rat := ((1580625673650119259945723833244349057996413966391353042549724034771961 : Rat) / 41103994627744272002058853916655137509730833599874600646415265855162428409)
def q11EdgeS004G015082P03LogP4 : Rat := ((184121869419997296741566103575129113978502536797529614096764480089226875925733574896374370081 : Rat) / 141855236957954646996261453752489944602549037987557172957619831021187444427372667344503357784837921)
def q11EdgeS004G015082P03LogP5 : Rat := ((21447749055238166396095362527932898896940986303000534395403111513400794509097252554482611716453791239739088862718601 : Rat) / 489560891456884130610255116915214765110939086354506449019099319125422467051033199932371642955426244592241691353036020787849)
def q11EdgeS004G015082P03LogP6 : Rat := ((2498377520201893314986598406940353643754300834238202257993027360155518665634609663329286793325985520079783242053889941716688186617271785521 : Rat) / 1689538374357629973876861269468990050672597073470364279569424201470112315958104436566241247073706052242176527816004678355344087397305732378050271281)
theorem q11EdgeS004G015082P03LogH6_exact : hsum (q11EdgeS004G015082P03LogY ^ 2) 6 0 = q11EdgeS004G015082P03LogH6 := by
  have hBridge1 : q11EdgeS004G015082P03LogY = N3.frac (-341301480339) (1857721775213) := rfl
  have hInt2 : (1857721775213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1857721775213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3451130194100540101195369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-341301480339 : Int) * (-341301480339 : Int) * (3451130194100540101195369 : Int) = (116486700481592803554921 : Int) * 1857721775213 * 1857721775213 := rfl
  have hBridge6 : (q11EdgeS004G015082P03LogY * q11EdgeS004G015082P03LogY) = N3.frac (116486700481592803554921) (3451130194100540101195369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P03LogY ^ 2) = (q11EdgeS004G015082P03LogY * q11EdgeS004G015082P03LogY) := pow_two q11EdgeS004G015082P03LogY
  have hBridge8 : (q11EdgeS004G015082P03LogY ^ 2) = N3.frac (116486700481592803554921) (3451130194100540101195369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G015082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G015082P03LogH5_exact : hsum (q11EdgeS004G015082P03LogY ^ 2) 5 1 = q11EdgeS004G015082P03LogH5 := by
  have hBridge1 : q11EdgeS004G015082P03LogY = N3.frac (-341301480339) (1857721775213) := rfl
  have hInt2 : (1857721775213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1857721775213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3451130194100540101195369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-341301480339 : Int) * (-341301480339 : Int) * (3451130194100540101195369 : Int) = (116486700481592803554921 : Int) * 1857721775213 * 1857721775213 := rfl
  have hBridge6 : (q11EdgeS004G015082P03LogY * q11EdgeS004G015082P03LogY) = N3.frac (116486700481592803554921) (3451130194100540101195369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P03LogY ^ 2) = (q11EdgeS004G015082P03LogY * q11EdgeS004G015082P03LogY) := pow_two q11EdgeS004G015082P03LogY
  have hBridge8 : (q11EdgeS004G015082P03LogY ^ 2) = N3.frac (116486700481592803554921) (3451130194100540101195369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3451130194100540101195369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (116486700481592803554921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3451130194100540101195369 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G015082P03LogY ^ 2) * q11EdgeS004G015082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G015082P03LogY ^ 2) * q11EdgeS004G015082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G015082P03LogY ^ 2) * q11EdgeS004G015082P03LogH6)) = q11EdgeS004G015082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082P03LogY ^ 2) 5 0 q11EdgeS004G015082P03LogH6 q11EdgeS004G015082P03LogH5 q11EdgeS004G015082P03LogH6_exact hBridge32
theorem q11EdgeS004G015082P03LogH4_exact : hsum (q11EdgeS004G015082P03LogY ^ 2) 4 2 = q11EdgeS004G015082P03LogH4 := by
  have hBridge1 : q11EdgeS004G015082P03LogY = N3.frac (-341301480339) (1857721775213) := rfl
  have hInt2 : (1857721775213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1857721775213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3451130194100540101195369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-341301480339 : Int) * (-341301480339 : Int) * (3451130194100540101195369 : Int) = (116486700481592803554921 : Int) * 1857721775213 * 1857721775213 := rfl
  have hBridge6 : (q11EdgeS004G015082P03LogY * q11EdgeS004G015082P03LogY) = N3.frac (116486700481592803554921) (3451130194100540101195369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P03LogY ^ 2) = (q11EdgeS004G015082P03LogY * q11EdgeS004G015082P03LogY) := pow_two q11EdgeS004G015082P03LogY
  have hBridge8 : (q11EdgeS004G015082P03LogY ^ 2) = N3.frac (116486700481592803554921) (3451130194100540101195369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082P03LogH4 = N3.frac (39010812439440276345143348) (341661889215953470018341531) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3451130194100540101195369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37962432135105941113149059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (116486700481592803554921 : Int) * (1 : Int) * (37962432135105941113149059 : Int) = (116486700481592803554921 : Int) * 3451130194100540101195369 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G015082P03LogY ^ 2) * q11EdgeS004G015082P03LogH5) = N3.frac (116486700481592803554921) (37962432135105941113149059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37962432135105941113149059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (341661889215953470018341531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37962432135105941113149059 + (116486700481592803554921 : Int) * 9) * (341661889215953470018341531 : Int) = (39010812439440276345143348 : Int) * 9 * 37962432135105941113149059 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G015082P03LogY ^ 2) * q11EdgeS004G015082P03LogH5)) = N3.frac (39010812439440276345143348) (341661889215953470018341531) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (341661889215953470018341531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (341661889215953470018341531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39010812439440276345143348 : Int) * 341661889215953470018341531 = (39010812439440276345143348 : Int) * 341661889215953470018341531 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G015082P03LogY ^ 2) * q11EdgeS004G015082P03LogH5)) = q11EdgeS004G015082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082P03LogY ^ 2) 4 1 q11EdgeS004G015082P03LogH5 q11EdgeS004G015082P03LogH4 q11EdgeS004G015082P03LogH5_exact hBridge32
theorem q11EdgeS004G015082P03LogH3_exact : hsum (q11EdgeS004G015082P03LogY ^ 2) 3 3 = q11EdgeS004G015082P03LogH3 := by
  have hBridge1 : q11EdgeS004G015082P03LogY = N3.frac (-341301480339) (1857721775213) := rfl
  have hInt2 : (1857721775213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1857721775213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3451130194100540101195369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-341301480339 : Int) * (-341301480339 : Int) * (3451130194100540101195369 : Int) = (116486700481592803554921 : Int) * 1857721775213 * 1857721775213 := rfl
  have hBridge6 : (q11EdgeS004G015082P03LogY * q11EdgeS004G015082P03LogY) = N3.frac (116486700481592803554921) (3451130194100540101195369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P03LogY ^ 2) = (q11EdgeS004G015082P03LogY * q11EdgeS004G015082P03LogY) := pow_two q11EdgeS004G015082P03LogY
  have hBridge8 : (q11EdgeS004G015082P03LogY ^ 2) = N3.frac (116486700481592803554921) (3451130194100540101195369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082P03LogH3 = N3.frac (134547705312871938554126486623197342532464683142055) (917093070480697232730023971146249122004748442554397) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082P03LogH4 = N3.frac (39010812439440276345143348) (341661889215953470018341531) := rfl
  have hInt19 : (3451130194100540101195369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (341661889215953470018341531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (131013295782956747532860567306607017429249777507771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (116486700481592803554921 : Int) * (39010812439440276345143348 : Int) * (131013295782956747532860567306607017429249777507771 : Int) = (504915647130741574466559902370046443316415090612 : Int) * 3451130194100540101195369 * 341661889215953470018341531 := rfl
  have hBridge23 : ((q11EdgeS004G015082P03LogY ^ 2) * q11EdgeS004G015082P03LogH4) = N3.frac (504915647130741574466559902370046443316415090612) (131013295782956747532860567306607017429249777507771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (131013295782956747532860567306607017429249777507771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (917093070480697232730023971146249122004748442554397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 131013295782956747532860567306607017429249777507771 + (504915647130741574466559902370046443316415090612 : Int) * 7) * (917093070480697232730023971146249122004748442554397 : Int) = (134547705312871938554126486623197342532464683142055 : Int) * 7 * 131013295782956747532860567306607017429249777507771 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G015082P03LogY ^ 2) * q11EdgeS004G015082P03LogH4)) = N3.frac (134547705312871938554126486623197342532464683142055) (917093070480697232730023971146249122004748442554397) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (917093070480697232730023971146249122004748442554397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (917093070480697232730023971146249122004748442554397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (134547705312871938554126486623197342532464683142055 : Int) * 917093070480697232730023971146249122004748442554397 = (134547705312871938554126486623197342532464683142055 : Int) * 917093070480697232730023971146249122004748442554397 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G015082P03LogY ^ 2) * q11EdgeS004G015082P03LogH4)) = q11EdgeS004G015082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082P03LogY ^ 2) 3 2 q11EdgeS004G015082P03LogH4 q11EdgeS004G015082P03LogH3 q11EdgeS004G015082P03LogH4_exact hBridge32
theorem q11EdgeS004G015082P03LogH2_exact : hsum (q11EdgeS004G015082P03LogY ^ 2) 2 4 = q11EdgeS004G015082P03LogH2 := by
  have hBridge1 : q11EdgeS004G015082P03LogY = N3.frac (-341301480339) (1857721775213) := rfl
  have hInt2 : (1857721775213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1857721775213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3451130194100540101195369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-341301480339 : Int) * (-341301480339 : Int) * (3451130194100540101195369 : Int) = (116486700481592803554921 : Int) * 1857721775213 * 1857721775213 := rfl
  have hBridge6 : (q11EdgeS004G015082P03LogY * q11EdgeS004G015082P03LogY) = N3.frac (116486700481592803554921) (3451130194100540101195369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P03LogY ^ 2) = (q11EdgeS004G015082P03LogY * q11EdgeS004G015082P03LogY) := pow_two q11EdgeS004G015082P03LogY
  have hBridge8 : (q11EdgeS004G015082P03LogY ^ 2) = N3.frac (116486700481592803554921) (3451130194100540101195369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082P03LogH2 = N3.frac (3243372677582639575449933260870346352270166641698122729458210216167693500768) (15825037931681544720792658757912227941246370935951721248869877354237534937465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082P03LogH3 = N3.frac (134547705312871938554126486623197342532464683142055) (917093070480697232730023971146249122004748442554397) := rfl
  have hInt19 : (3451130194100540101195369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (917093070480697232730023971146249122004748442554397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3165007586336308944158531751582445588249274187190344249773975470847506987493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (116486700481592803554921 : Int) * (134547705312871938554126486623197342532464683142055 : Int) * (3165007586336308944158531751582445588249274187190344249773975470847506987493 : Int) = (15673018249266126258280301857580152804178490901555695936846949064037302655 : Int) * 3451130194100540101195369 * 917093070480697232730023971146249122004748442554397 := rfl
  have hBridge23 : ((q11EdgeS004G015082P03LogY ^ 2) * q11EdgeS004G015082P03LogH3) = N3.frac (15673018249266126258280301857580152804178490901555695936846949064037302655) (3165007586336308944158531751582445588249274187190344249773975470847506987493) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3165007586336308944158531751582445588249274187190344249773975470847506987493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15825037931681544720792658757912227941246370935951721248869877354237534937465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3165007586336308944158531751582445588249274187190344249773975470847506987493 + (15673018249266126258280301857580152804178490901555695936846949064037302655 : Int) * 5) * (15825037931681544720792658757912227941246370935951721248869877354237534937465 : Int) = (3243372677582639575449933260870346352270166641698122729458210216167693500768 : Int) * 5 * 3165007586336308944158531751582445588249274187190344249773975470847506987493 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G015082P03LogY ^ 2) * q11EdgeS004G015082P03LogH3)) = N3.frac (3243372677582639575449933260870346352270166641698122729458210216167693500768) (15825037931681544720792658757912227941246370935951721248869877354237534937465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15825037931681544720792658757912227941246370935951721248869877354237534937465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15825037931681544720792658757912227941246370935951721248869877354237534937465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3243372677582639575449933260870346352270166641698122729458210216167693500768 : Int) * 15825037931681544720792658757912227941246370935951721248869877354237534937465 = (3243372677582639575449933260870346352270166641698122729458210216167693500768 : Int) * 15825037931681544720792658757912227941246370935951721248869877354237534937465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G015082P03LogY ^ 2) * q11EdgeS004G015082P03LogH3)) = q11EdgeS004G015082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082P03LogY ^ 2) 2 3 q11EdgeS004G015082P03LogH3 q11EdgeS004G015082P03LogH2 q11EdgeS004G015082P03LogH3_exact hBridge32
theorem q11EdgeS004G015082P03LogH1_exact : hsum (q11EdgeS004G015082P03LogY ^ 2) 1 5 = q11EdgeS004G015082P03LogH1 := by
  have hBridge1 : q11EdgeS004G015082P03LogY = N3.frac (-341301480339) (1857721775213) := rfl
  have hInt2 : (1857721775213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1857721775213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3451130194100540101195369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-341301480339 : Int) * (-341301480339 : Int) * (3451130194100540101195369 : Int) = (116486700481592803554921 : Int) * 1857721775213 * 1857721775213 := rfl
  have hBridge6 : (q11EdgeS004G015082P03LogY * q11EdgeS004G015082P03LogY) = N3.frac (116486700481592803554921) (3451130194100540101195369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P03LogY ^ 2) = (q11EdgeS004G015082P03LogY * q11EdgeS004G015082P03LogY) := pow_two q11EdgeS004G015082P03LogY
  have hBridge8 : (q11EdgeS004G015082P03LogY ^ 2) = N3.frac (116486700481592803554921) (3451130194100540101195369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082P03LogH1 = N3.frac (55747695573743790900172713717735203838621545490112147030734200275406812169649556991771002000693637569) (163842798686437617280681979084125886015944138875628534766050904829471498313615430782901378241487798755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082P03LogH2 = N3.frac (3243372677582639575449933260870346352270166641698122729458210216167693500768) (15825037931681544720792658757912227941246370935951721248869877354237534937465) := rfl
  have hInt19 : (3451130194100540101195369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15825037931681544720792658757912227941246370935951721248869877354237534937465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54614266228812539093560659694708628671981379625209511588683634943157166104538476927633792747162599585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (116486700481592803554921 : Int) * (3243372677582639575449933260870346352270166641698122729458210216167693500768 : Int) * (54614266228812539093560659694708628671981379625209511588683634943157166104538476927633792747162599585 : Int) = (377809781643750602204018007675525055546721954967545147350188444083215355037026688045736417843679328 : Int) * 3451130194100540101195369 * 15825037931681544720792658757912227941246370935951721248869877354237534937465 := rfl
  have hBridge23 : ((q11EdgeS004G015082P03LogY ^ 2) * q11EdgeS004G015082P03LogH2) = N3.frac (377809781643750602204018007675525055546721954967545147350188444083215355037026688045736417843679328) (54614266228812539093560659694708628671981379625209511588683634943157166104538476927633792747162599585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54614266228812539093560659694708628671981379625209511588683634943157166104538476927633792747162599585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (163842798686437617280681979084125886015944138875628534766050904829471498313615430782901378241487798755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54614266228812539093560659694708628671981379625209511588683634943157166104538476927633792747162599585 + (377809781643750602204018007675525055546721954967545147350188444083215355037026688045736417843679328 : Int) * 3) * (163842798686437617280681979084125886015944138875628534766050904829471498313615430782901378241487798755 : Int) = (55747695573743790900172713717735203838621545490112147030734200275406812169649556991771002000693637569 : Int) * 3 * 54614266228812539093560659694708628671981379625209511588683634943157166104538476927633792747162599585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G015082P03LogY ^ 2) * q11EdgeS004G015082P03LogH2)) = N3.frac (55747695573743790900172713717735203838621545490112147030734200275406812169649556991771002000693637569) (163842798686437617280681979084125886015944138875628534766050904829471498313615430782901378241487798755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (163842798686437617280681979084125886015944138875628534766050904829471498313615430782901378241487798755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (163842798686437617280681979084125886015944138875628534766050904829471498313615430782901378241487798755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (55747695573743790900172713717735203838621545490112147030734200275406812169649556991771002000693637569 : Int) * 163842798686437617280681979084125886015944138875628534766050904829471498313615430782901378241487798755 = (55747695573743790900172713717735203838621545490112147030734200275406812169649556991771002000693637569 : Int) * 163842798686437617280681979084125886015944138875628534766050904829471498313615430782901378241487798755 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G015082P03LogY ^ 2) * q11EdgeS004G015082P03LogH2)) = q11EdgeS004G015082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082P03LogY ^ 2) 1 4 q11EdgeS004G015082P03LogH2 q11EdgeS004G015082P03LogH1 q11EdgeS004G015082P03LogH2_exact hBridge32
theorem q11EdgeS004G015082P03LogH0_exact : hsum (q11EdgeS004G015082P03LogY ^ 2) 0 6 = q11EdgeS004G015082P03LogH0 := by
  have hBridge1 : q11EdgeS004G015082P03LogY = N3.frac (-341301480339) (1857721775213) := rfl
  have hInt2 : (1857721775213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1857721775213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3451130194100540101195369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-341301480339 : Int) * (-341301480339 : Int) * (3451130194100540101195369 : Int) = (116486700481592803554921 : Int) * 1857721775213 * 1857721775213 := rfl
  have hBridge6 : (q11EdgeS004G015082P03LogY * q11EdgeS004G015082P03LogY) = N3.frac (116486700481592803554921) (3451130194100540101195369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P03LogY ^ 2) = (q11EdgeS004G015082P03LogY * q11EdgeS004G015082P03LogY) := pow_two q11EdgeS004G015082P03LogY
  have hBridge8 : (q11EdgeS004G015082P03LogY ^ 2) = N3.frac (116486700481592803554921) (3451130194100540101195369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082P03LogH0 = N3.frac (190645564916512960235127113775678102548559463739958480684230521158294037850714751587142548029213619552837066291701444656797548) (188480943210900390284948220012357684567711548246484982872353237863287649814647781973963082537839104168013051170918868003321865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082P03LogH1 = N3.frac (55747695573743790900172713717735203838621545490112147030734200275406812169649556991771002000693637569) (163842798686437617280681979084125886015944138875628534766050904829471498313615430782901378241487798755) := rfl
  have hInt19 : (3451130194100540101195369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (163842798686437617280681979084125886015944138875628534766050904829471498313615430782901378241487798755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (188480943210900390284948220012357684567711548246484982872353237863287649814647781973963082537839104168013051170918868003321865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (116486700481592803554921 : Int) * (55747695573743790900172713717735203838621545490112147030734200275406812169649556991771002000693637569 : Int) * (188480943210900390284948220012357684567711548246484982872353237863287649814647781973963082537839104168013051170918868003321865 : Int) = (2164621705612569950178893763320417980847915493473497811877283295006388036066969613179465491374515384824015120782576653475683 : Int) * 3451130194100540101195369 * 163842798686437617280681979084125886015944138875628534766050904829471498313615430782901378241487798755 := rfl
  have hBridge23 : ((q11EdgeS004G015082P03LogY ^ 2) * q11EdgeS004G015082P03LogH1) = N3.frac (2164621705612569950178893763320417980847915493473497811877283295006388036066969613179465491374515384824015120782576653475683) (188480943210900390284948220012357684567711548246484982872353237863287649814647781973963082537839104168013051170918868003321865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (188480943210900390284948220012357684567711548246484982872353237863287649814647781973963082537839104168013051170918868003321865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (188480943210900390284948220012357684567711548246484982872353237863287649814647781973963082537839104168013051170918868003321865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 188480943210900390284948220012357684567711548246484982872353237863287649814647781973963082537839104168013051170918868003321865 + (2164621705612569950178893763320417980847915493473497811877283295006388036066969613179465491374515384824015120782576653475683 : Int) * 1) * (188480943210900390284948220012357684567711548246484982872353237863287649814647781973963082537839104168013051170918868003321865 : Int) = (190645564916512960235127113775678102548559463739958480684230521158294037850714751587142548029213619552837066291701444656797548 : Int) * 1 * 188480943210900390284948220012357684567711548246484982872353237863287649814647781973963082537839104168013051170918868003321865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G015082P03LogY ^ 2) * q11EdgeS004G015082P03LogH1)) = N3.frac (190645564916512960235127113775678102548559463739958480684230521158294037850714751587142548029213619552837066291701444656797548) (188480943210900390284948220012357684567711548246484982872353237863287649814647781973963082537839104168013051170918868003321865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (188480943210900390284948220012357684567711548246484982872353237863287649814647781973963082537839104168013051170918868003321865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (188480943210900390284948220012357684567711548246484982872353237863287649814647781973963082537839104168013051170918868003321865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (190645564916512960235127113775678102548559463739958480684230521158294037850714751587142548029213619552837066291701444656797548 : Int) * 188480943210900390284948220012357684567711548246484982872353237863287649814647781973963082537839104168013051170918868003321865 = (190645564916512960235127113775678102548559463739958480684230521158294037850714751587142548029213619552837066291701444656797548 : Int) * 188480943210900390284948220012357684567711548246484982872353237863287649814647781973963082537839104168013051170918868003321865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G015082P03LogY ^ 2) * q11EdgeS004G015082P03LogH1)) = q11EdgeS004G015082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082P03LogY ^ 2) 0 5 q11EdgeS004G015082P03LogH1 q11EdgeS004G015082P03LogH0 q11EdgeS004G015082P03LogH1_exact hBridge32
theorem q11EdgeS004G015082P03LogP0_exact : (q11EdgeS004G015082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G015082P03LogP0 := by
  have hBridge1 : q11EdgeS004G015082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G015082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G015082P03LogP1_exact : (q11EdgeS004G015082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G015082P03LogP1 := by
  have hBridge1 : q11EdgeS004G015082P03LogP1 = N3.frac (116486700481592803554921) (3451130194100540101195369) := rfl
  have hBridge2 : q11EdgeS004G015082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G015082P03LogY = N3.frac (-341301480339) (1857721775213) := rfl
  have hInt4 : (1857721775213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1857721775213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3451130194100540101195369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-341301480339 : Int) * (-341301480339 : Int) * (3451130194100540101195369 : Int) = (116486700481592803554921 : Int) * 1857721775213 * 1857721775213 := rfl
  have hBridge8 : (q11EdgeS004G015082P03LogY * q11EdgeS004G015082P03LogY) = N3.frac (116486700481592803554921) (3451130194100540101195369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P03LogY ^ 2) = (q11EdgeS004G015082P03LogY * q11EdgeS004G015082P03LogY) := pow_two q11EdgeS004G015082P03LogY
  have hBridge10 : (q11EdgeS004G015082P03LogY ^ 2) = N3.frac (116486700481592803554921) (3451130194100540101195369) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3451130194100540101195369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3451130194100540101195369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (116486700481592803554921 : Int) * (3451130194100540101195369 : Int) = (116486700481592803554921 : Int) * 1 * 3451130194100540101195369 := rfl
  have hBridge15 : (q11EdgeS004G015082P03LogP0 * (q11EdgeS004G015082P03LogY ^ 2)) = N3.frac (116486700481592803554921) (3451130194100540101195369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3451130194100540101195369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3451130194100540101195369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (116486700481592803554921 : Int) * 3451130194100540101195369 = (116486700481592803554921 : Int) * 3451130194100540101195369 := rfl
  have hBridge19 : (q11EdgeS004G015082P03LogP0 * (q11EdgeS004G015082P03LogY ^ 2)) = q11EdgeS004G015082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P03LogY ^ 2) 0 q11EdgeS004G015082P03LogP0 q11EdgeS004G015082P03LogP1 q11EdgeS004G015082P03LogP0_exact hBridge19
theorem q11EdgeS004G015082P03LogP2_exact : (q11EdgeS004G015082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G015082P03LogP2 := by
  have hBridge1 : q11EdgeS004G015082P03LogP2 = N3.frac (13569151389088313091653660537288728975063316241) (11910299616632431593896415209691547039022707046161) := rfl
  have hBridge2 : q11EdgeS004G015082P03LogP1 = N3.frac (116486700481592803554921) (3451130194100540101195369) := rfl
  have hBridge3 : q11EdgeS004G015082P03LogY = N3.frac (-341301480339) (1857721775213) := rfl
  have hInt4 : (1857721775213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1857721775213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3451130194100540101195369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-341301480339 : Int) * (-341301480339 : Int) * (3451130194100540101195369 : Int) = (116486700481592803554921 : Int) * 1857721775213 * 1857721775213 := rfl
  have hBridge8 : (q11EdgeS004G015082P03LogY * q11EdgeS004G015082P03LogY) = N3.frac (116486700481592803554921) (3451130194100540101195369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P03LogY ^ 2) = (q11EdgeS004G015082P03LogY * q11EdgeS004G015082P03LogY) := pow_two q11EdgeS004G015082P03LogY
  have hBridge10 : (q11EdgeS004G015082P03LogY ^ 2) = N3.frac (116486700481592803554921) (3451130194100540101195369) := hBridge9.trans hBridge8
  have hInt11 : (3451130194100540101195369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3451130194100540101195369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11910299616632431593896415209691547039022707046161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116486700481592803554921 : Int) * (116486700481592803554921 : Int) * (11910299616632431593896415209691547039022707046161 : Int) = (13569151389088313091653660537288728975063316241 : Int) * 3451130194100540101195369 * 3451130194100540101195369 := rfl
  have hBridge15 : (q11EdgeS004G015082P03LogP1 * (q11EdgeS004G015082P03LogY ^ 2)) = N3.frac (13569151389088313091653660537288728975063316241) (11910299616632431593896415209691547039022707046161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11910299616632431593896415209691547039022707046161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11910299616632431593896415209691547039022707046161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13569151389088313091653660537288728975063316241 : Int) * 11910299616632431593896415209691547039022707046161 = (13569151389088313091653660537288728975063316241 : Int) * 11910299616632431593896415209691547039022707046161 := rfl
  have hBridge19 : (q11EdgeS004G015082P03LogP1 * (q11EdgeS004G015082P03LogY ^ 2)) = q11EdgeS004G015082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P03LogY ^ 2) 1 q11EdgeS004G015082P03LogP1 q11EdgeS004G015082P03LogP2 q11EdgeS004G015082P03LogP1_exact hBridge19
theorem q11EdgeS004G015082P03LogP3_exact : (q11EdgeS004G015082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G015082P03LogP3 := by
  have hBridge1 : q11EdgeS004G015082P03LogP3 = N3.frac (1580625673650119259945723833244349057996413966391353042549724034771961) (41103994627744272002058853916655137509730833599874600646415265855162428409) := rfl
  have hBridge2 : q11EdgeS004G015082P03LogP2 = N3.frac (13569151389088313091653660537288728975063316241) (11910299616632431593896415209691547039022707046161) := rfl
  have hBridge3 : q11EdgeS004G015082P03LogY = N3.frac (-341301480339) (1857721775213) := rfl
  have hInt4 : (1857721775213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1857721775213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3451130194100540101195369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-341301480339 : Int) * (-341301480339 : Int) * (3451130194100540101195369 : Int) = (116486700481592803554921 : Int) * 1857721775213 * 1857721775213 := rfl
  have hBridge8 : (q11EdgeS004G015082P03LogY * q11EdgeS004G015082P03LogY) = N3.frac (116486700481592803554921) (3451130194100540101195369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P03LogY ^ 2) = (q11EdgeS004G015082P03LogY * q11EdgeS004G015082P03LogY) := pow_two q11EdgeS004G015082P03LogY
  have hBridge10 : (q11EdgeS004G015082P03LogY ^ 2) = N3.frac (116486700481592803554921) (3451130194100540101195369) := hBridge9.trans hBridge8
  have hInt11 : (11910299616632431593896415209691547039022707046161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3451130194100540101195369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (41103994627744272002058853916655137509730833599874600646415265855162428409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13569151389088313091653660537288728975063316241 : Int) * (116486700481592803554921 : Int) * (41103994627744272002058853916655137509730833599874600646415265855162428409 : Int) = (1580625673650119259945723833244349057996413966391353042549724034771961 : Int) * 11910299616632431593896415209691547039022707046161 * 3451130194100540101195369 := rfl
  have hBridge15 : (q11EdgeS004G015082P03LogP2 * (q11EdgeS004G015082P03LogY ^ 2)) = N3.frac (1580625673650119259945723833244349057996413966391353042549724034771961) (41103994627744272002058853916655137509730833599874600646415265855162428409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (41103994627744272002058853916655137509730833599874600646415265855162428409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (41103994627744272002058853916655137509730833599874600646415265855162428409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1580625673650119259945723833244349057996413966391353042549724034771961 : Int) * 41103994627744272002058853916655137509730833599874600646415265855162428409 = (1580625673650119259945723833244349057996413966391353042549724034771961 : Int) * 41103994627744272002058853916655137509730833599874600646415265855162428409 := rfl
  have hBridge19 : (q11EdgeS004G015082P03LogP2 * (q11EdgeS004G015082P03LogY ^ 2)) = q11EdgeS004G015082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P03LogY ^ 2) 2 q11EdgeS004G015082P03LogP2 q11EdgeS004G015082P03LogP3 q11EdgeS004G015082P03LogP2_exact hBridge19
theorem q11EdgeS004G015082P03LogP4_exact : (q11EdgeS004G015082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G015082P03LogP4 := by
  have hBridge1 : q11EdgeS004G015082P03LogP4 = N3.frac (184121869419997296741566103575129113978502536797529614096764480089226875925733574896374370081) (141855236957954646996261453752489944602549037987557172957619831021187444427372667344503357784837921) := rfl
  have hBridge2 : q11EdgeS004G015082P03LogP3 = N3.frac (1580625673650119259945723833244349057996413966391353042549724034771961) (41103994627744272002058853916655137509730833599874600646415265855162428409) := rfl
  have hBridge3 : q11EdgeS004G015082P03LogY = N3.frac (-341301480339) (1857721775213) := rfl
  have hInt4 : (1857721775213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1857721775213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3451130194100540101195369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-341301480339 : Int) * (-341301480339 : Int) * (3451130194100540101195369 : Int) = (116486700481592803554921 : Int) * 1857721775213 * 1857721775213 := rfl
  have hBridge8 : (q11EdgeS004G015082P03LogY * q11EdgeS004G015082P03LogY) = N3.frac (116486700481592803554921) (3451130194100540101195369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P03LogY ^ 2) = (q11EdgeS004G015082P03LogY * q11EdgeS004G015082P03LogY) := pow_two q11EdgeS004G015082P03LogY
  have hBridge10 : (q11EdgeS004G015082P03LogY ^ 2) = N3.frac (116486700481592803554921) (3451130194100540101195369) := hBridge9.trans hBridge8
  have hInt11 : (41103994627744272002058853916655137509730833599874600646415265855162428409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3451130194100540101195369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (141855236957954646996261453752489944602549037987557172957619831021187444427372667344503357784837921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1580625673650119259945723833244349057996413966391353042549724034771961 : Int) * (116486700481592803554921 : Int) * (141855236957954646996261453752489944602549037987557172957619831021187444427372667344503357784837921 : Int) = (184121869419997296741566103575129113978502536797529614096764480089226875925733574896374370081 : Int) * 41103994627744272002058853916655137509730833599874600646415265855162428409 * 3451130194100540101195369 := rfl
  have hBridge15 : (q11EdgeS004G015082P03LogP3 * (q11EdgeS004G015082P03LogY ^ 2)) = N3.frac (184121869419997296741566103575129113978502536797529614096764480089226875925733574896374370081) (141855236957954646996261453752489944602549037987557172957619831021187444427372667344503357784837921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (141855236957954646996261453752489944602549037987557172957619831021187444427372667344503357784837921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (141855236957954646996261453752489944602549037987557172957619831021187444427372667344503357784837921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (184121869419997296741566103575129113978502536797529614096764480089226875925733574896374370081 : Int) * 141855236957954646996261453752489944602549037987557172957619831021187444427372667344503357784837921 = (184121869419997296741566103575129113978502536797529614096764480089226875925733574896374370081 : Int) * 141855236957954646996261453752489944602549037987557172957619831021187444427372667344503357784837921 := rfl
  have hBridge19 : (q11EdgeS004G015082P03LogP3 * (q11EdgeS004G015082P03LogY ^ 2)) = q11EdgeS004G015082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P03LogY ^ 2) 3 q11EdgeS004G015082P03LogP3 q11EdgeS004G015082P03LogP4 q11EdgeS004G015082P03LogP3_exact hBridge19
theorem q11EdgeS004G015082P03LogP5_exact : (q11EdgeS004G015082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G015082P03LogP5 := by
  have hBridge1 : q11EdgeS004G015082P03LogP5 = N3.frac (21447749055238166396095362527932898896940986303000534395403111513400794509097252554482611716453791239739088862718601) (489560891456884130610255116915214765110939086354506449019099319125422467051033199932371642955426244592241691353036020787849) := rfl
  have hBridge2 : q11EdgeS004G015082P03LogP4 = N3.frac (184121869419997296741566103575129113978502536797529614096764480089226875925733574896374370081) (141855236957954646996261453752489944602549037987557172957619831021187444427372667344503357784837921) := rfl
  have hBridge3 : q11EdgeS004G015082P03LogY = N3.frac (-341301480339) (1857721775213) := rfl
  have hInt4 : (1857721775213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1857721775213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3451130194100540101195369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-341301480339 : Int) * (-341301480339 : Int) * (3451130194100540101195369 : Int) = (116486700481592803554921 : Int) * 1857721775213 * 1857721775213 := rfl
  have hBridge8 : (q11EdgeS004G015082P03LogY * q11EdgeS004G015082P03LogY) = N3.frac (116486700481592803554921) (3451130194100540101195369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P03LogY ^ 2) = (q11EdgeS004G015082P03LogY * q11EdgeS004G015082P03LogY) := pow_two q11EdgeS004G015082P03LogY
  have hBridge10 : (q11EdgeS004G015082P03LogY ^ 2) = N3.frac (116486700481592803554921) (3451130194100540101195369) := hBridge9.trans hBridge8
  have hInt11 : (141855236957954646996261453752489944602549037987557172957619831021187444427372667344503357784837921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3451130194100540101195369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (489560891456884130610255116915214765110939086354506449019099319125422467051033199932371642955426244592241691353036020787849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (184121869419997296741566103575129113978502536797529614096764480089226875925733574896374370081 : Int) * (116486700481592803554921 : Int) * (489560891456884130610255116915214765110939086354506449019099319125422467051033199932371642955426244592241691353036020787849 : Int) = (21447749055238166396095362527932898896940986303000534395403111513400794509097252554482611716453791239739088862718601 : Int) * 141855236957954646996261453752489944602549037987557172957619831021187444427372667344503357784837921 * 3451130194100540101195369 := rfl
  have hBridge15 : (q11EdgeS004G015082P03LogP4 * (q11EdgeS004G015082P03LogY ^ 2)) = N3.frac (21447749055238166396095362527932898896940986303000534395403111513400794509097252554482611716453791239739088862718601) (489560891456884130610255116915214765110939086354506449019099319125422467051033199932371642955426244592241691353036020787849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (489560891456884130610255116915214765110939086354506449019099319125422467051033199932371642955426244592241691353036020787849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (489560891456884130610255116915214765110939086354506449019099319125422467051033199932371642955426244592241691353036020787849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21447749055238166396095362527932898896940986303000534395403111513400794509097252554482611716453791239739088862718601 : Int) * 489560891456884130610255116915214765110939086354506449019099319125422467051033199932371642955426244592241691353036020787849 = (21447749055238166396095362527932898896940986303000534395403111513400794509097252554482611716453791239739088862718601 : Int) * 489560891456884130610255116915214765110939086354506449019099319125422467051033199932371642955426244592241691353036020787849 := rfl
  have hBridge19 : (q11EdgeS004G015082P03LogP4 * (q11EdgeS004G015082P03LogY ^ 2)) = q11EdgeS004G015082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P03LogY ^ 2) 4 q11EdgeS004G015082P03LogP4 q11EdgeS004G015082P03LogP5 q11EdgeS004G015082P03LogP4_exact hBridge19
theorem q11EdgeS004G015082P03LogP6_exact : (q11EdgeS004G015082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G015082P03LogP6 := by
  have hBridge1 : q11EdgeS004G015082P03LogP6 = N3.frac (2498377520201893314986598406940353643754300834238202257993027360155518665634609663329286793325985520079783242053889941716688186617271785521) (1689538374357629973876861269468990050672597073470364279569424201470112315958104436566241247073706052242176527816004678355344087397305732378050271281) := rfl
  have hBridge2 : q11EdgeS004G015082P03LogP5 = N3.frac (21447749055238166396095362527932898896940986303000534395403111513400794509097252554482611716453791239739088862718601) (489560891456884130610255116915214765110939086354506449019099319125422467051033199932371642955426244592241691353036020787849) := rfl
  have hBridge3 : q11EdgeS004G015082P03LogY = N3.frac (-341301480339) (1857721775213) := rfl
  have hInt4 : (1857721775213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1857721775213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3451130194100540101195369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-341301480339 : Int) * (-341301480339 : Int) * (3451130194100540101195369 : Int) = (116486700481592803554921 : Int) * 1857721775213 * 1857721775213 := rfl
  have hBridge8 : (q11EdgeS004G015082P03LogY * q11EdgeS004G015082P03LogY) = N3.frac (116486700481592803554921) (3451130194100540101195369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P03LogY ^ 2) = (q11EdgeS004G015082P03LogY * q11EdgeS004G015082P03LogY) := pow_two q11EdgeS004G015082P03LogY
  have hBridge10 : (q11EdgeS004G015082P03LogY ^ 2) = N3.frac (116486700481592803554921) (3451130194100540101195369) := hBridge9.trans hBridge8
  have hInt11 : (489560891456884130610255116915214765110939086354506449019099319125422467051033199932371642955426244592241691353036020787849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3451130194100540101195369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1689538374357629973876861269468990050672597073470364279569424201470112315958104436566241247073706052242176527816004678355344087397305732378050271281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21447749055238166396095362527932898896940986303000534395403111513400794509097252554482611716453791239739088862718601 : Int) * (116486700481592803554921 : Int) * (1689538374357629973876861269468990050672597073470364279569424201470112315958104436566241247073706052242176527816004678355344087397305732378050271281 : Int) = (2498377520201893314986598406940353643754300834238202257993027360155518665634609663329286793325985520079783242053889941716688186617271785521 : Int) * 489560891456884130610255116915214765110939086354506449019099319125422467051033199932371642955426244592241691353036020787849 * 3451130194100540101195369 := rfl
  have hBridge15 : (q11EdgeS004G015082P03LogP5 * (q11EdgeS004G015082P03LogY ^ 2)) = N3.frac (2498377520201893314986598406940353643754300834238202257993027360155518665634609663329286793325985520079783242053889941716688186617271785521) (1689538374357629973876861269468990050672597073470364279569424201470112315958104436566241247073706052242176527816004678355344087397305732378050271281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1689538374357629973876861269468990050672597073470364279569424201470112315958104436566241247073706052242176527816004678355344087397305732378050271281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1689538374357629973876861269468990050672597073470364279569424201470112315958104436566241247073706052242176527816004678355344087397305732378050271281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2498377520201893314986598406940353643754300834238202257993027360155518665634609663329286793325985520079783242053889941716688186617271785521 : Int) * 1689538374357629973876861269468990050672597073470364279569424201470112315958104436566241247073706052242176527816004678355344087397305732378050271281 = (2498377520201893314986598406940353643754300834238202257993027360155518665634609663329286793325985520079783242053889941716688186617271785521 : Int) * 1689538374357629973876861269468990050672597073470364279569424201470112315958104436566241247073706052242176527816004678355344087397305732378050271281 := rfl
  have hBridge19 : (q11EdgeS004G015082P03LogP5 * (q11EdgeS004G015082P03LogY ^ 2)) = q11EdgeS004G015082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P03LogY ^ 2) 5 q11EdgeS004G015082P03LogP5 q11EdgeS004G015082P03LogP6 q11EdgeS004G015082P03LogP5_exact hBridge19
def q11EdgeS004G015082P03LogPositive : QI := ⟨((557800699527 : Rat) / 549755813888), ((1115601400293 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G015082P03LogPositive_exact : logPos q11EdgeS004G015082P03LogArgument q11EdgeS004G015082P03LogK = q11EdgeS004G015082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G015082P03LogArgument q11EdgeS004G015082P03LogK q11EdgeS004G015082P03LogDown q11EdgeS004G015082P03LogUp q11EdgeS004G015082P03LogY q11EdgeS004G015082P03LogH0 q11EdgeS004G015082P03LogP6 q11EdgeS004G015082P03LogPositive
    q11EdgeS004G015082P03LogDown_exact q11EdgeS004G015082P03LogUp_exact q11EdgeS004G015082P03LogY_exact q11EdgeS004G015082P03LogH0_exact q11EdgeS004G015082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082P03LogDown = N3.frac (758210147437) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G015082P03LogUp = N3.frac (379105073719) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G015082P03LogY = N3.frac (-341301480339) (1857721775213) := rfl
  have hBridge7 : q11EdgeS004G015082P03LogH0 = N3.frac (190645564916512960235127113775678102548559463739958480684230521158294037850714751587142548029213619552837066291701444656797548) (188480943210900390284948220012357684567711548246484982872353237863287649814647781973963082537839104168013051170918868003321865) := rfl
  have hBridge8 : q11EdgeS004G015082P03LogP6 = N3.frac (2498377520201893314986598406940353643754300834238202257993027360155518665634609663329286793325985520079783242053889941716688186617271785521) (1689538374357629973876861269468990050672597073470364279569424201470112315958104436566241247073706052242176527816004678355344087397305732378050271281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (758210147437 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 758210147436 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G015082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1857721775213 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1857721775212 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-341301480339 : Int) * 1 < (0 : Int) * 1857721775213 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 341301480338 rfl
  have hBridge16 : q11EdgeS004G015082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G015082P03LogY) = N3.frac (341301480339) (1857721775213) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-341301480339) (1857721775213))
  have hInt18 : (1857721775213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (188480943210900390284948220012357684567711548246484982872353237863287649814647781973963082537839104168013051170918868003321865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (350145152415574513292268546195141610572651391909380779668973956822195179814126167939003679037120101839970832832192007747527519828817932245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-341301480339 : Int) * (190645564916512960235127113775678102548559463739958480684230521158294037850714751587142548029213619552837066291701444656797548 : Int) * (350145152415574513292268546195141610572651391909380779668973956822195179814126167939003679037120101839970832832192007747527519828817932245 : Int) = (-65067613526070796274127925439475415973369993606415822803925214484451216066286642605916401401383015371443645952627580252389884931425408772 : Int) * 1857721775213 * 188480943210900390284948220012357684567711548246484982872353237863287649814647781973963082537839104168013051170918868003321865 := rfl
  have hBridge22 : (q11EdgeS004G015082P03LogY * q11EdgeS004G015082P03LogH0) = N3.frac (-65067613526070796274127925439475415973369993606415822803925214484451216066286642605916401401383015371443645952627580252389884931425408772) (350145152415574513292268546195141610572651391909380779668973956822195179814126167939003679037120101839970832832192007747527519828817932245) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (350145152415574513292268546195141610572651391909380779668973956822195179814126167939003679037120101839970832832192007747527519828817932245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (350145152415574513292268546195141610572651391909380779668973956822195179814126167939003679037120101839970832832192007747527519828817932245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-65067613526070796274127925439475415973369993606415822803925214484451216066286642605916401401383015371443645952627580252389884931425408772 : Int) * (350145152415574513292268546195141610572651391909380779668973956822195179814126167939003679037120101839970832832192007747527519828817932245 : Int) = (-130135227052141592548255850878950831946739987212831645607850428968902432132573285211832802802766030742887291905255160504779769862850817544 : Int) * 1 * 350145152415574513292268546195141610572651391909380779668973956822195179814126167939003679037120101839970832832192007747527519828817932245 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G015082P03LogY * q11EdgeS004G015082P03LogH0)) = N3.frac (-130135227052141592548255850878950831946739987212831645607850428968902432132573285211832802802766030742887291905255160504779769862850817544) (350145152415574513292268546195141610572651391909380779668973956822195179814126167939003679037120101839970832832192007747527519828817932245) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1857721775213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1689538374357629973876861269468990050672597073470364279569424201470112315958104436566241247073706052242176527816004678355344087397305732378050271281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3138692228102142513601901533382456954789731859980433715987494554831302015964184522832288839580588148826278298245268684907402895265166225986652641999895551557853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (341301480339 : Int) * (2498377520201893314986598406940353643754300834238202257993027360155518665634609663329286793325985520079783242053889941716688186617271785521 : Int) * (3138692228102142513601901533382456954789731859980433715987494554831302015964184522832288839580588148826278298245268684907402895265166225986652641999895551557853 : Int) = (852699946090586066555474050234841830289515516323441085999112633161207825841438244966719985775241203399308829899237395921288109032948349223815006371619 : Int) * 1857721775213 * 1689538374357629973876861269468990050672597073470364279569424201470112315958104436566241247073706052242176527816004678355344087397305732378050271281 := rfl
  have hBridge32 : ((-q11EdgeS004G015082P03LogY) * q11EdgeS004G015082P03LogP6) = N3.frac (852699946090586066555474050234841830289515516323441085999112633161207825841438244966719985775241203399308829899237395921288109032948349223815006371619) (3138692228102142513601901533382456954789731859980433715987494554831302015964184522832288839580588148826278298245268684907402895265166225986652641999895551557853) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1857721775213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1857721775213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3451130194100540101195369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-341301480339 : Int) * (-341301480339 : Int) * (3451130194100540101195369 : Int) = (116486700481592803554921 : Int) * 1857721775213 * 1857721775213 := rfl
  have hBridge37 : (q11EdgeS004G015082P03LogY * q11EdgeS004G015082P03LogY) = N3.frac (116486700481592803554921) (3451130194100540101195369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G015082P03LogY ^ 2) = (q11EdgeS004G015082P03LogY * q11EdgeS004G015082P03LogY) := pow_two q11EdgeS004G015082P03LogY
  have hBridge39 : (q11EdgeS004G015082P03LogY ^ 2) = N3.frac (116486700481592803554921) (3451130194100540101195369) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3451130194100540101195369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3451130194100540101195369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3451130194100540101195369 - (116486700481592803554921 : Int) * 1) * (3451130194100540101195369 : Int) = (3334643493618947297640448 : Int) * 1 * 3451130194100540101195369 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G015082P03LogY ^ 2)) = N3.frac (3334643493618947297640448) (3451130194100540101195369) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3138692228102142513601901533382456954789731859980433715987494554831302015964184522832288839580588148826278298245268684907402895265166225986652641999895551557853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3451130194100540101195369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3032751309934571892146046605342308918088938462487700566067644260439062860413164218831344030619753031369964007646337683338773944315956144030008827720775789182976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3334643493618947297640448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (852699946090586066555474050234841830289515516323441085999112633161207825841438244966719985775241203399308829899237395921288109032948349223815006371619 : Int) * 3451130194100540101195369 * (3032751309934571892146046605342308918088938462487700566067644260439062860413164218831344030619753031369964007646337683338773944315956144030008827720775789182976 : Int) = (852699946090586066555474050234841830289515516323441085999112633161207825841438244966719985775241203399308829899237395921288109032948349223815006371619 : Int) * 3138692228102142513601901533382456954789731859980433715987494554831302015964184522832288839580588148826278298245268684907402895265166225986652641999895551557853 * (3334643493618947297640448 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G015082P03LogY) * q11EdgeS004G015082P03LogP6) / ((1 : Rat) - (q11EdgeS004G015082P03LogY ^ 2))) = N3.frac (852699946090586066555474050234841830289515516323441085999112633161207825841438244966719985775241203399308829899237395921288109032948349223815006371619) (3032751309934571892146046605342308918088938462487700566067644260439062860413164218831344030619753031369964007646337683338773944315956144030008827720775789182976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3032751309934571892146046605342308918088938462487700566067644260439062860413164218831344030619753031369964007646337683338773944315956144030008827720775789182976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1516375654967285946073023302671154459044469231243850283033822130219531430206582109415672015309876515684982003823168841669386972157978072015004413860387894591488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (852699946090586066555474050234841830289515516323441085999112633161207825841438244966719985775241203399308829899237395921288109032948349223815006371619 : Int) * (1516375654967285946073023302671154459044469231243850283033822130219531430206582109415672015309876515684982003823168841669386972157978072015004413860387894591488 : Int) = (852699946090586066555474050234841830289515516323441085999112633161207825841438244966719985775241203399308829899237395921288109032948349223815006371619 : Int) * 1 * 3032751309934571892146046605342308918088938462487700566067644260439062860413164218831344030619753031369964007646337683338773944315956144030008827720775789182976 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G015082P03LogY) * q11EdgeS004G015082P03LogP6) / ((1 : Rat) - (q11EdgeS004G015082P03LogY ^ 2)))) = N3.frac (852699946090586066555474050234841830289515516323441085999112633161207825841438244966719985775241203399308829899237395921288109032948349223815006371619) (1516375654967285946073023302671154459044469231243850283033822130219531430206582109415672015309876515684982003823168841669386972157978072015004413860387894591488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G015082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G015082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G015082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G015082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((379105073719 : Int) * 1099511627776 - (758210147437 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G015082P03LogUp - q11EdgeS004G015082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (758210147437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (758210147437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (758210147437 : Int) = (1 : Int) * 1099511627776 * (758210147437 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G015082P03LogUp - q11EdgeS004G015082P03LogDown) / q11EdgeS004G015082P03LogDown) = N3.frac (1) (758210147437) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (350145152415574513292268546195141610572651391909380779668973956822195179814126167939003679037120101839970832832192007747527519828817932245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1516375654967285946073023302671154459044469231243850283033822130219531430206582109415672015309876515684982003823168841669386972157978072015004413860387894591488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (583804627162405089238113971528394466732120654028882358968021520134519600629534112125033725894302458538718071471920004042713984280821557725776699336249339417722880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-130135227052141592548255850878950831946739987212831645607850428968902432132573285211832802802766030742887291905255160504779769862850817544 : Int) * 1516375654967285946073023302671154459044469231243850283033822130219531430206582109415672015309876515684982003823168841669386972157978072015004413860387894591488 - (852699946090586066555474050234841830289515516323441085999112633161207825841438244966719985775241203399308829899237395921288109032948349223815006371619 : Int) * 350145152415574513292268546195141610572651391909380779668973956822195179814126167939003679037120101839970832832192007747527519828817932245) * (583804627162405089238113971528394466732120654028882358968021520134519600629534112125033725894302458538718071471920004042713984280821557725776699336249339417722880 : Int) = (-216977294418313669453599547772247510364634142529078733082786270496625234476869446866318318242643288471598372171436691330987795923228138140029419188279806934283171 : Int) * 350145152415574513292268546195141610572651391909380779668973956822195179814126167939003679037120101839970832832192007747527519828817932245 * 1516375654967285946073023302671154459044469231243850283033822130219531430206582109415672015309876515684982003823168841669386972157978072015004413860387894591488 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G015082P03LogY * q11EdgeS004G015082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G015082P03LogY) * q11EdgeS004G015082P03LogP6) / ((1 : Rat) - (q11EdgeS004G015082P03LogY ^ 2))))) = N3.frac (-216977294418313669453599547772247510364634142529078733082786270496625234476869446866318318242643288471598372171436691330987795923228138140029419188279806934283171) (583804627162405089238113971528394466732120654028882358968021520134519600629534112125033725894302458538718071471920004042713984280821557725776699336249339417722880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G015082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (583804627162405089238113971528394466732120654028882358968021520134519600629534112125033725894302458538718071471920004042713984280821557725776699336249339417722880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (55675947872391232417880437043036886857235017207039104363252784741832695067361270153525707806997533658859069010917663959761999538499980709626836713433202688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-216977294418313669453599547772247510364634142529078733082786270496625234476869446866318318242643288471598372171436691330987795923228138140029419188279806934283171 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 583804627162405089238113971528394466732120654028882358968021520134519600629534112125033725894302458538718071471920004042713984280821557725776699336249339417722880) * (55675947872391232417880437043036886857235017207039104363252784741832695067361270153525707806997533658859069010917663959761999538499980709626836713433202688000000000000000000000 : Int) = (56490685292494643686633398895399929797674893106629198379863287307602794550455349795773987157748310852971214514527847009120114723200053131746697277109748587341496596908014803917 : Int) * 583804627162405089238113971528394466732120654028882358968021520134519600629534112125033725894302458538718071471920004042713984280821557725776699336249339417722880 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G015082P03LogY * q11EdgeS004G015082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G015082P03LogY) * q11EdgeS004G015082P03LogP6) / ((1 : Rat) - (q11EdgeS004G015082P03LogY ^ 2))))) + ((q11EdgeS004G015082P03LogK : Rat) * L2.lo)) = N3.frac (56490685292494643686633398895399929797674893106629198379863287307602794550455349795773987157748310852971214514527847009120114723200053131746697277109748587341496596908014803917) (55675947872391232417880437043036886857235017207039104363252784741832695067361270153525707806997533658859069010917663959761999538499980709626836713433202688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (350145152415574513292268546195141610572651391909380779668973956822195179814126167939003679037120101839970832832192007747527519828817932245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1516375654967285946073023302671154459044469231243850283033822130219531430206582109415672015309876515684982003823168841669386972157978072015004413860387894591488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (583804627162405089238113971528394466732120654028882358968021520134519600629534112125033725894302458538718071471920004042713984280821557725776699336249339417722880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-130135227052141592548255850878950831946739987212831645607850428968902432132573285211832802802766030742887291905255160504779769862850817544 : Int) * 1516375654967285946073023302671154459044469231243850283033822130219531430206582109415672015309876515684982003823168841669386972157978072015004413860387894591488 + (852699946090586066555474050234841830289515516323441085999112633161207825841438244966719985775241203399308829899237395921288109032948349223815006371619 : Int) * 350145152415574513292268546195141610572651391909380779668973956822195179814126167939003679037120101839970832832192007747527519828817932245) * (583804627162405089238113971528394466732120654028882358968021520134519600629534112125033725894302458538718071471920004042713984280821557725776699336249339417722880 : Int) = (-216977293761734710963848276524532491683805933206151785513736634277308506942739420968410869618268899424662645553968892308575001063836294184659190285942252028136541 : Int) * 350145152415574513292268546195141610572651391909380779668973956822195179814126167939003679037120101839970832832192007747527519828817932245 * 1516375654967285946073023302671154459044469231243850283033822130219531430206582109415672015309876515684982003823168841669386972157978072015004413860387894591488 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G015082P03LogY * q11EdgeS004G015082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G015082P03LogY) * q11EdgeS004G015082P03LogP6) / ((1 : Rat) - (q11EdgeS004G015082P03LogY ^ 2))))) = N3.frac (-216977293761734710963848276524532491683805933206151785513736634277308506942739420968410869618268899424662645553968892308575001063836294184659190285942252028136541) (583804627162405089238113971528394466732120654028882358968021520134519600629534112125033725894302458538718071471920004042713984280821557725776699336249339417722880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (583804627162405089238113971528394466732120654028882358968021520134519600629534112125033725894302458538718071471920004042713984280821557725776699336249339417722880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (758210147437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (583804627162405089238113971528394466732120654028882358968021520134519600629534112125033725894302458538718071471920004042713984280821557725776699336249339417722880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-216977293761734710963848276524532491683805933206151785513736634277308506942739420968410869618268899424662645553968892308575001063836294184659190285942252028136541 : Int) * 758210147437 + (1 : Int) * 583804627162405089238113971528394466732120654028882358968021520134519600629534112125033725894302458538718071471920004042713984280821557725776699336249339417722880) * (583804627162405089238113971528394466732120654028882358968021520134519600629534112125033725894302458538718071471920004042713984280821557725776699336249339417722880 : Int) = (-216977293760964733630867628621484089407680442798984653066883683521832423819320774243684847858209597268227132410966337862439629426450971011526510842828975172062301 : Int) * 583804627162405089238113971528394466732120654028882358968021520134519600629534112125033725894302458538718071471920004042713984280821557725776699336249339417722880 * 758210147437 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G015082P03LogY * q11EdgeS004G015082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G015082P03LogY) * q11EdgeS004G015082P03LogP6) / ((1 : Rat) - (q11EdgeS004G015082P03LogY ^ 2))))) + ((q11EdgeS004G015082P03LogUp - q11EdgeS004G015082P03LogDown) / q11EdgeS004G015082P03LogDown)) = N3.frac (-216977293760964733630867628621484089407680442798984653066883683521832423819320774243684847858209597268227132410966337862439629426450971011526510842828975172062301) (583804627162405089238113971528394466732120654028882358968021520134519600629534112125033725894302458538718071471920004042713984280821557725776699336249339417722880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G015082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (583804627162405089238113971528394466732120654028882358968021520134519600629534112125033725894302458538718071471920004042713984280821557725776699336249339417722880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (55675947872391232417880437043036886857235017207039104363252784741832695067361270153525707806997533658859069010917663959761999538499980709626836713433202688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-216977293760964733630867628621484089407680442798984653066883683521832423819320774243684847858209597268227132410966337862439629426450971011526510842828975172062301 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 583804627162405089238113971528394466732120654028882358968021520134519600629534112125033725894302458538718071471920004042713984280821557725776699336249339417722880) * (55675947872391232417880437043036886857235017207039104363252784741832695067361270153525707806997533658859069010917663959761999538499980709626836713433202688000000000000000000000 : Int) = (56490685355184323387856727333690357113904706460468201842594346218244519649588337358230357471935623878218913032542655509946530990568465830167063212818030569541396594492596053043 : Int) * 583804627162405089238113971528394466732120654028882358968021520134519600629534112125033725894302458538718071471920004042713984280821557725776699336249339417722880 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G015082P03LogY * q11EdgeS004G015082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G015082P03LogY) * q11EdgeS004G015082P03LogP6) / ((1 : Rat) - (q11EdgeS004G015082P03LogY ^ 2))))) + ((q11EdgeS004G015082P03LogUp - q11EdgeS004G015082P03LogDown) / q11EdgeS004G015082P03LogDown)) + ((q11EdgeS004G015082P03LogK : Rat) * L2.hi)) = N3.frac (56490685355184323387856727333690357113904706460468201842594346218244519649588337358230357471935623878218913032542655509946530990568465830167063212818030569541396594492596053043) (55675947872391232417880437043036886857235017207039104363252784741832695067361270153525707806997533658859069010917663959761999538499980709626836713433202688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (55675947872391232417880437043036886857235017207039104363252784741832695067361270153525707806997533658859069010917663959761999538499980709626836713433202688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1115601399054 : Int) * 55675947872391232417880437043036886857235017207039104363252784741832695067361270153525707806997533658859069010917663959761999538499980709626836713433202688000000000000000000000 ≤ (56490685292494643686633398895399929797674893106629198379863287307602794550455349795773987157748310852971214514527847009120114723200053131746697277109748587341496596908014803917 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35294809820715342339779383497557701464083042561582523674650239470066060631192785371506195914194126944508751166430210794473274364786941496354419557211974506295885595486130798592 rfl
  have hInt115 : (56490685292494643686633398895399929797674893106629198379863287307602794550455349795773987157748310852971214514527847009120114723200053131746697277109748587341496596908014803917 : Int) * 1099511627776 < ((1115601399054 : Int)+1) * 55675947872391232417880437043036886857235017207039104363252784741832695067361270153525707806997533658859069010917663959761999538499980709626836713433202688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20381138051675890078101053545479185393151974645456580688602545271766634436168484782019511892803406714350317844487453165288725173713039213272417156221228181704114404513869201407 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G015082P03LogY * q11EdgeS004G015082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G015082P03LogY) * q11EdgeS004G015082P03LogP6) / ((1 : Rat) - (q11EdgeS004G015082P03LogY ^ 2))))) + ((q11EdgeS004G015082P03LogK : Rat) * L2.lo))) = N3.frac (1115601399054) 1099511627776 := root129_rdn_cert (1115601399054 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (55675947872391232417880437043036886857235017207039104363252784741832695067361270153525707806997533658859069010917663959761999538499980709626836713433202688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1115601400293 : Int)-1) * 55675947872391232417880437043036886857235017207039104363252784741832695067361270153525707806997533658859069010917663959761999538499980709626836713433202688000000000000000000000 < (56490685355184323387856727333690357113904706460468201842594346218244519649588337358230357471935623878218913032542655509946530990568465830167063212818030569541396594492596053043 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36503116848496798693178029324348956187316296192298455319535221573615688332306524439417021808991440417146270466937419963927323627335956858525054059930950530937283061341768122367 rfl
  have hInt119 : (56490685355184323387856727333690357113904706460468201842594346218244519649588337358230357471935623878218913032542655509946530990568465830167063212818030569541396594492596053043 : Int) * 1099511627776 ≤ (1115601400293 : Int) * 55675947872391232417880437043036886857235017207039104363252784741832695067361270153525707806997533658859069010917663959761999538499980709626836713433202688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19172831023894433724702407718687930669918721014740649043717563168217006735054745714108685998006093241712798543980243995834675911164023851101782653502252157062716938658231877632 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G015082P03LogY * q11EdgeS004G015082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G015082P03LogY) * q11EdgeS004G015082P03LogP6) / ((1 : Rat) - (q11EdgeS004G015082P03LogY ^ 2))))) + ((q11EdgeS004G015082P03LogUp - q11EdgeS004G015082P03LogDown) / q11EdgeS004G015082P03LogDown)) + ((q11EdgeS004G015082P03LogK : Rat) * L2.hi))) = N3.frac (1115601400293) 1099511627776 := root129_rup_cert (1115601400293 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G015082P03LogPositive.lo = N3.frac (557800699527) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G015082P03LogPositive.hi = N3.frac (1115601400293) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1115601399054 : Int) * 549755813888 = (557800699527 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G015082P03LogY * q11EdgeS004G015082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G015082P03LogY) * q11EdgeS004G015082P03LogP6) / ((1 : Rat) - (q11EdgeS004G015082P03LogY ^ 2))))) + ((q11EdgeS004G015082P03LogK : Rat) * L2.lo))) = q11EdgeS004G015082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1115601400293 : Int) * 1099511627776 = (1115601400293 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G015082P03LogY * q11EdgeS004G015082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G015082P03LogY) * q11EdgeS004G015082P03LogP6) / ((1 : Rat) - (q11EdgeS004G015082P03LogY ^ 2))))) + ((q11EdgeS004G015082P03LogUp - q11EdgeS004G015082P03LogDown) / q11EdgeS004G015082P03LogDown)) + ((q11EdgeS004G015082P03LogK : Rat) * L2.hi))) = q11EdgeS004G015082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G015082P03LogValue : QI := ⟨((557800699527 : Rat) / 549755813888), ((1115601400293 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G015082P03LogValue_exact : logI q11EdgeS004G015082P03LogArgument = q11EdgeS004G015082P03LogValue := by
  refine q11LogI082_exact q11EdgeS004G015082P03LogArgument q11EdgeS004G015082P03LogK q11EdgeS004G015082P03LogPositive q11EdgeS004G015082P03LogValue q11EdgeS004G015082P03LogK_exact q11EdgeS004G015082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082P03LogArgument = N3.frac (5207263142668371144611009353687949361) (1887816456163857777956351666251562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1887816456163857777956351666251562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1887816456163857777956351666251562499 rfl
  have hInt7 : (0 : Int) * 1887816456163857777956351666251562500 < (5207263142668371144611009353687949361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5207263142668371144611009353687949360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G015082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G015082P03LogPositive.lo = N3.frac (557800699527) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G015082P03LogPositive.hi = N3.frac (1115601400293) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G015082P03LogValue.lo = N3.frac (557800699527) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G015082P03LogValue.hi = N3.frac (1115601400293) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (557800699527 : Int) * 549755813888 = (557800699527 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G015082P03LogPositive.lo = q11EdgeS004G015082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1115601400293 : Int) * 1099511627776 = (1115601400293 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G015082P03LogPositive.hi = q11EdgeS004G015082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G015082P03AtanMagnitude : Rat := ((685247202196536077 : Rat) / 330183381640625000)
def q11EdgeS004G015082P03AtanReduced : Rat := ((330183381640625000 : Rat) / 685247202196536077)
def q11EdgeS004G015082P03AtanRatio : Rat := ((-24880438915286077 : Rat) / 1700677786033697154)
def q11EdgeS004G015082P03AtanDown : Rat := ((-16085546667 : Rat) / 1099511627776)
def q11EdgeS004G015082P03AtanUp : Rat := ((-8042773333 : Rat) / 549755813888)
def q11EdgeS004G015082P03AtanIndex : Nat := 2
theorem q11EdgeS004G015082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G015082P03AtanArgument = q11EdgeS004G015082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS004G015082P03AtanArgument = N3.frac (685247202196536077) (330183381640625000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (330183381640625000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 330183381640624999 rfl
  have hInt5 : (0 : Int) * 330183381640625000 ≤ (685247202196536077 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 685247202196536077 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G015082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G015082P03AtanMagnitude = N3.frac (685247202196536077) (330183381640625000) := rfl
  have hInt8 : (330183381640625000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (330183381640625000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (685247202196536077 : Int) * 330183381640625000 = (685247202196536077 : Int) * 330183381640625000 := rfl
  have hBridge11 : q11EdgeS004G015082P03AtanArgument = q11EdgeS004G015082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G015082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS004G015082P03AtanMagnitude = q11EdgeS004G015082P03AtanReduced := by
  have hBridge1 : q11EdgeS004G015082P03AtanMagnitude = N3.frac (685247202196536077) (330183381640625000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (330183381640625000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 330183381640624999 rfl
  have hInt5 : (1 : Int) * 330183381640625000 < (685247202196536077 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 355063820555911076 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G015082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (330183381640625000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (685247202196536077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (685247202196536077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 330183381640625000 * (685247202196536077 : Int) = (330183381640625000 : Int) * 1 * (685247202196536077 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G015082P03AtanMagnitude) = N3.frac (330183381640625000) (685247202196536077) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G015082P03AtanReduced = N3.frac (330183381640625000) (685247202196536077) := rfl
  have hInt14 : (685247202196536077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (685247202196536077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (330183381640625000 : Int) * 685247202196536077 = (330183381640625000 : Int) * 685247202196536077 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G015082P03AtanMagnitude) = q11EdgeS004G015082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G015082P03AtanIndex_exact : atIdx q11EdgeS004G015082P03AtanReduced = q11EdgeS004G015082P03AtanIndex := by
  have hBridge1 : q11EdgeS004G015082P03AtanReduced = N3.frac (330183381640625000) (685247202196536077) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (685247202196536077 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 685247202196536076 rfl
  have hInt12 : (1 : Int) * 685247202196536077 ≤ (330183381640625000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1956219850928463923 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G015082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (685247202196536077 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 685247202196536076 rfl
  have hInt24 : (3 : Int) * 685247202196536077 ≤ (330183381640625000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 585725446535391769 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G015082P03AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (685247202196536077 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 685247202196536076 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (330183381640625000 : Int) * 8 < (5 : Int) * 685247202196536077 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 784768957857680384 rfl
  have hBridge37 : q11EdgeS004G015082P03AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G015082P03AtanIndex]
theorem q11EdgeS004G015082P03AtanRatio_exact : (q11EdgeS004G015082P03AtanReduced - (q11EdgeS004G015082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS004G015082P03AtanReduced * ((q11EdgeS004G015082P03AtanIndex : Rat) / 4)) = q11EdgeS004G015082P03AtanRatio := by
  have hBridge1 : q11EdgeS004G015082P03AtanReduced = N3.frac (330183381640625000) (685247202196536077) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G015082P03AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G015082P03AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G015082P03AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G015082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (685247202196536077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1370494404393072154 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((330183381640625000 : Int) * 2 - (1 : Int) * 685247202196536077) * (1370494404393072154 : Int) = (-24880438915286077 : Int) * 685247202196536077 * 2 := rfl
  have hBridge16 : (q11EdgeS004G015082P03AtanReduced - ((q11EdgeS004G015082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-24880438915286077) (1370494404393072154) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (685247202196536077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (685247202196536077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (330183381640625000 : Int) * (1 : Int) * (685247202196536077 : Int) = (165091690820312500 : Int) * 685247202196536077 * 2 := rfl
  have hBridge22 : (q11EdgeS004G015082P03AtanReduced * ((q11EdgeS004G015082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (165091690820312500) (685247202196536077) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (685247202196536077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (685247202196536077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 685247202196536077 + (165091690820312500 : Int) * 1) * (685247202196536077 : Int) = (850338893016848577 : Int) * 1 * 685247202196536077 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G015082P03AtanReduced * ((q11EdgeS004G015082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (850338893016848577) (685247202196536077) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1370494404393072154 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (685247202196536077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1700677786033697154 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (850338893016848577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-24880438915286077 : Int) * 685247202196536077 * (1700677786033697154 : Int) = (-24880438915286077 : Int) * 1370494404393072154 * (850338893016848577 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G015082P03AtanReduced - ((q11EdgeS004G015082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G015082P03AtanReduced * ((q11EdgeS004G015082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-24880438915286077) (1700677786033697154) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G015082P03AtanRatio = N3.frac (-24880438915286077) (1700677786033697154) := rfl
  have hInt35 : (1700677786033697154 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1700677786033697154 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-24880438915286077 : Int) * 1700677786033697154 = (-24880438915286077 : Int) * 1700677786033697154 := rfl
  have hBridge38 : ((q11EdgeS004G015082P03AtanReduced - ((q11EdgeS004G015082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G015082P03AtanReduced * ((q11EdgeS004G015082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G015082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G015082P03AtanDown_exact : rdn q11EdgeS004G015082P03AtanRatio = q11EdgeS004G015082P03AtanDown := by
  have hBridge1 : q11EdgeS004G015082P03AtanRatio = N3.frac (-24880438915286077) (1700677786033697154) := rfl
  have hInt2 : 0 < (1700677786033697154 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-16085546667 : Int) * 1700677786033697154 ≤ (-24880438915286077 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1247746114232810966 rfl
  have hInt4 : (-24880438915286077 : Int) * 1099511627776 < ((-16085546667 : Int)+1) * 1700677786033697154 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 452931671800886187 rfl
  have hBridge5 : (rdn q11EdgeS004G015082P03AtanRatio) = N3.frac (-16085546667) 1099511627776 := root129_rdn_cert (-16085546667 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G015082P03AtanDown = N3.frac (-16085546667) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-16085546667 : Int) * 1099511627776 = (-16085546667 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G015082P03AtanRatio) = q11EdgeS004G015082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G015082P03AtanUp_exact : rup q11EdgeS004G015082P03AtanRatio = q11EdgeS004G015082P03AtanUp := by
  have hBridge1 : q11EdgeS004G015082P03AtanRatio = N3.frac (-24880438915286077) (1700677786033697154) := rfl
  have hInt2 : 0 < (1700677786033697154 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-16085546666 : Int)-1) * 1700677786033697154 < (-24880438915286077 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1247746114232810965 rfl
  have hInt4 : (-24880438915286077 : Int) * 1099511627776 ≤ (-16085546666 : Int) * 1700677786033697154 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 452931671800886188 rfl
  have hBridge5 : (rup q11EdgeS004G015082P03AtanRatio) = N3.frac (-16085546666) 1099511627776 := root129_rup_cert (-16085546666 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G015082P03AtanUp = N3.frac (-8042773333) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-16085546666 : Int) * 549755813888 = (-8042773333 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G015082P03AtanRatio) = q11EdgeS004G015082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G015082P03AtanH0 : Rat := ((994095285473007074385228388586485857371175049897951442037105899381742640586711026631119950208133604355878153559685289081877 : Rat) / (385 * 2 ^ 400))
def q11EdgeS004G015082P03AtanH1 : Rat := ((822249420431427161103854801219334024144789509706933266007610712177371976620867491955781323559952841 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS004G015082P03AtanH2 : Rat := ((136026428871483891638594237963826541488433138715003543427998578014698926757 : Rat) / (385 * 2 ^ 240))
def q11EdgeS004G015082P03AtanH3 : Rat := ((16073842273412935934788219777956264661806534552791 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G015082P03AtanH4 : Rat := ((13295855312456734808487935 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G015082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G015082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G015082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G015082P03AtanP1 : Rat := ((258744811576234808889 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G015082P03AtanP2 : Rat := ((66948877517621254767257404933342353414321 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G015082P03AtanP3 : Rat := ((17322674698537334376036418698523085738918308642041758070699369 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G015082P03AtanP4 : Rat := ((4482152200869452703929322647273057588700649531344914276040882442351283246287891041 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G015082P03AtanP5 : Rat := ((1159733626669972692431051364213424486195075195188688368690104048815906864887434080220748663685490263449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G015082P03AtanP6 : Rat := ((300075058711345528404552103662550342010182233120737455167157504107925873383860886393310172977393342809762329499804776998161 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G015082P03AtanH6_exact : hsum (-q11EdgeS004G015082P03AtanDown ^ 2) 6 0 = q11EdgeS004G015082P03AtanH6 := by
  have hBridge1 : q11EdgeS004G015082P03AtanDown = N3.frac (-16085546667) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-16085546667 : Int) * (-16085546667 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (258744811576234808889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G015082P03AtanDown * q11EdgeS004G015082P03AtanDown) = N3.frac (258744811576234808889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P03AtanDown ^ 2) = (q11EdgeS004G015082P03AtanDown * q11EdgeS004G015082P03AtanDown) := pow_two q11EdgeS004G015082P03AtanDown
  have hBridge8 : (q11EdgeS004G015082P03AtanDown ^ 2) = N3.frac (258744811576234808889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082P03AtanDown ^ 2)) = N3.frac (-258744811576234808889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (258744811576234808889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G015082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G015082P03AtanH5_exact : hsum (-q11EdgeS004G015082P03AtanDown ^ 2) 5 1 = q11EdgeS004G015082P03AtanH5 := by
  have hBridge1 : q11EdgeS004G015082P03AtanDown = N3.frac (-16085546667) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-16085546667 : Int) * (-16085546667 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (258744811576234808889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G015082P03AtanDown * q11EdgeS004G015082P03AtanDown) = N3.frac (258744811576234808889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P03AtanDown ^ 2) = (q11EdgeS004G015082P03AtanDown * q11EdgeS004G015082P03AtanDown) := pow_two q11EdgeS004G015082P03AtanDown
  have hBridge8 : (q11EdgeS004G015082P03AtanDown ^ 2) = N3.frac (258744811576234808889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082P03AtanDown ^ 2)) = N3.frac (-258744811576234808889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (258744811576234808889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-258744811576234808889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G015082P03AtanDown ^ 2)) * q11EdgeS004G015082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G015082P03AtanDown ^ 2)) * q11EdgeS004G015082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G015082P03AtanDown ^ 2)) * q11EdgeS004G015082P03AtanH6)) = q11EdgeS004G015082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082P03AtanDown ^ 2) 5 0 q11EdgeS004G015082P03AtanH6 q11EdgeS004G015082P03AtanH5 q11EdgeS004G015082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e745dc223a9f4710 : q11EdgeS004G015082P03AtanH4 = N3.frac (13295855312456734808487935) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G015082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P03AtanH4_exact : hsum (-q11EdgeS004G015082P03AtanDown ^ 2) 4 2 = q11EdgeS004G015082P03AtanH4 := by
  have hBridge1 : q11EdgeS004G015082P03AtanDown = N3.frac (-16085546667) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-16085546667 : Int) * (-16085546667 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (258744811576234808889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G015082P03AtanDown * q11EdgeS004G015082P03AtanDown) = N3.frac (258744811576234808889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P03AtanDown ^ 2) = (q11EdgeS004G015082P03AtanDown * q11EdgeS004G015082P03AtanDown) := pow_two q11EdgeS004G015082P03AtanDown
  have hBridge8 : (q11EdgeS004G015082P03AtanDown ^ 2) = N3.frac (258744811576234808889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082P03AtanDown ^ 2)) = N3.frac (-258744811576234808889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (258744811576234808889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082P03AtanH4 = N3.frac (13295855312456734808487935) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e745dc223a9f4710
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-258744811576234808889 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-258744811576234808889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G015082P03AtanDown ^ 2)) * q11EdgeS004G015082P03AtanH5) = N3.frac (-258744811576234808889) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-258744811576234808889 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13295855312456734808487935 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G015082P03AtanDown ^ 2)) * q11EdgeS004G015082P03AtanH5)) = N3.frac (13295855312456734808487935) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13295855312456734808487935 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13295855312456734808487935 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G015082P03AtanDown ^ 2)) * q11EdgeS004G015082P03AtanH5)) = q11EdgeS004G015082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082P03AtanDown ^ 2) 4 1 q11EdgeS004G015082P03AtanH5 q11EdgeS004G015082P03AtanH4 q11EdgeS004G015082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e73d03a488c4143c : q11EdgeS004G015082P03AtanH3 = N3.frac (16073842273412935934788219777956264661806534552791) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G015082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P03AtanH3_exact : hsum (-q11EdgeS004G015082P03AtanDown ^ 2) 3 3 = q11EdgeS004G015082P03AtanH3 := by
  have hBridge1 : q11EdgeS004G015082P03AtanDown = N3.frac (-16085546667) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-16085546667 : Int) * (-16085546667 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (258744811576234808889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G015082P03AtanDown * q11EdgeS004G015082P03AtanDown) = N3.frac (258744811576234808889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P03AtanDown ^ 2) = (q11EdgeS004G015082P03AtanDown * q11EdgeS004G015082P03AtanDown) := pow_two q11EdgeS004G015082P03AtanDown
  have hBridge8 : (q11EdgeS004G015082P03AtanDown ^ 2) = N3.frac (258744811576234808889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082P03AtanDown ^ 2)) = N3.frac (-258744811576234808889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (258744811576234808889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082P03AtanH3 = N3.frac (16073842273412935934788219777956264661806534552791) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e73d03a488c4143c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082P03AtanH4 = N3.frac (13295855312456734808487935) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e745dc223a9f4710
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-258744811576234808889 : Int) * (13295855312456734808487935 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-382248175285166493187625988978364915531917135 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G015082P03AtanDown ^ 2)) * q11EdgeS004G015082P03AtanH4) = N3.frac (-382248175285166493187625988978364915531917135) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-382248175285166493187625988978364915531917135 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16073842273412935934788219777956264661806534552791 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G015082P03AtanDown ^ 2)) * q11EdgeS004G015082P03AtanH4)) = N3.frac (16073842273412935934788219777956264661806534552791) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16073842273412935934788219777956264661806534552791 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16073842273412935934788219777956264661806534552791 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G015082P03AtanDown ^ 2)) * q11EdgeS004G015082P03AtanH4)) = q11EdgeS004G015082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082P03AtanDown ^ 2) 3 2 q11EdgeS004G015082P03AtanH4 q11EdgeS004G015082P03AtanH3 q11EdgeS004G015082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_59d6424575baf1d1 : q11EdgeS004G015082P03AtanH2 = N3.frac (136026428871483891638594237963826541488433138715003543427998578014698926757) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G015082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P03AtanH2_exact : hsum (-q11EdgeS004G015082P03AtanDown ^ 2) 2 4 = q11EdgeS004G015082P03AtanH2 := by
  have hBridge1 : q11EdgeS004G015082P03AtanDown = N3.frac (-16085546667) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-16085546667 : Int) * (-16085546667 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (258744811576234808889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G015082P03AtanDown * q11EdgeS004G015082P03AtanDown) = N3.frac (258744811576234808889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P03AtanDown ^ 2) = (q11EdgeS004G015082P03AtanDown * q11EdgeS004G015082P03AtanDown) := pow_two q11EdgeS004G015082P03AtanDown
  have hBridge8 : (q11EdgeS004G015082P03AtanDown ^ 2) = N3.frac (258744811576234808889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082P03AtanDown ^ 2)) = N3.frac (-258744811576234808889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (258744811576234808889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082P03AtanH2 = N3.frac (136026428871483891638594237963826541488433138715003543427998578014698926757) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_59d6424575baf1d1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082P03AtanH3 = N3.frac (16073842273412935934788219777956264661806534552791) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e73d03a488c4143c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-258744811576234808889 : Int) * (16073842273412935934788219777956264661806534552791 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-4159023290340347863933918675636846056624268883823269473019896966559199 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G015082P03AtanDown ^ 2)) * q11EdgeS004G015082P03AtanH3) = N3.frac (-4159023290340347863933918675636846056624268883823269473019896966559199) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-4159023290340347863933918675636846056624268883823269473019896966559199 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136026428871483891638594237963826541488433138715003543427998578014698926757 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G015082P03AtanDown ^ 2)) * q11EdgeS004G015082P03AtanH3)) = N3.frac (136026428871483891638594237963826541488433138715003543427998578014698926757) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136026428871483891638594237963826541488433138715003543427998578014698926757 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136026428871483891638594237963826541488433138715003543427998578014698926757 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G015082P03AtanDown ^ 2)) * q11EdgeS004G015082P03AtanH3)) = q11EdgeS004G015082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082P03AtanDown ^ 2) 2 3 q11EdgeS004G015082P03AtanH3 q11EdgeS004G015082P03AtanH2 q11EdgeS004G015082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_14d32624b35d2f98 : q11EdgeS004G015082P03AtanH1 = N3.frac (822249420431427161103854801219334024144789509706933266007610712177371976620867491955781323559952841) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G015082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P03AtanH1_exact : hsum (-q11EdgeS004G015082P03AtanDown ^ 2) 1 5 = q11EdgeS004G015082P03AtanH1 := by
  have hBridge1 : q11EdgeS004G015082P03AtanDown = N3.frac (-16085546667) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-16085546667 : Int) * (-16085546667 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (258744811576234808889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G015082P03AtanDown * q11EdgeS004G015082P03AtanDown) = N3.frac (258744811576234808889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P03AtanDown ^ 2) = (q11EdgeS004G015082P03AtanDown * q11EdgeS004G015082P03AtanDown) := pow_two q11EdgeS004G015082P03AtanDown
  have hBridge8 : (q11EdgeS004G015082P03AtanDown ^ 2) = N3.frac (258744811576234808889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082P03AtanDown ^ 2)) = N3.frac (-258744811576234808889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (258744811576234808889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082P03AtanH1 = N3.frac (822249420431427161103854801219334024144789509706933266007610712177371976620867491955781323559952841) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_14d32624b35d2f98
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082P03AtanH2 = N3.frac (136026428871483891638594237963826541488433138715003543427998578014698926757) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_59d6424575baf1d1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-258744811576234808889 : Int) * (136026428871483891638594237963826541488433138715003543427998578014698926757 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-35196132707740206076185218647846659083910466792683474000102278060872601559706601019693303542973 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G015082P03AtanDown ^ 2)) * q11EdgeS004G015082P03AtanH2) = N3.frac (-35196132707740206076185218647846659083910466792683474000102278060872601559706601019693303542973) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-35196132707740206076185218647846659083910466792683474000102278060872601559706601019693303542973 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822249420431427161103854801219334024144789509706933266007610712177371976620867491955781323559952841 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G015082P03AtanDown ^ 2)) * q11EdgeS004G015082P03AtanH2)) = N3.frac (822249420431427161103854801219334024144789509706933266007610712177371976620867491955781323559952841) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822249420431427161103854801219334024144789509706933266007610712177371976620867491955781323559952841 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822249420431427161103854801219334024144789509706933266007610712177371976620867491955781323559952841 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G015082P03AtanDown ^ 2)) * q11EdgeS004G015082P03AtanH2)) = q11EdgeS004G015082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082P03AtanDown ^ 2) 1 4 q11EdgeS004G015082P03AtanH2 q11EdgeS004G015082P03AtanH1 q11EdgeS004G015082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d1e57f0da9fa13f6 : q11EdgeS004G015082P03AtanH0 = N3.frac (994095285473007074385228388586485857371175049897951442037105899381742640586711026631119950208133604355878153559685289081877) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G015082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P03AtanH0_exact : hsum (-q11EdgeS004G015082P03AtanDown ^ 2) 0 6 = q11EdgeS004G015082P03AtanH0 := by
  have hBridge1 : q11EdgeS004G015082P03AtanDown = N3.frac (-16085546667) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-16085546667 : Int) * (-16085546667 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (258744811576234808889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G015082P03AtanDown * q11EdgeS004G015082P03AtanDown) = N3.frac (258744811576234808889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P03AtanDown ^ 2) = (q11EdgeS004G015082P03AtanDown * q11EdgeS004G015082P03AtanDown) := pow_two q11EdgeS004G015082P03AtanDown
  have hBridge8 : (q11EdgeS004G015082P03AtanDown ^ 2) = N3.frac (258744811576234808889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082P03AtanDown ^ 2)) = N3.frac (-258744811576234808889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (258744811576234808889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082P03AtanH0 = N3.frac (994095285473007074385228388586485857371175049897951442037105899381742640586711026631119950208133604355878153559685289081877) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d1e57f0da9fa13f6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082P03AtanH1 = N3.frac (822249420431427161103854801219334024144789509706933266007610712177371976620867491955781323559952841) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_14d32624b35d2f98
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-258744811576234808889 : Int) * (822249420431427161103854801219334024144789509706933266007610712177371976620867491955781323559952841 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-70917590452732632300492634673714245761680341299610402697952886406693889772833301293510804719460746944567649822495867883 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G015082P03AtanDown ^ 2)) * q11EdgeS004G015082P03AtanH1) = N3.frac (-70917590452732632300492634673714245761680341299610402697952886406693889772833301293510804719460746944567649822495867883) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-70917590452732632300492634673714245761680341299610402697952886406693889772833301293510804719460746944567649822495867883 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994095285473007074385228388586485857371175049897951442037105899381742640586711026631119950208133604355878153559685289081877 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G015082P03AtanDown ^ 2)) * q11EdgeS004G015082P03AtanH1)) = N3.frac (994095285473007074385228388586485857371175049897951442037105899381742640586711026631119950208133604355878153559685289081877) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994095285473007074385228388586485857371175049897951442037105899381742640586711026631119950208133604355878153559685289081877 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994095285473007074385228388586485857371175049897951442037105899381742640586711026631119950208133604355878153559685289081877 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G015082P03AtanDown ^ 2)) * q11EdgeS004G015082P03AtanH1)) = q11EdgeS004G015082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082P03AtanDown ^ 2) 0 5 q11EdgeS004G015082P03AtanH1 q11EdgeS004G015082P03AtanH0 q11EdgeS004G015082P03AtanH1_exact hBridge33
theorem q11EdgeS004G015082P03AtanP0_exact : (q11EdgeS004G015082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G015082P03AtanP0 := by
  have hBridge1 : q11EdgeS004G015082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G015082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4b0d2728c73de26e : q11EdgeS004G015082P03AtanP1 = N3.frac (258744811576234808889) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G015082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P03AtanP1_exact : (q11EdgeS004G015082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G015082P03AtanP1 := by
  have hBridge1 : q11EdgeS004G015082P03AtanP1 = N3.frac (258744811576234808889) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4b0d2728c73de26e
  have hBridge2 : q11EdgeS004G015082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G015082P03AtanDown = N3.frac (-16085546667) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-16085546667 : Int) * (-16085546667 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (258744811576234808889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G015082P03AtanDown * q11EdgeS004G015082P03AtanDown) = N3.frac (258744811576234808889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P03AtanDown ^ 2) = (q11EdgeS004G015082P03AtanDown * q11EdgeS004G015082P03AtanDown) := pow_two q11EdgeS004G015082P03AtanDown
  have hBridge10 : (q11EdgeS004G015082P03AtanDown ^ 2) = N3.frac (258744811576234808889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (258744811576234808889 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (258744811576234808889 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082P03AtanP0 * (q11EdgeS004G015082P03AtanDown ^ 2)) = N3.frac (258744811576234808889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (258744811576234808889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (258744811576234808889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082P03AtanP0 * (q11EdgeS004G015082P03AtanDown ^ 2)) = q11EdgeS004G015082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P03AtanDown ^ 2) 0 q11EdgeS004G015082P03AtanP0 q11EdgeS004G015082P03AtanP1 q11EdgeS004G015082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d196059fc4f5d1a3 : q11EdgeS004G015082P03AtanP2 = N3.frac (66948877517621254767257404933342353414321) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G015082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P03AtanP2_exact : (q11EdgeS004G015082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G015082P03AtanP2 := by
  have hBridge1 : q11EdgeS004G015082P03AtanP2 = N3.frac (66948877517621254767257404933342353414321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d196059fc4f5d1a3
  have hBridge2 : q11EdgeS004G015082P03AtanP1 = N3.frac (258744811576234808889) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4b0d2728c73de26e
  have hBridge3 : q11EdgeS004G015082P03AtanDown = N3.frac (-16085546667) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-16085546667 : Int) * (-16085546667 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (258744811576234808889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G015082P03AtanDown * q11EdgeS004G015082P03AtanDown) = N3.frac (258744811576234808889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P03AtanDown ^ 2) = (q11EdgeS004G015082P03AtanDown * q11EdgeS004G015082P03AtanDown) := pow_two q11EdgeS004G015082P03AtanDown
  have hBridge10 : (q11EdgeS004G015082P03AtanDown ^ 2) = N3.frac (258744811576234808889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (258744811576234808889 : Int) * (258744811576234808889 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (66948877517621254767257404933342353414321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082P03AtanP1 * (q11EdgeS004G015082P03AtanDown ^ 2)) = N3.frac (66948877517621254767257404933342353414321) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (66948877517621254767257404933342353414321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (66948877517621254767257404933342353414321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082P03AtanP1 * (q11EdgeS004G015082P03AtanDown ^ 2)) = q11EdgeS004G015082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P03AtanDown ^ 2) 1 q11EdgeS004G015082P03AtanP1 q11EdgeS004G015082P03AtanP2 q11EdgeS004G015082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b01b9385f33239d6 : q11EdgeS004G015082P03AtanP3 = N3.frac (17322674698537334376036418698523085738918308642041758070699369) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G015082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P03AtanP3_exact : (q11EdgeS004G015082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G015082P03AtanP3 := by
  have hBridge1 : q11EdgeS004G015082P03AtanP3 = N3.frac (17322674698537334376036418698523085738918308642041758070699369) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b01b9385f33239d6
  have hBridge2 : q11EdgeS004G015082P03AtanP2 = N3.frac (66948877517621254767257404933342353414321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d196059fc4f5d1a3
  have hBridge3 : q11EdgeS004G015082P03AtanDown = N3.frac (-16085546667) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-16085546667 : Int) * (-16085546667 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (258744811576234808889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G015082P03AtanDown * q11EdgeS004G015082P03AtanDown) = N3.frac (258744811576234808889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P03AtanDown ^ 2) = (q11EdgeS004G015082P03AtanDown * q11EdgeS004G015082P03AtanDown) := pow_two q11EdgeS004G015082P03AtanDown
  have hBridge10 : (q11EdgeS004G015082P03AtanDown ^ 2) = N3.frac (258744811576234808889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (66948877517621254767257404933342353414321 : Int) * (258744811576234808889 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (17322674698537334376036418698523085738918308642041758070699369 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082P03AtanP2 * (q11EdgeS004G015082P03AtanDown ^ 2)) = N3.frac (17322674698537334376036418698523085738918308642041758070699369) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17322674698537334376036418698523085738918308642041758070699369 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (17322674698537334376036418698523085738918308642041758070699369 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082P03AtanP2 * (q11EdgeS004G015082P03AtanDown ^ 2)) = q11EdgeS004G015082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P03AtanDown ^ 2) 2 q11EdgeS004G015082P03AtanP2 q11EdgeS004G015082P03AtanP3 q11EdgeS004G015082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_be7834ba64957bdc : q11EdgeS004G015082P03AtanP4 = N3.frac (4482152200869452703929322647273057588700649531344914276040882442351283246287891041) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G015082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P03AtanP4_exact : (q11EdgeS004G015082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G015082P03AtanP4 := by
  have hBridge1 : q11EdgeS004G015082P03AtanP4 = N3.frac (4482152200869452703929322647273057588700649531344914276040882442351283246287891041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_be7834ba64957bdc
  have hBridge2 : q11EdgeS004G015082P03AtanP3 = N3.frac (17322674698537334376036418698523085738918308642041758070699369) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b01b9385f33239d6
  have hBridge3 : q11EdgeS004G015082P03AtanDown = N3.frac (-16085546667) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-16085546667 : Int) * (-16085546667 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (258744811576234808889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G015082P03AtanDown * q11EdgeS004G015082P03AtanDown) = N3.frac (258744811576234808889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P03AtanDown ^ 2) = (q11EdgeS004G015082P03AtanDown * q11EdgeS004G015082P03AtanDown) := pow_two q11EdgeS004G015082P03AtanDown
  have hBridge10 : (q11EdgeS004G015082P03AtanDown ^ 2) = N3.frac (258744811576234808889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17322674698537334376036418698523085738918308642041758070699369 : Int) * (258744811576234808889 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (4482152200869452703929322647273057588700649531344914276040882442351283246287891041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082P03AtanP3 * (q11EdgeS004G015082P03AtanDown ^ 2)) = N3.frac (4482152200869452703929322647273057588700649531344914276040882442351283246287891041) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4482152200869452703929322647273057588700649531344914276040882442351283246287891041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (4482152200869452703929322647273057588700649531344914276040882442351283246287891041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082P03AtanP3 * (q11EdgeS004G015082P03AtanDown ^ 2)) = q11EdgeS004G015082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P03AtanDown ^ 2) 3 q11EdgeS004G015082P03AtanP3 q11EdgeS004G015082P03AtanP4 q11EdgeS004G015082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5d3204234718c522 : q11EdgeS004G015082P03AtanP5 = N3.frac (1159733626669972692431051364213424486195075195188688368690104048815906864887434080220748663685490263449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G015082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P03AtanP5_exact : (q11EdgeS004G015082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G015082P03AtanP5 := by
  have hBridge1 : q11EdgeS004G015082P03AtanP5 = N3.frac (1159733626669972692431051364213424486195075195188688368690104048815906864887434080220748663685490263449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5d3204234718c522
  have hBridge2 : q11EdgeS004G015082P03AtanP4 = N3.frac (4482152200869452703929322647273057588700649531344914276040882442351283246287891041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_be7834ba64957bdc
  have hBridge3 : q11EdgeS004G015082P03AtanDown = N3.frac (-16085546667) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-16085546667 : Int) * (-16085546667 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (258744811576234808889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G015082P03AtanDown * q11EdgeS004G015082P03AtanDown) = N3.frac (258744811576234808889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P03AtanDown ^ 2) = (q11EdgeS004G015082P03AtanDown * q11EdgeS004G015082P03AtanDown) := pow_two q11EdgeS004G015082P03AtanDown
  have hBridge10 : (q11EdgeS004G015082P03AtanDown ^ 2) = N3.frac (258744811576234808889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4482152200869452703929322647273057588700649531344914276040882442351283246287891041 : Int) * (258744811576234808889 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1159733626669972692431051364213424486195075195188688368690104048815906864887434080220748663685490263449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082P03AtanP4 * (q11EdgeS004G015082P03AtanDown ^ 2)) = N3.frac (1159733626669972692431051364213424486195075195188688368690104048815906864887434080220748663685490263449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1159733626669972692431051364213424486195075195188688368690104048815906864887434080220748663685490263449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1159733626669972692431051364213424486195075195188688368690104048815906864887434080220748663685490263449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082P03AtanP4 * (q11EdgeS004G015082P03AtanDown ^ 2)) = q11EdgeS004G015082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P03AtanDown ^ 2) 4 q11EdgeS004G015082P03AtanP4 q11EdgeS004G015082P03AtanP5 q11EdgeS004G015082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7ed6024b42382f2e : q11EdgeS004G015082P03AtanP6 = N3.frac (300075058711345528404552103662550342010182233120737455167157504107925873383860886393310172977393342809762329499804776998161) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G015082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P03AtanP6_exact : (q11EdgeS004G015082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G015082P03AtanP6 := by
  have hBridge1 : q11EdgeS004G015082P03AtanP6 = N3.frac (300075058711345528404552103662550342010182233120737455167157504107925873383860886393310172977393342809762329499804776998161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7ed6024b42382f2e
  have hBridge2 : q11EdgeS004G015082P03AtanP5 = N3.frac (1159733626669972692431051364213424486195075195188688368690104048815906864887434080220748663685490263449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5d3204234718c522
  have hBridge3 : q11EdgeS004G015082P03AtanDown = N3.frac (-16085546667) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-16085546667 : Int) * (-16085546667 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (258744811576234808889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G015082P03AtanDown * q11EdgeS004G015082P03AtanDown) = N3.frac (258744811576234808889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P03AtanDown ^ 2) = (q11EdgeS004G015082P03AtanDown * q11EdgeS004G015082P03AtanDown) := pow_two q11EdgeS004G015082P03AtanDown
  have hBridge10 : (q11EdgeS004G015082P03AtanDown ^ 2) = N3.frac (258744811576234808889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1159733626669972692431051364213424486195075195188688368690104048815906864887434080220748663685490263449 : Int) * (258744811576234808889 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (300075058711345528404552103662550342010182233120737455167157504107925873383860886393310172977393342809762329499804776998161 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082P03AtanP5 * (q11EdgeS004G015082P03AtanDown ^ 2)) = N3.frac (300075058711345528404552103662550342010182233120737455167157504107925873383860886393310172977393342809762329499804776998161) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (300075058711345528404552103662550342010182233120737455167157504107925873383860886393310172977393342809762329499804776998161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (300075058711345528404552103662550342010182233120737455167157504107925873383860886393310172977393342809762329499804776998161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082P03AtanP5 * (q11EdgeS004G015082P03AtanDown ^ 2)) = q11EdgeS004G015082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P03AtanDown ^ 2) 5 q11EdgeS004G015082P03AtanP5 q11EdgeS004G015082P03AtanP6 q11EdgeS004G015082P03AtanP5_exact hBridge19
def q11EdgeS004G015082P03AtanSeries : QI := ⟨((-251308307064127856152458282516507002889558482395025170518316240118746097198717071423804382710319605738269639131769319071191982483807352925573321334300419924187 : Rat) / (5005 * 2 ^ 520)), ((-251308307048503504658123024707494520587141459873126040143415145479082987436349065349126543971519986215267470822514279329656470534357788047107482512199654465317 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS004G015082P03AtanShifted : QI := ⟨((735642086408049676406137992606460003748219807234967029152936143458251438940675197008700838947337093074539361549931993256558177641297640640789836862159566820841506967505806357 : Rat) / (477313995361328125 * 2 ^ 520)), ((147128417281907946136168287874347751274434901336359561777340117494717909620970764249176875487435944573797621337429527804856370406202695733094638373810355296083793766124576559 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS004G015082P03AtanPositive : QI := ⟨((367568760017214207863231014967105547768441383417683250620166156431340249360911494697681034461450441014795197018078318737593167715124684164841001003492199018215871116812001489 : Rat) / (95462799072265625 * 2 ^ 520)), ((1837843800087561093599050181597066586495869623751558099713017372892262125604418034374249285622597532942020113633652814608959606892368477926588926208859282946772772087469497323 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G015082P03AtanValue : QI := ⟨((1233407288115 : Rat) / 1099511627776), ((1233407288117 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_124159aff2a0ab28 : q11EdgeS004G015082P03AtanSeries.lo = N3.frac (-251308307064127856152458282516507002889558482395025170518316240118746097198717071423804382710319605738269639131769319071191982483807352925573321334300419924187) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G015082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5dbcfcbd5b3ba81f : q11EdgeS004G015082P03AtanSeries.hi = N3.frac (-251308307048503504658123024707494520587141459873126040143415145479082987436349065349126543971519986215267470822514279329656470534357788047107482512199654465317) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G015082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P03AtanSeries_exact : atser q11EdgeS004G015082P03AtanRatio = q11EdgeS004G015082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G015082P03AtanRatio q11EdgeS004G015082P03AtanDown q11EdgeS004G015082P03AtanUp q11EdgeS004G015082P03AtanH0 q11EdgeS004G015082P03AtanP6 q11EdgeS004G015082P03AtanSeries
    q11EdgeS004G015082P03AtanDown_exact q11EdgeS004G015082P03AtanUp_exact q11EdgeS004G015082P03AtanH0_exact q11EdgeS004G015082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082P03AtanDown = N3.frac (-16085546667) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G015082P03AtanUp = N3.frac (-8042773333) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G015082P03AtanH0 = N3.frac (994095285473007074385228388586485857371175049897951442037105899381742640586711026631119950208133604355878153559685289081877) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d1e57f0da9fa13f6
  have hBridge7 : q11EdgeS004G015082P03AtanP6 = N3.frac (300075058711345528404552103662550342010182233120737455167157504107925873383860886393310172977393342809762329499804776998161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7ed6024b42382f2e
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-16085546667 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16085546666 rfl
  have hBridge11 : q11EdgeS004G015082P03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-16085546667 : Int) * (994095285473007074385228388586485857371175049897951442037105899381742640586711026631119950208133604355878153559685289081877 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-15990566105920742463844731580061128424279542205759551508587812490126027692941348478918359753547649455837392514850109887359918067453959 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G015082P03AtanDown * q11EdgeS004G015082P03AtanH0) = N3.frac (-15990566105920742463844731580061128424279542205759551508587812490126027692941348478918359753547649455837392514850109887359918067453959) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G015082P03AtanDown) = N3.frac (16085546667) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-16085546667) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (16085546667 : Int) * (300075058711345528404552103662550342010182233120737455167157504107925873383860886393310172977393342809762329499804776998161 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (4826871360504113379513196918696975146641596900037895380546132318067285840892827492715576104033702951781560854347740507793446938679387 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G015082P03AtanDown) * q11EdgeS004G015082P03AtanP6) = N3.frac (4826871360504113379513196918696975146641596900037895380546132318067285840892827492715576104033702951781560854347740507793446938679387) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (4826871360504113379513196918696975146641596900037895380546132318067285840892827492715576104033702951781560854347740507793446938679387 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (4826871360504113379513196918696975146641596900037895380546132318067285840892827492715576104033702951781560854347740507793446938679387 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G015082P03AtanDown) * q11EdgeS004G015082P03AtanP6) / (13 : Rat)) = N3.frac (4826871360504113379513196918696975146641596900037895380546132318067285840892827492715576104033702951781560854347740507793446938679387) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-15990566105920742463844731580061128424279542205759551508587812490126027692941348478918359753547649455837392514850109887359918067453959 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (4826871360504113379513196918696975146641596900037895380546132318067285840892827492715576104033702951781560854347740507793446938679387 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-251308307064127856152458282516507002889558482395025170518316240118746097198717071423804382710319605738269639131769319071191982483807352925573321334300419924187 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G015082P03AtanDown * q11EdgeS004G015082P03AtanH0) - (((-q11EdgeS004G015082P03AtanDown) * q11EdgeS004G015082P03AtanP6) / (13 : Rat))) = N3.frac (-251308307064127856152458282516507002889558482395025170518316240118746097198717071423804382710319605738269639131769319071191982483807352925573321334300419924187) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-15990566105920742463844731580061128424279542205759551508587812490126027692941348478918359753547649455837392514850109887359918067453959 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (4826871360504113379513196918696975146641596900037895380546132318067285840892827492715576104033702951781560854347740507793446938679387 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-251308307064127856152454565825559414722256257233397773847453326089133068019274050901919470900222118261100248138169213119919110681949505165382320380157636796197 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G015082P03AtanDown * q11EdgeS004G015082P03AtanH0) + (((-q11EdgeS004G015082P03AtanDown) * q11EdgeS004G015082P03AtanP6) / (13 : Rat))) = N3.frac (-251308307064127856152454565825559414722256257233397773847453326089133068019274050901919470900222118261100248138169213119919110681949505165382320380157636796197) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-8042773333 : Int) * 1099511627776 - (-16085546667 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G015082P03AtanUp - q11EdgeS004G015082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-251308307064127856152454565825559414722256257233397773847453326089133068019274050901919470900222118261100248138169213119919110681949505165382320380157636796197 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-251308307048503504658123024707494520587141459873126040143415145479082987436349065349126543971519986215267470822514279329656470534357788047107482512199654465317 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G015082P03AtanDown * q11EdgeS004G015082P03AtanH0) + (((-q11EdgeS004G015082P03AtanDown) * q11EdgeS004G015082P03AtanP6) / (13 : Rat))) + (q11EdgeS004G015082P03AtanUp - q11EdgeS004G015082P03AtanDown)) = N3.frac (-251308307048503504658123024707494520587141459873126040143415145479082987436349065349126543971519986215267470822514279329656470534357788047107482512199654465317) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G015082P03AtanSeries.lo = N3.frac (-251308307064127856152458282516507002889558482395025170518316240118746097198717071423804382710319605738269639131769319071191982483807352925573321334300419924187) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_124159aff2a0ab28
  have hBridge53 : q11EdgeS004G015082P03AtanSeries.hi = N3.frac (-251308307048503504658123024707494520587141459873126040143415145479082987436349065349126543971519986215267470822514279329656470534357788047107482512199654465317) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5dbcfcbd5b3ba81f
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-251308307064127856152458282516507002889558482395025170518316240118746097198717071423804382710319605738269639131769319071191982483807352925573321334300419924187 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-251308307064127856152458282516507002889558482395025170518316240118746097198717071423804382710319605738269639131769319071191982483807352925573321334300419924187 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G015082P03AtanDown * q11EdgeS004G015082P03AtanH0) - (((-q11EdgeS004G015082P03AtanDown) * q11EdgeS004G015082P03AtanP6) / (13 : Rat))) = q11EdgeS004G015082P03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-251308307048503504658123024707494520587141459873126040143415145479082987436349065349126543971519986215267470822514279329656470534357788047107482512199654465317 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-251308307048503504658123024707494520587141459873126040143415145479082987436349065349126543971519986215267470822514279329656470534357788047107482512199654465317 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G015082P03AtanDown * q11EdgeS004G015082P03AtanH0) + (((-q11EdgeS004G015082P03AtanDown) * q11EdgeS004G015082P03AtanP6) / (13 : Rat))) + (q11EdgeS004G015082P03AtanUp - q11EdgeS004G015082P03AtanDown)) = q11EdgeS004G015082P03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_c78f9b4130ea33c9 : q11EdgeS004G015082P03AtanShifted.lo = N3.frac (735642086408049676406137992606460003748219807234967029152936143458251438940675197008700838947337093074539361549931993256558177641297640640789836862159566820841506967505806357) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G015082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_969a81503d8be9ab : q11EdgeS004G015082P03AtanShifted.hi = N3.frac (147128417281907946136168287874347751274434901336359561777340117494717909620970764249176875487435944573797621337429527804856370406202695733094638373810355296083793766124576559) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G015082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P03AtanShifted_exact : atanS q11EdgeS004G015082P03AtanReduced = q11EdgeS004G015082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G015082P03AtanReduced q11EdgeS004G015082P03AtanRatio q11EdgeS004G015082P03AtanIndex q11EdgeS004G015082P03AtanSeries q11EdgeS004G015082P03AtanShifted
    q11EdgeS004G015082P03AtanIndex_exact q11EdgeS004G015082P03AtanRatio_exact q11EdgeS004G015082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G015082P03AtanSeries.lo = N3.frac (-251308307064127856152458282516507002889558482395025170518316240118746097198717071423804382710319605738269639131769319071191982483807352925573321334300419924187) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_124159aff2a0ab28
  have hBridge9 : q11EdgeS004G015082P03AtanSeries.hi = N3.frac (-251308307048503504658123024707494520587141459873126040143415145479082987436349065349126543971519986215267470822514279329656470534357788047107482512199654465317) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5dbcfcbd5b3ba81f
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((463647609000806116214 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-251308307064127856152458282516507002889558482395025170518316240118746097198717071423804382710319605738269639131769319071191982483807352925573321334300419924187 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (735642086408049676406137992606460003748219807234967029152936143458251438940675197008700838947337093074539361549931993256558177641297640640789836862159566820841506967505806357 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G015082P03AtanSeries.lo) = N3.frac (735642086408049676406137992606460003748219807234967029152936143458251438940675197008700838947337093074539361549931993256558177641297640640789836862159566820841506967505806357) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((463647609000806116215 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-251308307048503504658123024707494520587141459873126040143415145479082987436349065349126543971519986215267470822514279329656470534357788047107482512199654465317 : Int) * 1000000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (147128417281907946136168287874347751274434901336359561777340117494717909620970764249176875487435944573797621337429527804856370406202695733094638373810355296083793766124576559 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G015082P03AtanSeries.hi) = N3.frac (147128417281907946136168287874347751274434901336359561777340117494717909620970764249176875487435944573797621337429527804856370406202695733094638373810355296083793766124576559) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G015082P03AtanShifted.lo = N3.frac (735642086408049676406137992606460003748219807234967029152936143458251438940675197008700838947337093074539361549931993256558177641297640640789836862159566820841506967505806357) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c78f9b4130ea33c9
  have hBridge21 : q11EdgeS004G015082P03AtanShifted.hi = N3.frac (147128417281907946136168287874347751274434901336359561777340117494717909620970764249176875487435944573797621337429527804856370406202695733094638373810355296083793766124576559) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_969a81503d8be9ab
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (735642086408049676406137992606460003748219807234967029152936143458251438940675197008700838947337093074539361549931993256558177641297640640789836862159566820841506967505806357 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (735642086408049676406137992606460003748219807234967029152936143458251438940675197008700838947337093074539361549931993256558177641297640640789836862159566820841506967505806357 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G015082P03AtanSeries.lo) = q11EdgeS004G015082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt27 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt28 : (147128417281907946136168287874347751274434901336359561777340117494717909620970764249176875487435944573797621337429527804856370406202695733094638373810355296083793766124576559 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (147128417281907946136168287874347751274434901336359561777340117494717909620970764249176875487435944573797621337429527804856370406202695733094638373810355296083793766124576559 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G015082P03AtanSeries.hi) = q11EdgeS004G015082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G015082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_2d8e4bf49cd064ad : q11EdgeS004G015082P03AtanPositive.lo = N3.frac (367568760017214207863231014967105547768441383417683250620166156431340249360911494697681034461450441014795197018078318737593167715124684164841001003492199018215871116812001489) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G015082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2fce49d1e46990ff : q11EdgeS004G015082P03AtanPositive.hi = N3.frac (1837843800087561093599050181597066586495869623751558099713017372892262125604418034374249285622597532942020113633652814608959606892368477926588926208859282946772772087469497323) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G015082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P03AtanPositive_exact : atanP q11EdgeS004G015082P03AtanMagnitude = q11EdgeS004G015082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G015082P03AtanMagnitude q11EdgeS004G015082P03AtanReduced q11EdgeS004G015082P03AtanShifted q11EdgeS004G015082P03AtanPositive
    q11EdgeS004G015082P03AtanReduced_exact q11EdgeS004G015082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082P03AtanMagnitude = N3.frac (685247202196536077) (330183381640625000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (330183381640625000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 330183381640624999 rfl
  have hInt7 : (1 : Int) * 330183381640625000 < (685247202196536077 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 355063820555911076 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G015082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G015082P03AtanShifted.lo = N3.frac (735642086408049676406137992606460003748219807234967029152936143458251438940675197008700838947337093074539361549931993256558177641297640640789836862159566820841506967505806357) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c78f9b4130ea33c9
  have hBridge24 : q11EdgeS004G015082P03AtanShifted.hi = N3.frac (147128417281907946136168287874347751274434901336359561777340117494717909620970764249176875487435944573797621337429527804856370406202695733094638373810355296083793766124576559) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_969a81503d8be9ab
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) - (147128417281907946136168287874347751274434901336359561777340117494717909620970764249176875487435944573797621337429527804856370406202695733094638373810355296083793766124576559 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (367568760017214207863231014967105547768441383417683250620166156431340249360911494697681034461450441014795197018078318737593167715124684164841001003492199018215871116812001489 : Int) * 100000000000000000000 * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G015082P03AtanShifted.hi) = N3.frac (367568760017214207863231014967105547768441383417683250620166156431340249360911494697681034461450441014795197018078318737593167715124684164841001003492199018215871116812001489) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (735642086408049676406137992606460003748219807234967029152936143458251438940675197008700838947337093074539361549931993256558177641297640640789836862159566820841506967505806357 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1837843800087561093599050181597066586495869623751558099713017372892262125604418034374249285622597532942020113633652814608959606892368477926588926208859282946772772087469497323 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G015082P03AtanShifted.lo) = N3.frac (1837843800087561093599050181597066586495869623751558099713017372892262125604418034374249285622597532942020113633652814608959606892368477926588926208859282946772772087469497323) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G015082P03AtanPositive.lo = N3.frac (367568760017214207863231014967105547768441383417683250620166156431340249360911494697681034461450441014795197018078318737593167715124684164841001003492199018215871116812001489) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2d8e4bf49cd064ad
  have hBridge46 : q11EdgeS004G015082P03AtanPositive.hi = N3.frac (1837843800087561093599050181597066586495869623751558099713017372892262125604418034374249285622597532942020113633652814608959606892368477926588926208859282946772772087469497323) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2fce49d1e46990ff
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (367568760017214207863231014967105547768441383417683250620166156431340249360911494697681034461450441014795197018078318737593167715124684164841001003492199018215871116812001489 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (367568760017214207863231014967105547768441383417683250620166156431340249360911494697681034461450441014795197018078318737593167715124684164841001003492199018215871116812001489 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G015082P03AtanShifted.hi) = q11EdgeS004G015082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (1837843800087561093599050181597066586495869623751558099713017372892262125604418034374249285622597532942020113633652814608959606892368477926588926208859282946772772087469497323 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1837843800087561093599050181597066586495869623751558099713017372892262125604418034374249285622597532942020113633652814608959606892368477926588926208859282946772772087469497323 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G015082P03AtanShifted.lo) = q11EdgeS004G015082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G015082P03AtanValue_exact : atanI q11EdgeS004G015082P03AtanArgument = q11EdgeS004G015082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G015082P03AtanArgument q11EdgeS004G015082P03AtanMagnitude q11EdgeS004G015082P03AtanPositive q11EdgeS004G015082P03AtanValue
    q11EdgeS004G015082P03AtanMagnitude_exact q11EdgeS004G015082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082P03AtanArgument = N3.frac (685247202196536077) (330183381640625000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (330183381640625000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 330183381640624999 rfl
  have hInt7 : (0 : Int) * 330183381640625000 ≤ (685247202196536077 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 685247202196536077 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G015082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G015082P03AtanPositive.lo = N3.frac (367568760017214207863231014967105547768441383417683250620166156431340249360911494697681034461450441014795197018078318737593167715124684164841001003492199018215871116812001489) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2d8e4bf49cd064ad
  have hBridge10 : q11EdgeS004G015082P03AtanPositive.hi = N3.frac (1837843800087561093599050181597066586495869623751558099713017372892262125604418034374249285622597532942020113633652814608959606892368477926588926208859282946772772087469497323) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2fce49d1e46990ff
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1233407288115 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (367568760017214207863231014967105547768441383417683250620166156431340249360911494697681034461450441014795197018078318737593167715124684164841001003492199018215871116812001489 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 241305357201810406367512210996773950153927991316891328781523050508654339359805827779136086518859385876321494909352933644326596661790562878318337485150903003786796942925758464 rfl
  have hInt13 : (367568760017214207863231014967105547768441383417683250620166156431340249360911494697681034461450441014795197018078318737593167715124684164841001003492199018215871116812001489 : Int) * 1099511627776 < ((1233407288115 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 86361042648593394820808077655668724982957877492019456645754415437768653660302095164679249722963620254482262171815829463696050718452564966319848126545634596213203057074241535 rfl
  have hBridge14 : (rdn q11EdgeS004G015082P03AtanPositive.lo) = N3.frac (1233407288115) 1099511627776 := root129_rdn_cert (1233407288115 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1233407288117 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (1837843800087561093599050181597066586495869623751558099713017372892262125604418034374249285622597532942020113633652814608959606892368477926588926208859282946772772087469497323 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1206526796817632255140841866059617266742303683487692095067690940390891353117307071319341195134797406728117339559924946178093039051952254412433489120152795889444454360204443647 rfl
  have hInt17 : (1837843800087561093599050181597066586495869623751558099713017372892262125604418034374249285622597532942020113633652814608959606892368477926588926208859282946772772087469497323 : Int) * 1099511627776 ≤ (1233407288117 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 431805202434386750800759577202596108942125660556861832068696389341223611983232543399735486074317623925901445845918869362020197849263384810757438938329892110555545639795556352 rfl
  have hBridge18 : (rup q11EdgeS004G015082P03AtanPositive.hi) = N3.frac (1233407288117) 1099511627776 := root129_rup_cert (1233407288117 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G015082P03AtanValue.lo = N3.frac (1233407288115) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G015082P03AtanValue.hi = N3.frac (1233407288117) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1233407288115 : Int) * 1099511627776 = (1233407288115 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G015082P03AtanPositive.lo) = q11EdgeS004G015082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1233407288117 : Int) * 1099511627776 = (1233407288117 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G015082P03AtanPositive.hi) = q11EdgeS004G015082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G015082P03 : EV := ⟨⟨((39350720293 : Rat) / 549755813888), ((78701441515 : Rat) / 1099511627776)⟩, ⟨((557800699527 : Rat) / 1099511627776), ((1115601400293 : Rat) / 2199023255552)⟩, ⟨((1233407288115 : Rat) / 1099511627776), ((1233407288117 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G015082P03AtU_exact : edge q11EdgeS004G015082P03U q11EdgeS004G015082Y = q11EdgeS004G015082P03 := by
  refine q11Edge082_exact q11EdgeS004G015082P03U q11EdgeS004G015082Y q11EdgeS004G015082P03LogArgument q11EdgeS004G015082P03AtanArgument q11EdgeS004G015082P03LogValue q11EdgeS004G015082P03AtanValue q11EdgeS004G015082P03
    q11EdgeS004G015082P03LogArgument_exact q11EdgeS004G015082P03AtanArgument_exact q11EdgeS004G015082P03LogValue_exact q11EdgeS004G015082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082P03U = N3.frac (2055741606589608231) (1373978331766501250) := rfl
  have hBridge5 : q11EdgeS004G015082Y = N3.frac (792440115937500) (1099182665413201) := rfl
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
  have hInt17 : 0 < (1373978331766501250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1373978331766501249 rfl
  have hInt18 : (0 : Int) * 1373978331766501250 ≤ (2055741606589608231 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2055741606589608231 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G015082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1099182665413201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099182665413200 rfl
  have hInt22 : (0 : Int) * 1099182665413201 ≤ (792440115937500 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 792440115937500 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G015082P03LogValue.lo = N3.frac (557800699527) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G015082P03LogValue.hi = N3.frac (1115601400293) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (557800699527 : Int) * (1099511627776 : Int) = (557800699527 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P03LogValue.lo) = N3.frac (557800699527) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1115601400293 : Int) * (2199023255552 : Int) = (1115601400293 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P03LogValue.hi) = N3.frac (1115601400293) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G015082P03AtanValue.lo = N3.frac (1233407288115) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G015082P03AtanValue.hi = N3.frac (1233407288117) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((557800699527 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-541710928249 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P03LogValue.lo) - (1 : Rat)) = N3.frac (-541710928249) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1373978331766501250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1510705152089538758935838720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2055741606589608231 : Int) * (-541710928249 : Int) * (1510705152089538758935838720000 : Int) = (-1113617693945747250012260817519 : Int) * 1373978331766501250 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G015082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P03LogValue.lo) - (1 : Rat))) = N3.frac (-1113617693945747250012260817519) (1510705152089538758935838720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1099182665413201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (302141030417907751787167744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (792440115937500 : Int) * (1233407288115 : Int) * (302141030417907751787167744 : Int) = (244350353598002016458203125 : Int) * 1099182665413201 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G015082Y * q11EdgeS004G015082P03AtanValue.lo) = N3.frac (244350353598002016458203125) (302141030417907751787167744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1510705152089538758935838720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (302141030417907751787167744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1510705152089538758935838720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1113617693945747250012260817519 : Int) * 302141030417907751787167744 + (244350353598002016458203125 : Int) * 1510705152089538758935838720000) * (1510705152089538758935838720000 : Int) = (108134074044262832278754807481 : Int) * 1510705152089538758935838720000 * 302141030417907751787167744 := rfl
  have hBridge57 : ((q11EdgeS004G015082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082P03AtanValue.lo)) = N3.frac (108134074044262832278754807481) (1510705152089538758935838720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1115601400293 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1083421855259 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P03LogValue.hi) - (1 : Rat)) = N3.frac (-1083421855259) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1373978331766501250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (73692934248270183362723840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2055741606589608231 : Int) * (-1083421855259 : Int) * (73692934248270183362723840000 : Int) = (-54322814276693430474634074069 : Int) * 1373978331766501250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G015082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P03LogValue.hi) - (1 : Rat))) = N3.frac (-54322814276693430474634074069) (73692934248270183362723840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1099182665413201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (302141030417907751787167744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (792440115937500 : Int) * (1233407288117 : Int) * (302141030417907751787167744 : Int) = (244350353598398236516171875 : Int) * 1099182665413201 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G015082Y * q11EdgeS004G015082P03AtanValue.hi) = N3.frac (244350353598398236516171875) (302141030417907751787167744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (73692934248270183362723840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (302141030417907751787167744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (3021410304179077517871677440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-54322814276693430474634074069 : Int) * 302141030417907751787167744 + (244350353598398236516171875 : Int) * 73692934248270183362723840000) * (3021410304179077517871677440000 : Int) = (216268150639551715701721713171 : Int) * 73692934248270183362723840000 * 302141030417907751787167744 := rfl
  have hBridge77 : ((q11EdgeS004G015082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082P03AtanValue.hi)) = N3.frac (216268150639551715701721713171) (3021410304179077517871677440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1510705152089538758935838720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (78701440586 : Int) * 1510705152089538758935838720000 ≤ (108134074044262832278754807481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 319009804256686147661522272256 rfl
  have hInt80 : (108134074044262832278754807481 : Int) * 1099511627776 < ((78701440586 : Int)+1) * 1510705152089538758935838720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1191695347832852611274316447743 rfl
  have hBridge81 : (rdn ((q11EdgeS004G015082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082P03AtanValue.lo))) = N3.frac (78701440586) 1099511627776 := root129_rdn_cert (78701440586 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (3021410304179077517871677440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((78701441515 : Int)-1) * 3021410304179077517871677440000 < (216268150639551715701721713171 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1652063322883507133176344477695 rfl
  have hInt84 : (216268150639551715701721713171 : Int) * 1099511627776 ≤ (78701441515 : Int) * 3021410304179077517871677440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1369346981295570384695332962304 rfl
  have hBridge85 : (rup ((q11EdgeS004G015082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082P03AtanValue.hi))) = N3.frac (78701441515) 1099511627776 := root129_rup_cert (78701441515 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G015082P03.g.lo = N3.frac (39350720293) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (78701440586 : Int) * 549755813888 = (39350720293 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G015082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082P03AtanValue.lo))) = q11EdgeS004G015082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G015082P03.g.hi = N3.frac (78701441515) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (78701441515 : Int) * 1099511627776 = (78701441515 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G015082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082P03AtanValue.hi))) = q11EdgeS004G015082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G015082P03.l.lo = N3.frac (557800699527) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (557800699527 : Int) * 1099511627776 = (557800699527 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P03LogValue.lo) = q11EdgeS004G015082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G015082P03.l.hi = N3.frac (1115601400293) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1115601400293 : Int) * 2199023255552 = (1115601400293 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P03LogValue.hi) = q11EdgeS004G015082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G015082P03.a.lo = N3.frac (1233407288115) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1233407288115 : Int) * 1099511627776 = (1233407288115 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G015082P03AtanValue.lo = q11EdgeS004G015082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G015082P03.a.hi = N3.frac (1233407288117) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1233407288117 : Int) * 1099511627776 = (1233407288117 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G015082P03AtanValue.hi = q11EdgeS004G015082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G015082P03_exact : edge (q11EdgeS004G015082X - pinnedEdge 3) q11EdgeS004G015082Y = q11EdgeS004G015082P03 := by
  rw [q11EdgeS004G015082P03U_exact]
  exact q11EdgeS004G015082P03AtU_exact

end Li2Lean.P0.Q11Data
end
