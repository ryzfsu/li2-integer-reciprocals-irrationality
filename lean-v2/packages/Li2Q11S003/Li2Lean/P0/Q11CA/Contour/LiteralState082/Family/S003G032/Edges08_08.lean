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
def q11EdgeS003G032082P08U : Rat := ((1374009472198716942431 : Rat) / 1301057368805372845000)
def q11EdgeS003G032082P08LogArgument : Rat := ((2222589464382116376914258836073125368189761 : Rat) / 1692750276922759972597369339463394025000000)
def q11EdgeS003G032082P08AtanArgument : Rat := ((23288296138961304109 : Rat) / 9805453675000000000)
theorem q11EdgeS003G032082P08U_exact : q11EdgeS003G032082X - pinnedEdge 8 = q11EdgeS003G032082P08U := by
  have hBridge1 : q11EdgeS003G032082X = N3.frac (3000331183205432998681) (1301057368805372845000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3000331183205432998681 : Int) * 32 - (40 : Int) * 1301057368805372845000) * (1301057368805372845000 : Int) = (1374009472198716942431 : Int) * 1301057368805372845000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G032082X - pinnedEdge 8) = N3.frac (1374009472198716942431) (1301057368805372845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G032082P08U = N3.frac (1374009472198716942431) (1301057368805372845000) := rfl
  have hInt9 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1374009472198716942431 : Int) * 1301057368805372845000 = (1374009472198716942431 : Int) * 1301057368805372845000 := rfl
  have hBridge12 : (q11EdgeS003G032082X - pinnedEdge 8) = q11EdgeS003G032082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G032082P08LogArgument_exact : q11EdgeS003G032082P08U ^ 2 + q11EdgeS003G032082Y ^ 2 = q11EdgeS003G032082P08LogArgument := by
  have hBridge1 : q11EdgeS003G032082P08U = N3.frac (1374009472198716942431) (1301057368805372845000) := rfl
  have hInt2 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1692750276922759972597369339463394025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1374009472198716942431 : Int) * (1374009472198716942431 : Int) * (1692750276922759972597369339463394025000000 : Int) = (1887902029691796706333633836073125368189761 : Int) * 1301057368805372845000 * 1301057368805372845000 := rfl
  have hBridge6 : (q11EdgeS003G032082P08U * q11EdgeS003G032082P08U) = N3.frac (1887902029691796706333633836073125368189761) (1692750276922759972597369339463394025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P08U ^ 2) = (q11EdgeS003G032082P08U * q11EdgeS003G032082P08U) := pow_two q11EdgeS003G032082P08U
  have hBridge8 : (q11EdgeS003G032082P08U ^ 2) = N3.frac (1887902029691796706333633836073125368189761) (1692750276922759972597369339463394025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1887902029691796706333633836073125368189761 : Int) * 67710011076910398903894773578535761 + (13387497387612786823225000000000000 : Int) * 1692750276922759972597369339463394025000000) * (1692750276922759972597369339463394025000000 : Int) = (2222589464382116376914258836073125368189761 : Int) * 1692750276922759972597369339463394025000000 * 67710011076910398903894773578535761 := rfl
  have hBridge21 : ((q11EdgeS003G032082P08U ^ 2) + (q11EdgeS003G032082Y ^ 2)) = N3.frac (2222589464382116376914258836073125368189761) (1692750276922759972597369339463394025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G032082P08LogArgument = N3.frac (2222589464382116376914258836073125368189761) (1692750276922759972597369339463394025000000) := rfl
  have hInt23 : (1692750276922759972597369339463394025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1692750276922759972597369339463394025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2222589464382116376914258836073125368189761 : Int) * 1692750276922759972597369339463394025000000 = (2222589464382116376914258836073125368189761 : Int) * 1692750276922759972597369339463394025000000 := rfl
  have hBridge26 : ((q11EdgeS003G032082P08U ^ 2) + (q11EdgeS003G032082Y ^ 2)) = q11EdgeS003G032082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G032082P08AtanArgument_exact : q11EdgeS003G032082P08U / q11EdgeS003G032082Y = q11EdgeS003G032082P08AtanArgument := by
  have hBridge1 : q11EdgeS003G032082P08U = N3.frac (1374009472198716942431) (1301057368805372845000) := rfl
  have hBridge2 : q11EdgeS003G032082Y = N3.frac (115704353365000000) (260211473761074569) := rfl
  have hInt3 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (260211473761074569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9805453675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (115704353365000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1374009472198716942431 : Int) * 260211473761074569 * (9805453675000000000 : Int) = (23288296138961304109 : Int) * 1301057368805372845000 * (115704353365000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G032082P08U / q11EdgeS003G032082Y) = N3.frac (23288296138961304109) (9805453675000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G032082P08AtanArgument = N3.frac (23288296138961304109) (9805453675000000000) := rfl
  have hInt10 : (9805453675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9805453675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (23288296138961304109 : Int) * 9805453675000000000 = (23288296138961304109 : Int) * 9805453675000000000 := rfl
  have hBridge13 : (q11EdgeS003G032082P08U / q11EdgeS003G032082Y) = q11EdgeS003G032082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G032082P08LogK : Int := 0
def q11EdgeS003G032082P08LogDown : Rat := ((721832095725 : Rat) / 549755813888)
def q11EdgeS003G032082P08LogUp : Rat := ((1443664191451 : Rat) / 1099511627776)
def q11EdgeS003G032082P08LogY : Rat := ((172076281837 : Rat) / 1271587909613)
theorem q11EdgeS003G032082P08LogK_exact : logRed q11EdgeS003G032082P08LogArgument = q11EdgeS003G032082P08LogK := by
  have hBridge1 : q11EdgeS003G032082P08LogArgument = N3.frac (2222589464382116376914258836073125368189761) (1692750276922759972597369339463394025000000) := rfl
  have hInt2 : (1692750276922759972597369339463394025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-652508709418407363836391217269629736348159 : Int) * 2222589464382116376914258836073125368189761 + (856747154463528238523884315642793829859147 : Int) * 1692750276922759972597369339463394025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G032082P08LogArgument.num = (2222589464382116376914258836073125368189761 : Int) ∧ q11EdgeS003G032082P08LogArgument.den = (1692750276922759972597369339463394025000000 : Nat) := N3.canonical hInt2 (-652508709418407363836391217269629736348159) (856747154463528238523884315642793829859147) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 2222589464382116376914258836073125368189761 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2222589464382116376914258836073125368189761 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2222589464382116376914258836073125368189761 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1692750276922759972597369339463394025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1692750276922759972597369339463394025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1692750276922759972597369339463394025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (1692750276922759972597369339463394025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1692750276922759972597369339463394025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2222589464382116376914258836073125368189761 : Int) * 1 * (1692750276922759972597369339463394025000000 : Int) = (2222589464382116376914258836073125368189761 : Int) * 1692750276922759972597369339463394025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS003G032082P08LogArgument / pow2z (0 : Int)) = N3.frac (2222589464382116376914258836073125368189761) (1692750276922759972597369339463394025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1692750276922759972597369339463394025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1692750276922759972597369339463394024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (2222589464382116376914258836073125368189761 : Int) * 3 ≤ (4 : Int) * 1692750276922759972597369339463394025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 103232714544690759646700849634199995430717 rfl
  have hBridge42 : (q11EdgeS003G032082P08LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1692750276922759972597369339463394025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1692750276922759972597369339463394024999999 rfl
  have hInt45 : (2 : Int) * 1692750276922759972597369339463394025000000 ≤ (2222589464382116376914258836073125368189761 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3282267839300829185548037829292588054569283 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G032082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 140 = 0 := rfl
  have he : (Nat.log2 q11EdgeS003G032082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G032082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2222589464382116376914258836073125368189761 : Int) - (Nat.log2 1692750276922759972597369339463394025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G032082P08LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS003G032082P08LogDown_exact : rdn (q11EdgeS003G032082P08LogArgument / pow2z q11EdgeS003G032082P08LogK) = q11EdgeS003G032082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G032082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS003G032082P08LogK]
  have hBridge8 : pow2z q11EdgeS003G032082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082P08LogArgument = N3.frac (2222589464382116376914258836073125368189761) (1692750276922759972597369339463394025000000) := rfl
  have hInt10 : (1692750276922759972597369339463394025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1692750276922759972597369339463394025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2222589464382116376914258836073125368189761 : Int) * 1 * (1692750276922759972597369339463394025000000 : Int) = (2222589464382116376914258836073125368189761 : Int) * 1692750276922759972597369339463394025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082P08LogArgument / pow2z q11EdgeS003G032082P08LogK) = N3.frac (2222589464382116376914258836073125368189761) (1692750276922759972597369339463394025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1692750276922759972597369339463394025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1443664191450 : Int) * 1692750276922759972597369339463394025000000 ≤ (2222589464382116376914258836073125368189761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 108881702658916981911909371657361316401536 rfl
  have hInt18 : (2222589464382116376914258836073125368189761 : Int) * 1099511627776 < ((1443664191450 : Int)+1) * 1692750276922759972597369339463394025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1583868574263842990685459967806032708598463 rfl
  have hBridge19 : (rdn (q11EdgeS003G032082P08LogArgument / pow2z q11EdgeS003G032082P08LogK)) = N3.frac (1443664191450) 1099511627776 := root129_rdn_cert (1443664191450 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G032082P08LogDown = N3.frac (721832095725) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1443664191450 : Int) * 549755813888 = (721832095725 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G032082P08LogArgument / pow2z q11EdgeS003G032082P08LogK)) = q11EdgeS003G032082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G032082P08LogUp_exact : rup (q11EdgeS003G032082P08LogArgument / pow2z q11EdgeS003G032082P08LogK) = q11EdgeS003G032082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G032082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS003G032082P08LogK]
  have hBridge8 : pow2z q11EdgeS003G032082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082P08LogArgument = N3.frac (2222589464382116376914258836073125368189761) (1692750276922759972597369339463394025000000) := rfl
  have hInt10 : (1692750276922759972597369339463394025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1692750276922759972597369339463394025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2222589464382116376914258836073125368189761 : Int) * 1 * (1692750276922759972597369339463394025000000 : Int) = (2222589464382116376914258836073125368189761 : Int) * 1692750276922759972597369339463394025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082P08LogArgument / pow2z q11EdgeS003G032082P08LogK) = N3.frac (2222589464382116376914258836073125368189761) (1692750276922759972597369339463394025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1692750276922759972597369339463394025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1443664191451 : Int)-1) * 1692750276922759972597369339463394025000000 < (2222589464382116376914258836073125368189761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 108881702658916981911909371657361316401535 rfl
  have hInt18 : (2222589464382116376914258836073125368189761 : Int) * 1099511627776 ≤ (1443664191451 : Int) * 1692750276922759972597369339463394025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1583868574263842990685459967806032708598464 rfl
  have hBridge19 : (rup (q11EdgeS003G032082P08LogArgument / pow2z q11EdgeS003G032082P08LogK)) = N3.frac (1443664191451) 1099511627776 := root129_rup_cert (1443664191451 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G032082P08LogUp = N3.frac (1443664191451) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1443664191451 : Int) * 1099511627776 = (1443664191451 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G032082P08LogArgument / pow2z q11EdgeS003G032082P08LogK)) = q11EdgeS003G032082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G032082P08LogY_exact : logCoordinate q11EdgeS003G032082P08LogDown = q11EdgeS003G032082P08LogY := by
  have hBridge1 : q11EdgeS003G032082P08LogDown = N3.frac (721832095725) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((721832095725 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (172076281837 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G032082P08LogDown - (1 : Rat)) = N3.frac (172076281837) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((721832095725 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1271587909613 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G032082P08LogDown + (1 : Rat)) = N3.frac (1271587909613) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1271587909613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1271587909613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (172076281837 : Int) * 549755813888 * (1271587909613 : Int) = (172076281837 : Int) * 549755813888 * (1271587909613 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G032082P08LogDown - (1 : Rat)) / (q11EdgeS003G032082P08LogDown + (1 : Rat))) = N3.frac (172076281837) (1271587909613) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G032082P08LogDown = ((q11EdgeS003G032082P08LogDown - (1 : Rat)) / (q11EdgeS003G032082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G032082P08LogDown = N3.frac (172076281837) (1271587909613) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G032082P08LogY = N3.frac (172076281837) (1271587909613) := rfl
  have hInt23 : (1271587909613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1271587909613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (172076281837 : Int) * 1271587909613 = (172076281837 : Int) * 1271587909613 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G032082P08LogDown = q11EdgeS003G032082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G032082P08LogH0 : Rat := ((5504798041740141989601005994554476893987157307722654761131648538301917488328980303228716487409039419302954632912723191347156 : Rat) / 5471030027590871825322868546388115884583239148184258805782477658029889564974047200309919239581932456474466174932954067425255)
def q11EdgeS003G032082P08LogH1 : Rat := ((1140416505495561045383768340871238782135009264166847622590169403991144382728757860137722705037702629 : Rat) / 3383578981561539752781446380037607686530129584848289078438160055805494168147544176982256772315378895)
def q11EdgeS003G032082P08LogH2 : Rat := ((424070933019405978312591593193369518840471860209270247618882941078615300256 : Rat) / 2092587075327447444383041314140770899928450964330408286885949849272522286455)
def q11EdgeS003G032082P08LogH3 : Rat := ((37510784674610097913069232759088480811212448366697 : Rat) / 258833660552329412642862713942102658138227791502739)
def q11EdgeS003G032082P08LogH4 : Rat := ((18052786151551169540758580 : Rat) / 160076645375521946723167131)
def q11EdgeS003G032082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G032082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G032082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G032082P08LogP1 : Rat := ((29610246770846656094569 : Rat) / 1616935811873959057809769)
def q11EdgeS003G032082P08LogP2 : Rat := ((876766713830434824679741920126730831471295761 : Rat) / 2614481419720499117604673878203057152911391833361)
def q11EdgeS003G032082P08LogP3 : Rat := ((25961278756983466976948616462020572103497680718179911355234184822009 : Rat) / 4227448637025146352288972351799537171572628210768501589668585554085903609)
def q11EdgeS003G032082P08LogP4 : Rat := ((768719870481019592879999200036518369163466505879660416107012842585408208098734476336569121 : Rat) / 6835513094063716672285750262702237750565918353228866825127596072334331652823321569661124792556321)
def q11EdgeS003G032082P08LogP5 : Rat := ((22761985062596270109740758866432852404342964552342370396151446760306206799063129251328048216458424128382381203849 : Rat) / 11052585914324993586510845548258819968855028582190421829863591228343211242371812525878624726428146376716093282692836499849)
def q11EdgeS003G032082P08LogP6 : Rat := ((673987994697801028208734523812841569274475398433159984979124793565773449384851042439294121451805784046320483687274988555249387010796081 : Rat) / 17871321978685767594419708336524716931427827562653556414661545599005170779831899225190834102613599214496381660550351155167024142035108202039224881)
theorem q11EdgeS003G032082P08LogH6_exact : hsum (q11EdgeS003G032082P08LogY ^ 2) 6 0 = q11EdgeS003G032082P08LogH6 := by
  have hBridge1 : q11EdgeS003G032082P08LogY = N3.frac (172076281837) (1271587909613) := rfl
  have hInt2 : (1271587909613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1271587909613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1616935811873959057809769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (172076281837 : Int) * (172076281837 : Int) * (1616935811873959057809769 : Int) = (29610246770846656094569 : Int) * 1271587909613 * 1271587909613 := rfl
  have hBridge6 : (q11EdgeS003G032082P08LogY * q11EdgeS003G032082P08LogY) = N3.frac (29610246770846656094569) (1616935811873959057809769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P08LogY ^ 2) = (q11EdgeS003G032082P08LogY * q11EdgeS003G032082P08LogY) := pow_two q11EdgeS003G032082P08LogY
  have hBridge8 : (q11EdgeS003G032082P08LogY ^ 2) = N3.frac (29610246770846656094569) (1616935811873959057809769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G032082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G032082P08LogH5_exact : hsum (q11EdgeS003G032082P08LogY ^ 2) 5 1 = q11EdgeS003G032082P08LogH5 := by
  have hBridge1 : q11EdgeS003G032082P08LogY = N3.frac (172076281837) (1271587909613) := rfl
  have hInt2 : (1271587909613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1271587909613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1616935811873959057809769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (172076281837 : Int) * (172076281837 : Int) * (1616935811873959057809769 : Int) = (29610246770846656094569 : Int) * 1271587909613 * 1271587909613 := rfl
  have hBridge6 : (q11EdgeS003G032082P08LogY * q11EdgeS003G032082P08LogY) = N3.frac (29610246770846656094569) (1616935811873959057809769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P08LogY ^ 2) = (q11EdgeS003G032082P08LogY * q11EdgeS003G032082P08LogY) := pow_two q11EdgeS003G032082P08LogY
  have hBridge8 : (q11EdgeS003G032082P08LogY ^ 2) = N3.frac (29610246770846656094569) (1616935811873959057809769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1616935811873959057809769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29610246770846656094569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1616935811873959057809769 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G032082P08LogY ^ 2) * q11EdgeS003G032082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G032082P08LogY ^ 2) * q11EdgeS003G032082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G032082P08LogY ^ 2) * q11EdgeS003G032082P08LogH6)) = q11EdgeS003G032082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082P08LogY ^ 2) 5 0 q11EdgeS003G032082P08LogH6 q11EdgeS003G032082P08LogH5 q11EdgeS003G032082P08LogH6_exact hBridge32
theorem q11EdgeS003G032082P08LogH4_exact : hsum (q11EdgeS003G032082P08LogY ^ 2) 4 2 = q11EdgeS003G032082P08LogH4 := by
  have hBridge1 : q11EdgeS003G032082P08LogY = N3.frac (172076281837) (1271587909613) := rfl
  have hInt2 : (1271587909613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1271587909613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1616935811873959057809769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (172076281837 : Int) * (172076281837 : Int) * (1616935811873959057809769 : Int) = (29610246770846656094569 : Int) * 1271587909613 * 1271587909613 := rfl
  have hBridge6 : (q11EdgeS003G032082P08LogY * q11EdgeS003G032082P08LogY) = N3.frac (29610246770846656094569) (1616935811873959057809769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P08LogY ^ 2) = (q11EdgeS003G032082P08LogY * q11EdgeS003G032082P08LogY) := pow_two q11EdgeS003G032082P08LogY
  have hBridge8 : (q11EdgeS003G032082P08LogY ^ 2) = N3.frac (29610246770846656094569) (1616935811873959057809769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082P08LogH4 = N3.frac (18052786151551169540758580) (160076645375521946723167131) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1616935811873959057809769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17786293930613549635907459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29610246770846656094569 : Int) * (1 : Int) * (17786293930613549635907459 : Int) = (29610246770846656094569 : Int) * 1616935811873959057809769 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G032082P08LogY ^ 2) * q11EdgeS003G032082P08LogH5) = N3.frac (29610246770846656094569) (17786293930613549635907459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17786293930613549635907459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (160076645375521946723167131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17786293930613549635907459 + (29610246770846656094569 : Int) * 9) * (160076645375521946723167131 : Int) = (18052786151551169540758580 : Int) * 9 * 17786293930613549635907459 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G032082P08LogY ^ 2) * q11EdgeS003G032082P08LogH5)) = N3.frac (18052786151551169540758580) (160076645375521946723167131) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (160076645375521946723167131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (160076645375521946723167131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18052786151551169540758580 : Int) * 160076645375521946723167131 = (18052786151551169540758580 : Int) * 160076645375521946723167131 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G032082P08LogY ^ 2) * q11EdgeS003G032082P08LogH5)) = q11EdgeS003G032082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082P08LogY ^ 2) 4 1 q11EdgeS003G032082P08LogH5 q11EdgeS003G032082P08LogH4 q11EdgeS003G032082P08LogH5_exact hBridge32
theorem q11EdgeS003G032082P08LogH3_exact : hsum (q11EdgeS003G032082P08LogY ^ 2) 3 3 = q11EdgeS003G032082P08LogH3 := by
  have hBridge1 : q11EdgeS003G032082P08LogY = N3.frac (172076281837) (1271587909613) := rfl
  have hInt2 : (1271587909613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1271587909613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1616935811873959057809769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (172076281837 : Int) * (172076281837 : Int) * (1616935811873959057809769 : Int) = (29610246770846656094569 : Int) * 1271587909613 * 1271587909613 := rfl
  have hBridge6 : (q11EdgeS003G032082P08LogY * q11EdgeS003G032082P08LogY) = N3.frac (29610246770846656094569) (1616935811873959057809769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P08LogY ^ 2) = (q11EdgeS003G032082P08LogY * q11EdgeS003G032082P08LogY) := pow_two q11EdgeS003G032082P08LogY
  have hBridge8 : (q11EdgeS003G032082P08LogY ^ 2) = N3.frac (29610246770846656094569) (1616935811873959057809769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082P08LogH3 = N3.frac (37510784674610097913069232759088480811212448366697) (258833660552329412642862713942102658138227791502739) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082P08LogH4 = N3.frac (18052786151551169540758580) (160076645375521946723167131) := rfl
  have hInt19 : (1616935811873959057809769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (160076645375521946723167131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (258833660552329412642862713942102658138227791502739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29610246770846656094569 : Int) * (18052786151551169540758580 : Int) * (258833660552329412642862713942102658138227791502739 : Int) = (534547452848753249803130767359529648608478152020 : Int) * 1616935811873959057809769 * 160076645375521946723167131 := rfl
  have hBridge23 : ((q11EdgeS003G032082P08LogY ^ 2) * q11EdgeS003G032082P08LogH4) = N3.frac (534547452848753249803130767359529648608478152020) (258833660552329412642862713942102658138227791502739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (258833660552329412642862713942102658138227791502739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (258833660552329412642862713942102658138227791502739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 258833660552329412642862713942102658138227791502739 + (534547452848753249803130767359529648608478152020 : Int) * 7) * (258833660552329412642862713942102658138227791502739 : Int) = (37510784674610097913069232759088480811212448366697 : Int) * 7 * 258833660552329412642862713942102658138227791502739 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G032082P08LogY ^ 2) * q11EdgeS003G032082P08LogH4)) = N3.frac (37510784674610097913069232759088480811212448366697) (258833660552329412642862713942102658138227791502739) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (258833660552329412642862713942102658138227791502739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (258833660552329412642862713942102658138227791502739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (37510784674610097913069232759088480811212448366697 : Int) * 258833660552329412642862713942102658138227791502739 = (37510784674610097913069232759088480811212448366697 : Int) * 258833660552329412642862713942102658138227791502739 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G032082P08LogY ^ 2) * q11EdgeS003G032082P08LogH4)) = q11EdgeS003G032082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082P08LogY ^ 2) 3 2 q11EdgeS003G032082P08LogH4 q11EdgeS003G032082P08LogH3 q11EdgeS003G032082P08LogH4_exact hBridge32
theorem q11EdgeS003G032082P08LogH2_exact : hsum (q11EdgeS003G032082P08LogY ^ 2) 2 4 = q11EdgeS003G032082P08LogH2 := by
  have hBridge1 : q11EdgeS003G032082P08LogY = N3.frac (172076281837) (1271587909613) := rfl
  have hInt2 : (1271587909613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1271587909613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1616935811873959057809769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (172076281837 : Int) * (172076281837 : Int) * (1616935811873959057809769 : Int) = (29610246770846656094569 : Int) * 1271587909613 * 1271587909613 := rfl
  have hBridge6 : (q11EdgeS003G032082P08LogY * q11EdgeS003G032082P08LogY) = N3.frac (29610246770846656094569) (1616935811873959057809769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P08LogY ^ 2) = (q11EdgeS003G032082P08LogY * q11EdgeS003G032082P08LogY) := pow_two q11EdgeS003G032082P08LogY
  have hBridge8 : (q11EdgeS003G032082P08LogY ^ 2) = N3.frac (29610246770846656094569) (1616935811873959057809769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082P08LogH2 = N3.frac (424070933019405978312591593193369518840471860209270247618882941078615300256) (2092587075327447444383041314140770899928450964330408286885949849272522286455) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082P08LogH3 = N3.frac (37510784674610097913069232759088480811212448366697) (258833660552329412642862713942102658138227791502739) := rfl
  have hInt19 : (1616935811873959057809769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (258833660552329412642862713942102658138227791502739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (418517415065489488876608262828154179985690192866081657377189969854504457291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29610246770846656094569 : Int) * (37510784674610097913069232759088480811212448366697 : Int) * (418517415065489488876608262828154179985690192866081657377189969854504457291 : Int) = (1110703590783297887196666073043067770956333468637718048338594244822168593 : Int) * 1616935811873959057809769 * 258833660552329412642862713942102658138227791502739 := rfl
  have hBridge23 : ((q11EdgeS003G032082P08LogY ^ 2) * q11EdgeS003G032082P08LogH3) = N3.frac (1110703590783297887196666073043067770956333468637718048338594244822168593) (418517415065489488876608262828154179985690192866081657377189969854504457291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (418517415065489488876608262828154179985690192866081657377189969854504457291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2092587075327447444383041314140770899928450964330408286885949849272522286455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 418517415065489488876608262828154179985690192866081657377189969854504457291 + (1110703590783297887196666073043067770956333468637718048338594244822168593 : Int) * 5) * (2092587075327447444383041314140770899928450964330408286885949849272522286455 : Int) = (424070933019405978312591593193369518840471860209270247618882941078615300256 : Int) * 5 * 418517415065489488876608262828154179985690192866081657377189969854504457291 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G032082P08LogY ^ 2) * q11EdgeS003G032082P08LogH3)) = N3.frac (424070933019405978312591593193369518840471860209270247618882941078615300256) (2092587075327447444383041314140770899928450964330408286885949849272522286455) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2092587075327447444383041314140770899928450964330408286885949849272522286455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2092587075327447444383041314140770899928450964330408286885949849272522286455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (424070933019405978312591593193369518840471860209270247618882941078615300256 : Int) * 2092587075327447444383041314140770899928450964330408286885949849272522286455 = (424070933019405978312591593193369518840471860209270247618882941078615300256 : Int) * 2092587075327447444383041314140770899928450964330408286885949849272522286455 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G032082P08LogY ^ 2) * q11EdgeS003G032082P08LogH3)) = q11EdgeS003G032082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082P08LogY ^ 2) 2 3 q11EdgeS003G032082P08LogH3 q11EdgeS003G032082P08LogH2 q11EdgeS003G032082P08LogH3_exact hBridge32
theorem q11EdgeS003G032082P08LogH1_exact : hsum (q11EdgeS003G032082P08LogY ^ 2) 1 5 = q11EdgeS003G032082P08LogH1 := by
  have hBridge1 : q11EdgeS003G032082P08LogY = N3.frac (172076281837) (1271587909613) := rfl
  have hInt2 : (1271587909613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1271587909613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1616935811873959057809769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (172076281837 : Int) * (172076281837 : Int) * (1616935811873959057809769 : Int) = (29610246770846656094569 : Int) * 1271587909613 * 1271587909613 := rfl
  have hBridge6 : (q11EdgeS003G032082P08LogY * q11EdgeS003G032082P08LogY) = N3.frac (29610246770846656094569) (1616935811873959057809769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P08LogY ^ 2) = (q11EdgeS003G032082P08LogY * q11EdgeS003G032082P08LogY) := pow_two q11EdgeS003G032082P08LogY
  have hBridge8 : (q11EdgeS003G032082P08LogY ^ 2) = N3.frac (29610246770846656094569) (1616935811873959057809769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082P08LogH1 = N3.frac (1140416505495561045383768340871238782135009264166847622590169403991144382728757860137722705037702629) (3383578981561539752781446380037607686530129584848289078438160055805494168147544176982256772315378895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082P08LogH2 = N3.frac (424070933019405978312591593193369518840471860209270247618882941078615300256) (2092587075327447444383041314140770899928450964330408286885949849272522286455) := rfl
  have hInt19 : (1616935811873959057809769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2092587075327447444383041314140770899928450964330408286885949849272522286455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3383578981561539752781446380037607686530129584848289078438160055805494168147544176982256772315378895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29610246770846656094569 : Int) * (424070933019405978312591593193369518840471860209270247618882941078615300256 : Int) * (3383578981561539752781446380037607686530129584848289078438160055805494168147544176982256772315378895 : Int) = (12556844975047794456619547525369553291632735884084596444116052055979660012909801143637114265909664 : Int) * 1616935811873959057809769 * 2092587075327447444383041314140770899928450964330408286885949849272522286455 := rfl
  have hBridge23 : ((q11EdgeS003G032082P08LogY ^ 2) * q11EdgeS003G032082P08LogH2) = N3.frac (12556844975047794456619547525369553291632735884084596444116052055979660012909801143637114265909664) (3383578981561539752781446380037607686530129584848289078438160055805494168147544176982256772315378895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3383578981561539752781446380037607686530129584848289078438160055805494168147544176982256772315378895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3383578981561539752781446380037607686530129584848289078438160055805494168147544176982256772315378895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3383578981561539752781446380037607686530129584848289078438160055805494168147544176982256772315378895 + (12556844975047794456619547525369553291632735884084596444116052055979660012909801143637114265909664 : Int) * 3) * (3383578981561539752781446380037607686530129584848289078438160055805494168147544176982256772315378895 : Int) = (1140416505495561045383768340871238782135009264166847622590169403991144382728757860137722705037702629 : Int) * 3 * 3383578981561539752781446380037607686530129584848289078438160055805494168147544176982256772315378895 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G032082P08LogY ^ 2) * q11EdgeS003G032082P08LogH2)) = N3.frac (1140416505495561045383768340871238782135009264166847622590169403991144382728757860137722705037702629) (3383578981561539752781446380037607686530129584848289078438160055805494168147544176982256772315378895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3383578981561539752781446380037607686530129584848289078438160055805494168147544176982256772315378895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3383578981561539752781446380037607686530129584848289078438160055805494168147544176982256772315378895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1140416505495561045383768340871238782135009264166847622590169403991144382728757860137722705037702629 : Int) * 3383578981561539752781446380037607686530129584848289078438160055805494168147544176982256772315378895 = (1140416505495561045383768340871238782135009264166847622590169403991144382728757860137722705037702629 : Int) * 3383578981561539752781446380037607686530129584848289078438160055805494168147544176982256772315378895 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G032082P08LogY ^ 2) * q11EdgeS003G032082P08LogH2)) = q11EdgeS003G032082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082P08LogY ^ 2) 1 4 q11EdgeS003G032082P08LogH2 q11EdgeS003G032082P08LogH1 q11EdgeS003G032082P08LogH2_exact hBridge32
theorem q11EdgeS003G032082P08LogH0_exact : hsum (q11EdgeS003G032082P08LogY ^ 2) 0 6 = q11EdgeS003G032082P08LogH0 := by
  have hBridge1 : q11EdgeS003G032082P08LogY = N3.frac (172076281837) (1271587909613) := rfl
  have hInt2 : (1271587909613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1271587909613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1616935811873959057809769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (172076281837 : Int) * (172076281837 : Int) * (1616935811873959057809769 : Int) = (29610246770846656094569 : Int) * 1271587909613 * 1271587909613 := rfl
  have hBridge6 : (q11EdgeS003G032082P08LogY * q11EdgeS003G032082P08LogY) = N3.frac (29610246770846656094569) (1616935811873959057809769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P08LogY ^ 2) = (q11EdgeS003G032082P08LogY * q11EdgeS003G032082P08LogY) := pow_two q11EdgeS003G032082P08LogY
  have hBridge8 : (q11EdgeS003G032082P08LogY ^ 2) = N3.frac (29610246770846656094569) (1616935811873959057809769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082P08LogH0 = N3.frac (5504798041740141989601005994554476893987157307722654761131648538301917488328980303228716487409039419302954632912723191347156) (5471030027590871825322868546388115884583239148184258805782477658029889564974047200309919239581932456474466174932954067425255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082P08LogH1 = N3.frac (1140416505495561045383768340871238782135009264166847622590169403991144382728757860137722705037702629) (3383578981561539752781446380037607686530129584848289078438160055805494168147544176982256772315378895) := rfl
  have hInt19 : (1616935811873959057809769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3383578981561539752781446380037607686530129584848289078438160055805494168147544176982256772315378895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5471030027590871825322868546388115884583239148184258805782477658029889564974047200309919239581932456474466174932954067425255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29610246770846656094569 : Int) * (1140416505495561045383768340871238782135009264166847622590169403991144382728757860137722705037702629 : Int) * (5471030027590871825322868546388115884583239148184258805782477658029889564974047200309919239581932456474466174932954067425255 : Int) = (33768014149270164278137448166361009403918159538395955349170880272027923354933102918797247827106962828488457979769123921901 : Int) * 1616935811873959057809769 * 3383578981561539752781446380037607686530129584848289078438160055805494168147544176982256772315378895 := rfl
  have hBridge23 : ((q11EdgeS003G032082P08LogY ^ 2) * q11EdgeS003G032082P08LogH1) = N3.frac (33768014149270164278137448166361009403918159538395955349170880272027923354933102918797247827106962828488457979769123921901) (5471030027590871825322868546388115884583239148184258805782477658029889564974047200309919239581932456474466174932954067425255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5471030027590871825322868546388115884583239148184258805782477658029889564974047200309919239581932456474466174932954067425255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5471030027590871825322868546388115884583239148184258805782477658029889564974047200309919239581932456474466174932954067425255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5471030027590871825322868546388115884583239148184258805782477658029889564974047200309919239581932456474466174932954067425255 + (33768014149270164278137448166361009403918159538395955349170880272027923354933102918797247827106962828488457979769123921901 : Int) * 1) * (5471030027590871825322868546388115884583239148184258805782477658029889564974047200309919239581932456474466174932954067425255 : Int) = (5504798041740141989601005994554476893987157307722654761131648538301917488328980303228716487409039419302954632912723191347156 : Int) * 1 * 5471030027590871825322868546388115884583239148184258805782477658029889564974047200309919239581932456474466174932954067425255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G032082P08LogY ^ 2) * q11EdgeS003G032082P08LogH1)) = N3.frac (5504798041740141989601005994554476893987157307722654761131648538301917488328980303228716487409039419302954632912723191347156) (5471030027590871825322868546388115884583239148184258805782477658029889564974047200309919239581932456474466174932954067425255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5471030027590871825322868546388115884583239148184258805782477658029889564974047200309919239581932456474466174932954067425255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5471030027590871825322868546388115884583239148184258805782477658029889564974047200309919239581932456474466174932954067425255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5504798041740141989601005994554476893987157307722654761131648538301917488328980303228716487409039419302954632912723191347156 : Int) * 5471030027590871825322868546388115884583239148184258805782477658029889564974047200309919239581932456474466174932954067425255 = (5504798041740141989601005994554476893987157307722654761131648538301917488328980303228716487409039419302954632912723191347156 : Int) * 5471030027590871825322868546388115884583239148184258805782477658029889564974047200309919239581932456474466174932954067425255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G032082P08LogY ^ 2) * q11EdgeS003G032082P08LogH1)) = q11EdgeS003G032082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082P08LogY ^ 2) 0 5 q11EdgeS003G032082P08LogH1 q11EdgeS003G032082P08LogH0 q11EdgeS003G032082P08LogH1_exact hBridge32
theorem q11EdgeS003G032082P08LogP0_exact : (q11EdgeS003G032082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G032082P08LogP0 := by
  have hBridge1 : q11EdgeS003G032082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G032082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G032082P08LogP1_exact : (q11EdgeS003G032082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G032082P08LogP1 := by
  have hBridge1 : q11EdgeS003G032082P08LogP1 = N3.frac (29610246770846656094569) (1616935811873959057809769) := rfl
  have hBridge2 : q11EdgeS003G032082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G032082P08LogY = N3.frac (172076281837) (1271587909613) := rfl
  have hInt4 : (1271587909613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1271587909613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1616935811873959057809769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (172076281837 : Int) * (172076281837 : Int) * (1616935811873959057809769 : Int) = (29610246770846656094569 : Int) * 1271587909613 * 1271587909613 := rfl
  have hBridge8 : (q11EdgeS003G032082P08LogY * q11EdgeS003G032082P08LogY) = N3.frac (29610246770846656094569) (1616935811873959057809769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P08LogY ^ 2) = (q11EdgeS003G032082P08LogY * q11EdgeS003G032082P08LogY) := pow_two q11EdgeS003G032082P08LogY
  have hBridge10 : (q11EdgeS003G032082P08LogY ^ 2) = N3.frac (29610246770846656094569) (1616935811873959057809769) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1616935811873959057809769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1616935811873959057809769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (29610246770846656094569 : Int) * (1616935811873959057809769 : Int) = (29610246770846656094569 : Int) * 1 * 1616935811873959057809769 := rfl
  have hBridge15 : (q11EdgeS003G032082P08LogP0 * (q11EdgeS003G032082P08LogY ^ 2)) = N3.frac (29610246770846656094569) (1616935811873959057809769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1616935811873959057809769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1616935811873959057809769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29610246770846656094569 : Int) * 1616935811873959057809769 = (29610246770846656094569 : Int) * 1616935811873959057809769 := rfl
  have hBridge19 : (q11EdgeS003G032082P08LogP0 * (q11EdgeS003G032082P08LogY ^ 2)) = q11EdgeS003G032082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P08LogY ^ 2) 0 q11EdgeS003G032082P08LogP0 q11EdgeS003G032082P08LogP1 q11EdgeS003G032082P08LogP0_exact hBridge19
theorem q11EdgeS003G032082P08LogP2_exact : (q11EdgeS003G032082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G032082P08LogP2 := by
  have hBridge1 : q11EdgeS003G032082P08LogP2 = N3.frac (876766713830434824679741920126730831471295761) (2614481419720499117604673878203057152911391833361) := rfl
  have hBridge2 : q11EdgeS003G032082P08LogP1 = N3.frac (29610246770846656094569) (1616935811873959057809769) := rfl
  have hBridge3 : q11EdgeS003G032082P08LogY = N3.frac (172076281837) (1271587909613) := rfl
  have hInt4 : (1271587909613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1271587909613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1616935811873959057809769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (172076281837 : Int) * (172076281837 : Int) * (1616935811873959057809769 : Int) = (29610246770846656094569 : Int) * 1271587909613 * 1271587909613 := rfl
  have hBridge8 : (q11EdgeS003G032082P08LogY * q11EdgeS003G032082P08LogY) = N3.frac (29610246770846656094569) (1616935811873959057809769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P08LogY ^ 2) = (q11EdgeS003G032082P08LogY * q11EdgeS003G032082P08LogY) := pow_two q11EdgeS003G032082P08LogY
  have hBridge10 : (q11EdgeS003G032082P08LogY ^ 2) = N3.frac (29610246770846656094569) (1616935811873959057809769) := hBridge9.trans hBridge8
  have hInt11 : (1616935811873959057809769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1616935811873959057809769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2614481419720499117604673878203057152911391833361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29610246770846656094569 : Int) * (29610246770846656094569 : Int) * (2614481419720499117604673878203057152911391833361 : Int) = (876766713830434824679741920126730831471295761 : Int) * 1616935811873959057809769 * 1616935811873959057809769 := rfl
  have hBridge15 : (q11EdgeS003G032082P08LogP1 * (q11EdgeS003G032082P08LogY ^ 2)) = N3.frac (876766713830434824679741920126730831471295761) (2614481419720499117604673878203057152911391833361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2614481419720499117604673878203057152911391833361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2614481419720499117604673878203057152911391833361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (876766713830434824679741920126730831471295761 : Int) * 2614481419720499117604673878203057152911391833361 = (876766713830434824679741920126730831471295761 : Int) * 2614481419720499117604673878203057152911391833361 := rfl
  have hBridge19 : (q11EdgeS003G032082P08LogP1 * (q11EdgeS003G032082P08LogY ^ 2)) = q11EdgeS003G032082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P08LogY ^ 2) 1 q11EdgeS003G032082P08LogP1 q11EdgeS003G032082P08LogP2 q11EdgeS003G032082P08LogP1_exact hBridge19
theorem q11EdgeS003G032082P08LogP3_exact : (q11EdgeS003G032082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G032082P08LogP3 := by
  have hBridge1 : q11EdgeS003G032082P08LogP3 = N3.frac (25961278756983466976948616462020572103497680718179911355234184822009) (4227448637025146352288972351799537171572628210768501589668585554085903609) := rfl
  have hBridge2 : q11EdgeS003G032082P08LogP2 = N3.frac (876766713830434824679741920126730831471295761) (2614481419720499117604673878203057152911391833361) := rfl
  have hBridge3 : q11EdgeS003G032082P08LogY = N3.frac (172076281837) (1271587909613) := rfl
  have hInt4 : (1271587909613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1271587909613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1616935811873959057809769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (172076281837 : Int) * (172076281837 : Int) * (1616935811873959057809769 : Int) = (29610246770846656094569 : Int) * 1271587909613 * 1271587909613 := rfl
  have hBridge8 : (q11EdgeS003G032082P08LogY * q11EdgeS003G032082P08LogY) = N3.frac (29610246770846656094569) (1616935811873959057809769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P08LogY ^ 2) = (q11EdgeS003G032082P08LogY * q11EdgeS003G032082P08LogY) := pow_two q11EdgeS003G032082P08LogY
  have hBridge10 : (q11EdgeS003G032082P08LogY ^ 2) = N3.frac (29610246770846656094569) (1616935811873959057809769) := hBridge9.trans hBridge8
  have hInt11 : (2614481419720499117604673878203057152911391833361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1616935811873959057809769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4227448637025146352288972351799537171572628210768501589668585554085903609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (876766713830434824679741920126730831471295761 : Int) * (29610246770846656094569 : Int) * (4227448637025146352288972351799537171572628210768501589668585554085903609 : Int) = (25961278756983466976948616462020572103497680718179911355234184822009 : Int) * 2614481419720499117604673878203057152911391833361 * 1616935811873959057809769 := rfl
  have hBridge15 : (q11EdgeS003G032082P08LogP2 * (q11EdgeS003G032082P08LogY ^ 2)) = N3.frac (25961278756983466976948616462020572103497680718179911355234184822009) (4227448637025146352288972351799537171572628210768501589668585554085903609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4227448637025146352288972351799537171572628210768501589668585554085903609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4227448637025146352288972351799537171572628210768501589668585554085903609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25961278756983466976948616462020572103497680718179911355234184822009 : Int) * 4227448637025146352288972351799537171572628210768501589668585554085903609 = (25961278756983466976948616462020572103497680718179911355234184822009 : Int) * 4227448637025146352288972351799537171572628210768501589668585554085903609 := rfl
  have hBridge19 : (q11EdgeS003G032082P08LogP2 * (q11EdgeS003G032082P08LogY ^ 2)) = q11EdgeS003G032082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P08LogY ^ 2) 2 q11EdgeS003G032082P08LogP2 q11EdgeS003G032082P08LogP3 q11EdgeS003G032082P08LogP2_exact hBridge19
theorem q11EdgeS003G032082P08LogP4_exact : (q11EdgeS003G032082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G032082P08LogP4 := by
  have hBridge1 : q11EdgeS003G032082P08LogP4 = N3.frac (768719870481019592879999200036518369163466505879660416107012842585408208098734476336569121) (6835513094063716672285750262702237750565918353228866825127596072334331652823321569661124792556321) := rfl
  have hBridge2 : q11EdgeS003G032082P08LogP3 = N3.frac (25961278756983466976948616462020572103497680718179911355234184822009) (4227448637025146352288972351799537171572628210768501589668585554085903609) := rfl
  have hBridge3 : q11EdgeS003G032082P08LogY = N3.frac (172076281837) (1271587909613) := rfl
  have hInt4 : (1271587909613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1271587909613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1616935811873959057809769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (172076281837 : Int) * (172076281837 : Int) * (1616935811873959057809769 : Int) = (29610246770846656094569 : Int) * 1271587909613 * 1271587909613 := rfl
  have hBridge8 : (q11EdgeS003G032082P08LogY * q11EdgeS003G032082P08LogY) = N3.frac (29610246770846656094569) (1616935811873959057809769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P08LogY ^ 2) = (q11EdgeS003G032082P08LogY * q11EdgeS003G032082P08LogY) := pow_two q11EdgeS003G032082P08LogY
  have hBridge10 : (q11EdgeS003G032082P08LogY ^ 2) = N3.frac (29610246770846656094569) (1616935811873959057809769) := hBridge9.trans hBridge8
  have hInt11 : (4227448637025146352288972351799537171572628210768501589668585554085903609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1616935811873959057809769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6835513094063716672285750262702237750565918353228866825127596072334331652823321569661124792556321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25961278756983466976948616462020572103497680718179911355234184822009 : Int) * (29610246770846656094569 : Int) * (6835513094063716672285750262702237750565918353228866825127596072334331652823321569661124792556321 : Int) = (768719870481019592879999200036518369163466505879660416107012842585408208098734476336569121 : Int) * 4227448637025146352288972351799537171572628210768501589668585554085903609 * 1616935811873959057809769 := rfl
  have hBridge15 : (q11EdgeS003G032082P08LogP3 * (q11EdgeS003G032082P08LogY ^ 2)) = N3.frac (768719870481019592879999200036518369163466505879660416107012842585408208098734476336569121) (6835513094063716672285750262702237750565918353228866825127596072334331652823321569661124792556321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6835513094063716672285750262702237750565918353228866825127596072334331652823321569661124792556321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6835513094063716672285750262702237750565918353228866825127596072334331652823321569661124792556321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (768719870481019592879999200036518369163466505879660416107012842585408208098734476336569121 : Int) * 6835513094063716672285750262702237750565918353228866825127596072334331652823321569661124792556321 = (768719870481019592879999200036518369163466505879660416107012842585408208098734476336569121 : Int) * 6835513094063716672285750262702237750565918353228866825127596072334331652823321569661124792556321 := rfl
  have hBridge19 : (q11EdgeS003G032082P08LogP3 * (q11EdgeS003G032082P08LogY ^ 2)) = q11EdgeS003G032082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P08LogY ^ 2) 3 q11EdgeS003G032082P08LogP3 q11EdgeS003G032082P08LogP4 q11EdgeS003G032082P08LogP3_exact hBridge19
theorem q11EdgeS003G032082P08LogP5_exact : (q11EdgeS003G032082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G032082P08LogP5 := by
  have hBridge1 : q11EdgeS003G032082P08LogP5 = N3.frac (22761985062596270109740758866432852404342964552342370396151446760306206799063129251328048216458424128382381203849) (11052585914324993586510845548258819968855028582190421829863591228343211242371812525878624726428146376716093282692836499849) := rfl
  have hBridge2 : q11EdgeS003G032082P08LogP4 = N3.frac (768719870481019592879999200036518369163466505879660416107012842585408208098734476336569121) (6835513094063716672285750262702237750565918353228866825127596072334331652823321569661124792556321) := rfl
  have hBridge3 : q11EdgeS003G032082P08LogY = N3.frac (172076281837) (1271587909613) := rfl
  have hInt4 : (1271587909613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1271587909613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1616935811873959057809769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (172076281837 : Int) * (172076281837 : Int) * (1616935811873959057809769 : Int) = (29610246770846656094569 : Int) * 1271587909613 * 1271587909613 := rfl
  have hBridge8 : (q11EdgeS003G032082P08LogY * q11EdgeS003G032082P08LogY) = N3.frac (29610246770846656094569) (1616935811873959057809769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P08LogY ^ 2) = (q11EdgeS003G032082P08LogY * q11EdgeS003G032082P08LogY) := pow_two q11EdgeS003G032082P08LogY
  have hBridge10 : (q11EdgeS003G032082P08LogY ^ 2) = N3.frac (29610246770846656094569) (1616935811873959057809769) := hBridge9.trans hBridge8
  have hInt11 : (6835513094063716672285750262702237750565918353228866825127596072334331652823321569661124792556321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1616935811873959057809769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11052585914324993586510845548258819968855028582190421829863591228343211242371812525878624726428146376716093282692836499849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (768719870481019592879999200036518369163466505879660416107012842585408208098734476336569121 : Int) * (29610246770846656094569 : Int) * (11052585914324993586510845548258819968855028582190421829863591228343211242371812525878624726428146376716093282692836499849 : Int) = (22761985062596270109740758866432852404342964552342370396151446760306206799063129251328048216458424128382381203849 : Int) * 6835513094063716672285750262702237750565918353228866825127596072334331652823321569661124792556321 * 1616935811873959057809769 := rfl
  have hBridge15 : (q11EdgeS003G032082P08LogP4 * (q11EdgeS003G032082P08LogY ^ 2)) = N3.frac (22761985062596270109740758866432852404342964552342370396151446760306206799063129251328048216458424128382381203849) (11052585914324993586510845548258819968855028582190421829863591228343211242371812525878624726428146376716093282692836499849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11052585914324993586510845548258819968855028582190421829863591228343211242371812525878624726428146376716093282692836499849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11052585914324993586510845548258819968855028582190421829863591228343211242371812525878624726428146376716093282692836499849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22761985062596270109740758866432852404342964552342370396151446760306206799063129251328048216458424128382381203849 : Int) * 11052585914324993586510845548258819968855028582190421829863591228343211242371812525878624726428146376716093282692836499849 = (22761985062596270109740758866432852404342964552342370396151446760306206799063129251328048216458424128382381203849 : Int) * 11052585914324993586510845548258819968855028582190421829863591228343211242371812525878624726428146376716093282692836499849 := rfl
  have hBridge19 : (q11EdgeS003G032082P08LogP4 * (q11EdgeS003G032082P08LogY ^ 2)) = q11EdgeS003G032082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P08LogY ^ 2) 4 q11EdgeS003G032082P08LogP4 q11EdgeS003G032082P08LogP5 q11EdgeS003G032082P08LogP4_exact hBridge19
theorem q11EdgeS003G032082P08LogP6_exact : (q11EdgeS003G032082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G032082P08LogP6 := by
  have hBridge1 : q11EdgeS003G032082P08LogP6 = N3.frac (673987994697801028208734523812841569274475398433159984979124793565773449384851042439294121451805784046320483687274988555249387010796081) (17871321978685767594419708336524716931427827562653556414661545599005170779831899225190834102613599214496381660550351155167024142035108202039224881) := rfl
  have hBridge2 : q11EdgeS003G032082P08LogP5 = N3.frac (22761985062596270109740758866432852404342964552342370396151446760306206799063129251328048216458424128382381203849) (11052585914324993586510845548258819968855028582190421829863591228343211242371812525878624726428146376716093282692836499849) := rfl
  have hBridge3 : q11EdgeS003G032082P08LogY = N3.frac (172076281837) (1271587909613) := rfl
  have hInt4 : (1271587909613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1271587909613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1616935811873959057809769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (172076281837 : Int) * (172076281837 : Int) * (1616935811873959057809769 : Int) = (29610246770846656094569 : Int) * 1271587909613 * 1271587909613 := rfl
  have hBridge8 : (q11EdgeS003G032082P08LogY * q11EdgeS003G032082P08LogY) = N3.frac (29610246770846656094569) (1616935811873959057809769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P08LogY ^ 2) = (q11EdgeS003G032082P08LogY * q11EdgeS003G032082P08LogY) := pow_two q11EdgeS003G032082P08LogY
  have hBridge10 : (q11EdgeS003G032082P08LogY ^ 2) = N3.frac (29610246770846656094569) (1616935811873959057809769) := hBridge9.trans hBridge8
  have hInt11 : (11052585914324993586510845548258819968855028582190421829863591228343211242371812525878624726428146376716093282692836499849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1616935811873959057809769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17871321978685767594419708336524716931427827562653556414661545599005170779831899225190834102613599214496381660550351155167024142035108202039224881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22761985062596270109740758866432852404342964552342370396151446760306206799063129251328048216458424128382381203849 : Int) * (29610246770846656094569 : Int) * (17871321978685767594419708336524716931427827562653556414661545599005170779831899225190834102613599214496381660550351155167024142035108202039224881 : Int) = (673987994697801028208734523812841569274475398433159984979124793565773449384851042439294121451805784046320483687274988555249387010796081 : Int) * 11052585914324993586510845548258819968855028582190421829863591228343211242371812525878624726428146376716093282692836499849 * 1616935811873959057809769 := rfl
  have hBridge15 : (q11EdgeS003G032082P08LogP5 * (q11EdgeS003G032082P08LogY ^ 2)) = N3.frac (673987994697801028208734523812841569274475398433159984979124793565773449384851042439294121451805784046320483687274988555249387010796081) (17871321978685767594419708336524716931427827562653556414661545599005170779831899225190834102613599214496381660550351155167024142035108202039224881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17871321978685767594419708336524716931427827562653556414661545599005170779831899225190834102613599214496381660550351155167024142035108202039224881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17871321978685767594419708336524716931427827562653556414661545599005170779831899225190834102613599214496381660550351155167024142035108202039224881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (673987994697801028208734523812841569274475398433159984979124793565773449384851042439294121451805784046320483687274988555249387010796081 : Int) * 17871321978685767594419708336524716931427827562653556414661545599005170779831899225190834102613599214496381660550351155167024142035108202039224881 = (673987994697801028208734523812841569274475398433159984979124793565773449384851042439294121451805784046320483687274988555249387010796081 : Int) * 17871321978685767594419708336524716931427827562653556414661545599005170779831899225190834102613599214496381660550351155167024142035108202039224881 := rfl
  have hBridge19 : (q11EdgeS003G032082P08LogP5 * (q11EdgeS003G032082P08LogY ^ 2)) = q11EdgeS003G032082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P08LogY ^ 2) 5 q11EdgeS003G032082P08LogP5 q11EdgeS003G032082P08LogP6 q11EdgeS003G032082P08LogP5_exact hBridge19
def q11EdgeS003G032082P08LogPositive : QI := ⟨((299417195083 : Rat) / 1099511627776), ((299417195107 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G032082P08LogPositive_exact : logPos q11EdgeS003G032082P08LogArgument q11EdgeS003G032082P08LogK = q11EdgeS003G032082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G032082P08LogArgument q11EdgeS003G032082P08LogK q11EdgeS003G032082P08LogDown q11EdgeS003G032082P08LogUp q11EdgeS003G032082P08LogY q11EdgeS003G032082P08LogH0 q11EdgeS003G032082P08LogP6 q11EdgeS003G032082P08LogPositive
    q11EdgeS003G032082P08LogDown_exact q11EdgeS003G032082P08LogUp_exact q11EdgeS003G032082P08LogY_exact q11EdgeS003G032082P08LogH0_exact q11EdgeS003G032082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082P08LogDown = N3.frac (721832095725) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G032082P08LogUp = N3.frac (1443664191451) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G032082P08LogY = N3.frac (172076281837) (1271587909613) := rfl
  have hBridge7 : q11EdgeS003G032082P08LogH0 = N3.frac (5504798041740141989601005994554476893987157307722654761131648538301917488328980303228716487409039419302954632912723191347156) (5471030027590871825322868546388115884583239148184258805782477658029889564974047200309919239581932456474466174932954067425255) := rfl
  have hBridge8 : q11EdgeS003G032082P08LogP6 = N3.frac (673987994697801028208734523812841569274475398433159984979124793565773449384851042439294121451805784046320483687274988555249387010796081) (17871321978685767594419708336524716931427827562653556414661545599005170779831899225190834102613599214496381660550351155167024142035108202039224881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (721832095725 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 721832095724 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G032082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1271587909613 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1271587909612 rfl
  have hInt15 : (0 : Int) * 1271587909613 ≤ (172076281837 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 172076281837 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G032082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1271587909613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5471030027590871825322868546388115884583239148184258805782477658029889564974047200309919239581932456474466174932954067425255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6956895636214230418762524093706452199062801442136088399396728521958103135798590622038485291608840020371324551093071043024225862573476315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (172076281837 : Int) * (5504798041740141989601005994554476893987157307722654761131648538301917488328980303228716487409039419302954632912723191347156 : Int) * (6956895636214230418762524093706452199062801442136088399396728521958103135798590622038485291608840020371324551093071043024225862573476315 : Int) = (947245179286242362918980630697682653259838451542137677306339466937269843119216772833206339359166529017418039499914632097419295564405572 : Int) * 1271587909613 * 5471030027590871825322868546388115884583239148184258805782477658029889564974047200309919239581932456474466174932954067425255 := rfl
  have hBridge21 : (q11EdgeS003G032082P08LogY * q11EdgeS003G032082P08LogH0) = N3.frac (947245179286242362918980630697682653259838451542137677306339466937269843119216772833206339359166529017418039499914632097419295564405572) (6956895636214230418762524093706452199062801442136088399396728521958103135798590622038485291608840020371324551093071043024225862573476315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (6956895636214230418762524093706452199062801442136088399396728521958103135798590622038485291608840020371324551093071043024225862573476315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6956895636214230418762524093706452199062801442136088399396728521958103135798590622038485291608840020371324551093071043024225862573476315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (947245179286242362918980630697682653259838451542137677306339466937269843119216772833206339359166529017418039499914632097419295564405572 : Int) * (6956895636214230418762524093706452199062801442136088399396728521958103135798590622038485291608840020371324551093071043024225862573476315 : Int) = (1894490358572484725837961261395365306519676903084275354612678933874539686238433545666412678718333058034836078999829264194838591128811144 : Int) * 1 * 6956895636214230418762524093706452199062801442136088399396728521958103135798590622038485291608840020371324551093071043024225862573476315 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G032082P08LogY * q11EdgeS003G032082P08LogH0)) = N3.frac (1894490358572484725837961261395365306519676903084275354612678933874539686238433545666412678718333058034836078999829264194838591128811144) (6956895636214230418762524093706452199062801442136088399396728521958103135798590622038485291608840020371324551093071043024225862573476315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1271587909613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17871321978685767594419708336524716931427827562653556414661545599005170779831899225190834102613599214496381660550351155167024142035108202039224881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (22724956956897898156382492527410614339940859113772460588639641793134665044304513795296087087550299365027632762291450772531936032640328042287328830261608681053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (172076281837 : Int) * (673987994697801028208734523812841569274475398433159984979124793565773449384851042439294121451805784046320483687274988555249387010796081 : Int) * (22724956956897898156382492527410614339940859113772460588639641793134665044304513795296087087550299365027632762291450772531936032640328042287328830261608681053 : Int) = (115977348130373271374194589184730513714303988271107305781778564539218476273239282257047223206278239708141401813797691901154042965091233395891080797 : Int) * 1271587909613 * 17871321978685767594419708336524716931427827562653556414661545599005170779831899225190834102613599214496381660550351155167024142035108202039224881 := rfl
  have hBridge31 : (q11EdgeS003G032082P08LogY * q11EdgeS003G032082P08LogP6) = N3.frac (115977348130373271374194589184730513714303988271107305781778564539218476273239282257047223206278239708141401813797691901154042965091233395891080797) (22724956956897898156382492527410614339940859113772460588639641793134665044304513795296087087550299365027632762291450772531936032640328042287328830261608681053) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1271587909613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1271587909613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1616935811873959057809769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (172076281837 : Int) * (172076281837 : Int) * (1616935811873959057809769 : Int) = (29610246770846656094569 : Int) * 1271587909613 * 1271587909613 := rfl
  have hBridge36 : (q11EdgeS003G032082P08LogY * q11EdgeS003G032082P08LogY) = N3.frac (29610246770846656094569) (1616935811873959057809769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G032082P08LogY ^ 2) = (q11EdgeS003G032082P08LogY * q11EdgeS003G032082P08LogY) := pow_two q11EdgeS003G032082P08LogY
  have hBridge38 : (q11EdgeS003G032082P08LogY ^ 2) = N3.frac (29610246770846656094569) (1616935811873959057809769) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1616935811873959057809769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1616935811873959057809769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1616935811873959057809769 - (29610246770846656094569 : Int) * 1) * (1616935811873959057809769 : Int) = (1587325565103112401715200 : Int) * 1 * 1616935811873959057809769 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G032082P08LogY ^ 2)) = N3.frac (1587325565103112401715200) (1616935811873959057809769) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (22724956956897898156382492527410614339940859113772460588639641793134665044304513795296087087550299365027632762291450772531936032640328042287328830261608681053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1616935811873959057809769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (22308804640640666622291825789363563807362085407833194635791894939988959634449678909036762043282455535421053698477169554619381160906307647573063623573399142400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1587325565103112401715200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (115977348130373271374194589184730513714303988271107305781778564539218476273239282257047223206278239708141401813797691901154042965091233395891080797 : Int) * 1616935811873959057809769 * (22308804640640666622291825789363563807362085407833194635791894939988959634449678909036762043282455535421053698477169554619381160906307647573063623573399142400 : Int) = (115977348130373271374194589184730513714303988271107305781778564539218476273239282257047223206278239708141401813797691901154042965091233395891080797 : Int) * 22724956956897898156382492527410614339940859113772460588639641793134665044304513795296087087550299365027632762291450772531936032640328042287328830261608681053 * (1587325565103112401715200 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G032082P08LogY * q11EdgeS003G032082P08LogP6) / ((1 : Rat) - (q11EdgeS003G032082P08LogY ^ 2))) = N3.frac (115977348130373271374194589184730513714303988271107305781778564539218476273239282257047223206278239708141401813797691901154042965091233395891080797) (22308804640640666622291825789363563807362085407833194635791894939988959634449678909036762043282455535421053698477169554619381160906307647573063623573399142400) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (22308804640640666622291825789363563807362085407833194635791894939988959634449678909036762043282455535421053698477169554619381160906307647573063623573399142400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (11154402320320333311145912894681781903681042703916597317895947469994479817224839454518381021641227767710526849238584777309690580453153823786531811786699571200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (115977348130373271374194589184730513714303988271107305781778564539218476273239282257047223206278239708141401813797691901154042965091233395891080797 : Int) * (11154402320320333311145912894681781903681042703916597317895947469994479817224839454518381021641227767710526849238584777309690580453153823786531811786699571200 : Int) = (115977348130373271374194589184730513714303988271107305781778564539218476273239282257047223206278239708141401813797691901154042965091233395891080797 : Int) * 1 * 22308804640640666622291825789363563807362085407833194635791894939988959634449678909036762043282455535421053698477169554619381160906307647573063623573399142400 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G032082P08LogY * q11EdgeS003G032082P08LogP6) / ((1 : Rat) - (q11EdgeS003G032082P08LogY ^ 2)))) = N3.frac (115977348130373271374194589184730513714303988271107305781778564539218476273239282257047223206278239708141401813797691901154042965091233395891080797) (11154402320320333311145912894681781903681042703916597317895947469994479817224839454518381021641227767710526849238584777309690580453153823786531811786699571200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS003G032082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS003G032082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS003G032082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G032082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1443664191451 : Int) * 549755813888 - (721832095725 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS003G032082P08LogUp - q11EdgeS003G032082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1443664191450 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (721832095725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1443664191450 : Int) = (1 : Int) * 1099511627776 * (721832095725 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G032082P08LogUp - q11EdgeS003G032082P08LogDown) / q11EdgeS003G032082P08LogDown) = N3.frac (1) (1443664191450) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (6956895636214230418762524093706452199062801442136088399396728521958103135798590622038485291608840020371324551093071043024225862573476315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (11154402320320333311145912894681781903681042703916597317895947469994479817224839454518381021641227767710526849238584777309690580453153823786531811786699571200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (368095276570570999267815125524498802821474409229247711490566266509817833968419701999106573714160516334447386024873297651219789154954076184955549788961085849600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1894490358572484725837961261395365306519676903084275354612678933874539686238433545666412678718333058034836078999829264194838591128811144 : Int) * 11154402320320333311145912894681781903681042703916597317895947469994479817224839454518381021641227767710526849238584777309690580453153823786531811786699571200 - (115977348130373271374194589184730513714303988271107305781778564539218476273239282257047223206278239708141401813797691901154042965091233395891080797 : Int) * 6956895636214230418762524093706452199062801442136088399396728521958103135798590622038485291608840020371324551093071043024225862573476315) * (368095276570570999267815125524498802821474409229247711490566266509817833968419701999106573714160516334447386024873297651219789154954076184955549788961085849600 : Int) = (100239099296288326238141391870002609292887857880194892597729552346571801707080998480142908076853312481640526120690824224985318649569088769451787221559676806659 : Int) * 6956895636214230418762524093706452199062801442136088399396728521958103135798590622038485291608840020371324551093071043024225862573476315 * 11154402320320333311145912894681781903681042703916597317895947469994479817224839454518381021641227767710526849238584777309690580453153823786531811786699571200 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G032082P08LogY * q11EdgeS003G032082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G032082P08LogY * q11EdgeS003G032082P08LogP6) / ((1 : Rat) - (q11EdgeS003G032082P08LogY ^ 2))))) = N3.frac (100239099296288326238141391870002609292887857880194892597729552346571801707080998480142908076853312481640526120690824224985318649569088769451787221559676806659) (368095276570570999267815125524498802821474409229247711490566266509817833968419701999106573714160516334447386024873297651219789154954076184955549788961085849600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G032082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (368095276570570999267815125524498802821474409229247711490566266509817833968419701999106573714160516334447386024873297651219789154954076184955549788961085849600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (368095276570570999267815125524498802821474409229247711490566266509817833968419701999106573714160516334447386024873297651219789154954076184955549788961085849600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((100239099296288326238141391870002609292887857880194892597729552346571801707080998480142908076853312481640526120690824224985318649569088769451787221559676806659 : Int) * 1 + (0 : Int) * 368095276570570999267815125524498802821474409229247711490566266509817833968419701999106573714160516334447386024873297651219789154954076184955549788961085849600) * (368095276570570999267815125524498802821474409229247711490566266509817833968419701999106573714160516334447386024873297651219789154954076184955549788961085849600 : Int) = (100239099296288326238141391870002609292887857880194892597729552346571801707080998480142908076853312481640526120690824224985318649569088769451787221559676806659 : Int) * 368095276570570999267815125524498802821474409229247711490566266509817833968419701999106573714160516334447386024873297651219789154954076184955549788961085849600 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G032082P08LogY * q11EdgeS003G032082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G032082P08LogY * q11EdgeS003G032082P08LogP6) / ((1 : Rat) - (q11EdgeS003G032082P08LogY ^ 2))))) + ((q11EdgeS003G032082P08LogK : Rat) * L2.lo)) = N3.frac (100239099296288326238141391870002609292887857880194892597729552346571801707080998480142908076853312481640526120690824224985318649569088769451787221559676806659) (368095276570570999267815125524498802821474409229247711490566266509817833968419701999106573714160516334447386024873297651219789154954076184955549788961085849600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (6956895636214230418762524093706452199062801442136088399396728521958103135798590622038485291608840020371324551093071043024225862573476315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (11154402320320333311145912894681781903681042703916597317895947469994479817224839454518381021641227767710526849238584777309690580453153823786531811786699571200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (368095276570570999267815125524498802821474409229247711490566266509817833968419701999106573714160516334447386024873297651219789154954076184955549788961085849600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1894490358572484725837961261395365306519676903084275354612678933874539686238433545666412678718333058034836078999829264194838591128811144 : Int) * 11154402320320333311145912894681781903681042703916597317895947469994479817224839454518381021641227767710526849238584777309690580453153823786531811786699571200 + (115977348130373271374194589184730513714303988271107305781778564539218476273239282257047223206278239708141401813797691901154042965091233395891080797 : Int) * 6956895636214230418762524093706452199062801442136088399396728521958103135798590622038485291608840020371324551093071043024225862573476315) * (368095276570570999267815125524498802821474409229247711490566266509817833968419701999106573714160516334447386024873297651219789154954076184955549788961085849600 : Int) = (100239099303942831214746027780699452179080071785338955823622634528169186966669417914176700705818429213254889941428156744695966315045255605147808625688488139261 : Int) * 6956895636214230418762524093706452199062801442136088399396728521958103135798590622038485291608840020371324551093071043024225862573476315 * 11154402320320333311145912894681781903681042703916597317895947469994479817224839454518381021641227767710526849238584777309690580453153823786531811786699571200 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G032082P08LogY * q11EdgeS003G032082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G032082P08LogY * q11EdgeS003G032082P08LogP6) / ((1 : Rat) - (q11EdgeS003G032082P08LogY ^ 2))))) = N3.frac (100239099303942831214746027780699452179080071785338955823622634528169186966669417914176700705818429213254889941428156744695966315045255605147808625688488139261) (368095276570570999267815125524498802821474409229247711490566266509817833968419701999106573714160516334447386024873297651219789154954076184955549788961085849600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (368095276570570999267815125524498802821474409229247711490566266509817833968419701999106573714160516334447386024873297651219789154954076184955549788961085849600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1443664191450 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (368095276570570999267815125524498802821474409229247711490566266509817833968419701999106573714160516334447386024873297651219789154954076184955549788961085849600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((100239099303942831214746027780699452179080071785338955823622634528169186966669417914176700705818429213254889941428156744695966315045255605147808625688488139261 : Int) * 1443664191450 + (1 : Int) * 368095276570570999267815125524498802821474409229247711490566266509817833968419701999106573714160516334447386024873297651219789154954076184955549788961085849600) * (368095276570570999267815125524498802821474409229247711490566266509817833968419701999106573714160516334447386024873297651219789154954076184955549788961085849600 : Int) = (100239099304197804136254083101432409412341991799155805010132425555853657879788995265433873984235901991331365598917145013266817482464934828746489979672109210109 : Int) * 368095276570570999267815125524498802821474409229247711490566266509817833968419701999106573714160516334447386024873297651219789154954076184955549788961085849600 * 1443664191450 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G032082P08LogY * q11EdgeS003G032082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G032082P08LogY * q11EdgeS003G032082P08LogP6) / ((1 : Rat) - (q11EdgeS003G032082P08LogY ^ 2))))) + ((q11EdgeS003G032082P08LogUp - q11EdgeS003G032082P08LogDown) / q11EdgeS003G032082P08LogDown)) = N3.frac (100239099304197804136254083101432409412341991799155805010132425555853657879788995265433873984235901991331365598917145013266817482464934828746489979672109210109) (368095276570570999267815125524498802821474409229247711490566266509817833968419701999106573714160516334447386024873297651219789154954076184955549788961085849600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G032082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (368095276570570999267815125524498802821474409229247711490566266509817833968419701999106573714160516334447386024873297651219789154954076184955549788961085849600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (368095276570570999267815125524498802821474409229247711490566266509817833968419701999106573714160516334447386024873297651219789154954076184955549788961085849600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((100239099304197804136254083101432409412341991799155805010132425555853657879788995265433873984235901991331365598917145013266817482464934828746489979672109210109 : Int) * 1 + (0 : Int) * 368095276570570999267815125524498802821474409229247711490566266509817833968419701999106573714160516334447386024873297651219789154954076184955549788961085849600) * (368095276570570999267815125524498802821474409229247711490566266509817833968419701999106573714160516334447386024873297651219789154954076184955549788961085849600 : Int) = (100239099304197804136254083101432409412341991799155805010132425555853657879788995265433873984235901991331365598917145013266817482464934828746489979672109210109 : Int) * 368095276570570999267815125524498802821474409229247711490566266509817833968419701999106573714160516334447386024873297651219789154954076184955549788961085849600 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G032082P08LogY * q11EdgeS003G032082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G032082P08LogY * q11EdgeS003G032082P08LogP6) / ((1 : Rat) - (q11EdgeS003G032082P08LogY ^ 2))))) + ((q11EdgeS003G032082P08LogUp - q11EdgeS003G032082P08LogDown) / q11EdgeS003G032082P08LogDown)) + ((q11EdgeS003G032082P08LogK : Rat) * L2.hi)) = N3.frac (100239099304197804136254083101432409412341991799155805010132425555853657879788995265433873984235901991331365598917145013266817482464934828746489979672109210109) (368095276570570999267815125524498802821474409229247711490566266509817833968419701999106573714160516334447386024873297651219789154954076184955549788961085849600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (368095276570570999267815125524498802821474409229247711490566266509817833968419701999106573714160516334447386024873297651219789154954076184955549788961085849600 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (299417195083 : Int) * 368095276570570999267815125524498802821474409229247711490566266509817833968419701999106573714160516334447386024873297651219789154954076184955549788961085849600 ≤ (100239099296288326238141391870002609292887857880194892597729552346571801707080998480142908076853312481640526120690824224985318649569088769451787221559676806659 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 577592651720789481870788793118947792997451548932728689866260098898209694092799202804115778911935440918724047900055770746568896095110284595685488916728643584 rfl
  have hInt114 : (100239099296288326238141391870002609292887857880194892597729552346571801707080998480142908076853312481640526120690824224985318649569088769451787221559676806659 : Int) * 1099511627776 < ((299417195083 : Int)+1) * 368095276570570999267815125524498802821474409229247711490566266509817833968419701999106573714160516334447386024873297651219789154954076184955549788961085849600 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 367517683918850209785944336731379855028476957680314982800700006410919624274326902796302457935248580893528661976973241880473220258858965900359864300044357206015 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G032082P08LogY * q11EdgeS003G032082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G032082P08LogY * q11EdgeS003G032082P08LogP6) / ((1 : Rat) - (q11EdgeS003G032082P08LogY ^ 2))))) + ((q11EdgeS003G032082P08LogK : Rat) * L2.lo))) = N3.frac (299417195083) 1099511627776 := root129_rdn_cert (299417195083 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (368095276570570999267815125524498802821474409229247711490566266509817833968419701999106573714160516334447386024873297651219789154954076184955549788961085849600 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((299417195107 : Int)-1) * 368095276570570999267815125524498802821474409229247711490566266509817833968419701999106573714160516334447386024873297651219789154954076184955549788961085849600 < (100239099304197804136254083101432409412341991799155805010132425555853657879788995265433873984235901991331365598917145013266817482464934828746489979672109210109 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 230949150140768020475584362944980512708092916355481498243676922809970959747884751836904767755416700969173324726752457255047334855985002096895381482889212329983 rfl
  have hInt118 : (100239099304197804136254083101432409412341991799155805010132425555853657879788995265433873984235901991331365598917145013266817482464934828746489979672109210109 : Int) * 1099511627776 ≤ (299417195107 : Int) * 368095276570570999267815125524498802821474409229247711490566266509817833968419701999106573714160516334447386024873297651219789154954076184955549788961085849600 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 137146126429802978792230762579518290113381492873766213246889343699846874220534950162201805958743815365274061298120840396172454298969074088060168306071873519616 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G032082P08LogY * q11EdgeS003G032082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G032082P08LogY * q11EdgeS003G032082P08LogP6) / ((1 : Rat) - (q11EdgeS003G032082P08LogY ^ 2))))) + ((q11EdgeS003G032082P08LogUp - q11EdgeS003G032082P08LogDown) / q11EdgeS003G032082P08LogDown)) + ((q11EdgeS003G032082P08LogK : Rat) * L2.hi))) = N3.frac (299417195107) 1099511627776 := root129_rup_cert (299417195107 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G032082P08LogPositive.lo = N3.frac (299417195083) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G032082P08LogPositive.hi = N3.frac (299417195107) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (299417195083 : Int) * 1099511627776 = (299417195083 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G032082P08LogY * q11EdgeS003G032082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G032082P08LogY * q11EdgeS003G032082P08LogP6) / ((1 : Rat) - (q11EdgeS003G032082P08LogY ^ 2))))) + ((q11EdgeS003G032082P08LogK : Rat) * L2.lo))) = q11EdgeS003G032082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (299417195107 : Int) * 1099511627776 = (299417195107 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G032082P08LogY * q11EdgeS003G032082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G032082P08LogY * q11EdgeS003G032082P08LogP6) / ((1 : Rat) - (q11EdgeS003G032082P08LogY ^ 2))))) + ((q11EdgeS003G032082P08LogUp - q11EdgeS003G032082P08LogDown) / q11EdgeS003G032082P08LogDown)) + ((q11EdgeS003G032082P08LogK : Rat) * L2.hi))) = q11EdgeS003G032082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G032082P08LogValue : QI := ⟨((299417195083 : Rat) / 1099511627776), ((299417195107 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G032082P08LogValue_exact : logI q11EdgeS003G032082P08LogArgument = q11EdgeS003G032082P08LogValue := by
  refine q11LogI082_exact q11EdgeS003G032082P08LogArgument q11EdgeS003G032082P08LogK q11EdgeS003G032082P08LogPositive q11EdgeS003G032082P08LogValue q11EdgeS003G032082P08LogK_exact q11EdgeS003G032082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082P08LogArgument = N3.frac (2222589464382116376914258836073125368189761) (1692750276922759972597369339463394025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1692750276922759972597369339463394025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1692750276922759972597369339463394024999999 rfl
  have hInt7 : (0 : Int) * 1692750276922759972597369339463394025000000 < (2222589464382116376914258836073125368189761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2222589464382116376914258836073125368189760 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G032082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G032082P08LogPositive.lo = N3.frac (299417195083) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G032082P08LogPositive.hi = N3.frac (299417195107) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G032082P08LogValue.lo = N3.frac (299417195083) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G032082P08LogValue.hi = N3.frac (299417195107) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (299417195083 : Int) * 1099511627776 = (299417195083 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G032082P08LogPositive.lo = q11EdgeS003G032082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (299417195107 : Int) * 1099511627776 = (299417195107 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G032082P08LogPositive.hi = q11EdgeS003G032082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G032082P08AtanMagnitude : Rat := ((23288296138961304109 : Rat) / 9805453675000000000)
def q11EdgeS003G032082P08AtanReduced : Rat := ((9805453675000000000 : Rat) / 23288296138961304109)
def q11EdgeS003G032082P08AtanRatio : Rat := ((-3677388788961304109 : Rat) / 56382045952922608218)
def q11EdgeS003G032082P08AtanDown : Rat := ((-17928276923 : Rat) / 274877906944)
def q11EdgeS003G032082P08AtanUp : Rat := ((-71713107691 : Rat) / 1099511627776)
def q11EdgeS003G032082P08AtanIndex : Nat := 2
theorem q11EdgeS003G032082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G032082P08AtanArgument = q11EdgeS003G032082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS003G032082P08AtanArgument = N3.frac (23288296138961304109) (9805453675000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (9805453675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9805453674999999999 rfl
  have hInt5 : (0 : Int) * 9805453675000000000 ≤ (23288296138961304109 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23288296138961304109 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G032082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G032082P08AtanMagnitude = N3.frac (23288296138961304109) (9805453675000000000) := rfl
  have hInt8 : (9805453675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9805453675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (23288296138961304109 : Int) * 9805453675000000000 = (23288296138961304109 : Int) * 9805453675000000000 := rfl
  have hBridge11 : q11EdgeS003G032082P08AtanArgument = q11EdgeS003G032082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G032082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS003G032082P08AtanMagnitude = q11EdgeS003G032082P08AtanReduced := by
  have hBridge1 : q11EdgeS003G032082P08AtanMagnitude = N3.frac (23288296138961304109) (9805453675000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (9805453675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9805453674999999999 rfl
  have hInt5 : (1 : Int) * 9805453675000000000 < (23288296138961304109 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13482842463961304108 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G032082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (9805453675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (23288296138961304109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (23288296138961304109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 9805453675000000000 * (23288296138961304109 : Int) = (9805453675000000000 : Int) * 1 * (23288296138961304109 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G032082P08AtanMagnitude) = N3.frac (9805453675000000000) (23288296138961304109) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G032082P08AtanReduced = N3.frac (9805453675000000000) (23288296138961304109) := rfl
  have hInt14 : (23288296138961304109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (23288296138961304109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9805453675000000000 : Int) * 23288296138961304109 = (9805453675000000000 : Int) * 23288296138961304109 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G032082P08AtanMagnitude) = q11EdgeS003G032082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G032082P08AtanIndex_exact : atIdx q11EdgeS003G032082P08AtanReduced = q11EdgeS003G032082P08AtanIndex := by
  have hBridge1 : q11EdgeS003G032082P08AtanReduced = N3.frac (9805453675000000000) (23288296138961304109) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (23288296138961304109 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23288296138961304108 rfl
  have hInt12 : (1 : Int) * 23288296138961304109 ≤ (9805453675000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55155333261038695891 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G032082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (23288296138961304109 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23288296138961304108 rfl
  have hInt24 : (3 : Int) * 23288296138961304109 ≤ (9805453675000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8578740983116087673 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS003G032082P08AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (23288296138961304109 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23288296138961304108 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (9805453675000000000 : Int) * 8 < (5 : Int) * 23288296138961304109 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37997851294806520544 rfl
  have hBridge37 : q11EdgeS003G032082P08AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS003G032082P08AtanIndex]
theorem q11EdgeS003G032082P08AtanRatio_exact : (q11EdgeS003G032082P08AtanReduced - (q11EdgeS003G032082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS003G032082P08AtanReduced * ((q11EdgeS003G032082P08AtanIndex : Rat) / 4)) = q11EdgeS003G032082P08AtanRatio := by
  have hBridge1 : q11EdgeS003G032082P08AtanReduced = N3.frac (9805453675000000000) (23288296138961304109) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS003G032082P08AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS003G032082P08AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS003G032082P08AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G032082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (23288296138961304109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (46576592277922608218 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((9805453675000000000 : Int) * 2 - (1 : Int) * 23288296138961304109) * (46576592277922608218 : Int) = (-3677388788961304109 : Int) * 23288296138961304109 * 2 := rfl
  have hBridge16 : (q11EdgeS003G032082P08AtanReduced - ((q11EdgeS003G032082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-3677388788961304109) (46576592277922608218) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (23288296138961304109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23288296138961304109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9805453675000000000 : Int) * (1 : Int) * (23288296138961304109 : Int) = (4902726837500000000 : Int) * 23288296138961304109 * 2 := rfl
  have hBridge22 : (q11EdgeS003G032082P08AtanReduced * ((q11EdgeS003G032082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (4902726837500000000) (23288296138961304109) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (23288296138961304109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23288296138961304109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 23288296138961304109 + (4902726837500000000 : Int) * 1) * (23288296138961304109 : Int) = (28191022976461304109 : Int) * 1 * 23288296138961304109 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G032082P08AtanReduced * ((q11EdgeS003G032082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (28191022976461304109) (23288296138961304109) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (46576592277922608218 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (23288296138961304109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (56382045952922608218 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (28191022976461304109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-3677388788961304109 : Int) * 23288296138961304109 * (56382045952922608218 : Int) = (-3677388788961304109 : Int) * 46576592277922608218 * (28191022976461304109 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G032082P08AtanReduced - ((q11EdgeS003G032082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G032082P08AtanReduced * ((q11EdgeS003G032082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-3677388788961304109) (56382045952922608218) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G032082P08AtanRatio = N3.frac (-3677388788961304109) (56382045952922608218) := rfl
  have hInt35 : (56382045952922608218 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (56382045952922608218 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-3677388788961304109 : Int) * 56382045952922608218 = (-3677388788961304109 : Int) * 56382045952922608218 := rfl
  have hBridge38 : ((q11EdgeS003G032082P08AtanReduced - ((q11EdgeS003G032082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G032082P08AtanReduced * ((q11EdgeS003G032082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G032082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G032082P08AtanDown_exact : rdn q11EdgeS003G032082P08AtanRatio = q11EdgeS003G032082P08AtanDown := by
  have hBridge1 : q11EdgeS003G032082P08AtanRatio = N3.frac (-3677388788961304109) (56382045952922608218) := rfl
  have hInt2 : 0 < (56382045952922608218 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-71713107692 : Int) * 56382045952922608218 ≤ (-3677388788961304109 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1174944116610881272 rfl
  have hInt4 : (-3677388788961304109 : Int) * 1099511627776 < ((-71713107692 : Int)+1) * 56382045952922608218 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55207101836311726945 rfl
  have hBridge5 : (rdn q11EdgeS003G032082P08AtanRatio) = N3.frac (-71713107692) 1099511627776 := root129_rdn_cert (-71713107692 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G032082P08AtanDown = N3.frac (-17928276923) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-71713107692 : Int) * 274877906944 = (-17928276923 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G032082P08AtanRatio) = q11EdgeS003G032082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G032082P08AtanUp_exact : rup q11EdgeS003G032082P08AtanRatio = q11EdgeS003G032082P08AtanUp := by
  have hBridge1 : q11EdgeS003G032082P08AtanRatio = N3.frac (-3677388788961304109) (56382045952922608218) := rfl
  have hInt2 : 0 < (56382045952922608218 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-71713107691 : Int)-1) * 56382045952922608218 < (-3677388788961304109 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1174944116610881271 rfl
  have hInt4 : (-3677388788961304109 : Int) * 1099511627776 ≤ (-71713107691 : Int) * 56382045952922608218 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55207101836311726946 rfl
  have hBridge5 : (rup q11EdgeS003G032082P08AtanRatio) = N3.frac (-71713107691) 1099511627776 := root129_rup_cert (-71713107691 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G032082P08AtanUp = N3.frac (-71713107691) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-71713107691 : Int) * 1099511627776 = (-71713107691 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G032082P08AtanRatio) = q11EdgeS003G032082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G032082P08AtanH0 : Rat := ((8520927968634026908960269582740030746159931288378797796890416633914989042070000132263090800854300144125408427081137693 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS003G032082P08AtanH1 : Rat := ((37548632218586451765148509868891736001693704370768629542660202817569766121827541145373149882843 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS003G032082P08AtanH2 : Rat := ((298026557745904827594297959584905268207838860545872586578289022368332653 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS003G032082P08AtanH3 : Rat := ((563326569646273800454622442847184300175438933199 : Rat) / (693 * 2 ^ 152))
def q11EdgeS003G032082P08AtanH4 : Rat := ((828243692964207588479135 : Rat) / (99 * 2 ^ 76))
def q11EdgeS003G032082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G032082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G032082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G032082P08AtanP1 : Rat := ((321423113427774347929 : Rat) / (1 * 2 ^ 76))
def q11EdgeS003G032082P08AtanP2 : Rat := ((103312817845603894328759458700081146589041 : Rat) / (1 * 2 ^ 152))
def q11EdgeS003G032082P08AtanP3 : Rat := ((33207127568930530366683671139283114086177108366146676312446089 : Rat) / (1 * 2 ^ 228))
def q11EdgeS003G032082P08AtanP4 : Rat := ((10673538331198930493594873691364875805731907105120135758684947608982312988941299681 : Rat) / (1 * 2 ^ 304))
def q11EdgeS003G032082P08AtanP5 : Rat := ((3430721921704651161245700191400040804757459770965567317021500778100410964825783719871478412097550710649 : Rat) / (1 * 2 ^ 380))
def q11EdgeS003G032082P08AtanP6 : Rat := ((1102713321379226075809590856012788978523350878395134417371353913779382836718506329671081936983097286512393930722886531395921 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS003G032082P08AtanH6_exact : hsum (-q11EdgeS003G032082P08AtanDown ^ 2) 6 0 = q11EdgeS003G032082P08AtanH6 := by
  have hBridge1 : q11EdgeS003G032082P08AtanDown = N3.frac (-17928276923) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17928276923 : Int) * (-17928276923 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (321423113427774347929 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G032082P08AtanDown * q11EdgeS003G032082P08AtanDown) = N3.frac (321423113427774347929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P08AtanDown ^ 2) = (q11EdgeS003G032082P08AtanDown * q11EdgeS003G032082P08AtanDown) := pow_two q11EdgeS003G032082P08AtanDown
  have hBridge8 : (q11EdgeS003G032082P08AtanDown ^ 2) = N3.frac (321423113427774347929) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082P08AtanDown ^ 2)) = N3.frac (-321423113427774347929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (321423113427774347929) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G032082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G032082P08AtanH5_exact : hsum (-q11EdgeS003G032082P08AtanDown ^ 2) 5 1 = q11EdgeS003G032082P08AtanH5 := by
  have hBridge1 : q11EdgeS003G032082P08AtanDown = N3.frac (-17928276923) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17928276923 : Int) * (-17928276923 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (321423113427774347929 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G032082P08AtanDown * q11EdgeS003G032082P08AtanDown) = N3.frac (321423113427774347929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P08AtanDown ^ 2) = (q11EdgeS003G032082P08AtanDown * q11EdgeS003G032082P08AtanDown) := pow_two q11EdgeS003G032082P08AtanDown
  have hBridge8 : (q11EdgeS003G032082P08AtanDown ^ 2) = N3.frac (321423113427774347929) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082P08AtanDown ^ 2)) = N3.frac (-321423113427774347929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (321423113427774347929) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-321423113427774347929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G032082P08AtanDown ^ 2)) * q11EdgeS003G032082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G032082P08AtanDown ^ 2)) * q11EdgeS003G032082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G032082P08AtanDown ^ 2)) * q11EdgeS003G032082P08AtanH6)) = q11EdgeS003G032082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082P08AtanDown ^ 2) 5 0 q11EdgeS003G032082P08AtanH6 q11EdgeS003G032082P08AtanH5 q11EdgeS003G032082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f652e4d8f31dd413 : q11EdgeS003G032082P08AtanH4 = N3.frac (828243692964207588479135) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G032082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P08AtanH4_exact : hsum (-q11EdgeS003G032082P08AtanDown ^ 2) 4 2 = q11EdgeS003G032082P08AtanH4 := by
  have hBridge1 : q11EdgeS003G032082P08AtanDown = N3.frac (-17928276923) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17928276923 : Int) * (-17928276923 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (321423113427774347929 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G032082P08AtanDown * q11EdgeS003G032082P08AtanDown) = N3.frac (321423113427774347929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P08AtanDown ^ 2) = (q11EdgeS003G032082P08AtanDown * q11EdgeS003G032082P08AtanDown) := pow_two q11EdgeS003G032082P08AtanDown
  have hBridge8 : (q11EdgeS003G032082P08AtanDown ^ 2) = N3.frac (321423113427774347929) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082P08AtanDown ^ 2)) = N3.frac (-321423113427774347929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (321423113427774347929) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082P08AtanH4 = N3.frac (828243692964207588479135) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_f652e4d8f31dd413
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-321423113427774347929 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-321423113427774347929 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G032082P08AtanDown ^ 2)) * q11EdgeS003G032082P08AtanH5) = N3.frac (-321423113427774347929) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-321423113427774347929 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (828243692964207588479135 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G032082P08AtanDown ^ 2)) * q11EdgeS003G032082P08AtanH5)) = N3.frac (828243692964207588479135) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (828243692964207588479135 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (828243692964207588479135 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G032082P08AtanDown ^ 2)) * q11EdgeS003G032082P08AtanH5)) = q11EdgeS003G032082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082P08AtanDown ^ 2) 4 1 q11EdgeS003G032082P08AtanH5 q11EdgeS003G032082P08AtanH4 q11EdgeS003G032082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_64d3ca1d830b716d : q11EdgeS003G032082P08AtanH3 = N3.frac (563326569646273800454622442847184300175438933199) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G032082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P08AtanH3_exact : hsum (-q11EdgeS003G032082P08AtanDown ^ 2) 3 3 = q11EdgeS003G032082P08AtanH3 := by
  have hBridge1 : q11EdgeS003G032082P08AtanDown = N3.frac (-17928276923) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17928276923 : Int) * (-17928276923 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (321423113427774347929 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G032082P08AtanDown * q11EdgeS003G032082P08AtanDown) = N3.frac (321423113427774347929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P08AtanDown ^ 2) = (q11EdgeS003G032082P08AtanDown * q11EdgeS003G032082P08AtanDown) := pow_two q11EdgeS003G032082P08AtanDown
  have hBridge8 : (q11EdgeS003G032082P08AtanDown ^ 2) = N3.frac (321423113427774347929) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082P08AtanDown ^ 2)) = N3.frac (-321423113427774347929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (321423113427774347929) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082P08AtanH3 = N3.frac (563326569646273800454622442847184300175438933199) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_64d3ca1d830b716d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082P08AtanH4 = N3.frac (828243692964207588479135) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_f652e4d8f31dd413
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-321423113427774347929 : Int) * (828243692964207588479135 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-266216666469473206351257293545110547446961415 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G032082P08AtanDown ^ 2)) * q11EdgeS003G032082P08AtanH4) = N3.frac (-266216666469473206351257293545110547446961415) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-266216666469473206351257293545110547446961415 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (563326569646273800454622442847184300175438933199 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G032082P08AtanDown ^ 2)) * q11EdgeS003G032082P08AtanH4)) = N3.frac (563326569646273800454622442847184300175438933199) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (563326569646273800454622442847184300175438933199 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (563326569646273800454622442847184300175438933199 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G032082P08AtanDown ^ 2)) * q11EdgeS003G032082P08AtanH4)) = q11EdgeS003G032082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082P08AtanDown ^ 2) 3 2 q11EdgeS003G032082P08AtanH4 q11EdgeS003G032082P08AtanH3 q11EdgeS003G032082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b7bd8d014762117d : q11EdgeS003G032082P08AtanH2 = N3.frac (298026557745904827594297959584905268207838860545872586578289022368332653) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G032082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P08AtanH2_exact : hsum (-q11EdgeS003G032082P08AtanDown ^ 2) 2 4 = q11EdgeS003G032082P08AtanH2 := by
  have hBridge1 : q11EdgeS003G032082P08AtanDown = N3.frac (-17928276923) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17928276923 : Int) * (-17928276923 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (321423113427774347929 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G032082P08AtanDown * q11EdgeS003G032082P08AtanDown) = N3.frac (321423113427774347929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P08AtanDown ^ 2) = (q11EdgeS003G032082P08AtanDown * q11EdgeS003G032082P08AtanDown) := pow_two q11EdgeS003G032082P08AtanDown
  have hBridge8 : (q11EdgeS003G032082P08AtanDown ^ 2) = N3.frac (321423113427774347929) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082P08AtanDown ^ 2)) = N3.frac (-321423113427774347929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (321423113427774347929) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082P08AtanH2 = N3.frac (298026557745904827594297959584905268207838860545872586578289022368332653) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_b7bd8d014762117d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082P08AtanH3 = N3.frac (563326569646273800454622442847184300175438933199) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_64d3ca1d830b716d
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-321423113427774347929 : Int) * (563326569646273800454622442847184300175438933199 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-181066179892293289793980739993679340289959362251456218437561614994871 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G032082P08AtanDown ^ 2)) * q11EdgeS003G032082P08AtanH3) = N3.frac (-181066179892293289793980739993679340289959362251456218437561614994871) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-181066179892293289793980739993679340289959362251456218437561614994871 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298026557745904827594297959584905268207838860545872586578289022368332653 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G032082P08AtanDown ^ 2)) * q11EdgeS003G032082P08AtanH3)) = N3.frac (298026557745904827594297959584905268207838860545872586578289022368332653) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298026557745904827594297959584905268207838860545872586578289022368332653 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298026557745904827594297959584905268207838860545872586578289022368332653 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G032082P08AtanDown ^ 2)) * q11EdgeS003G032082P08AtanH3)) = q11EdgeS003G032082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082P08AtanDown ^ 2) 2 3 q11EdgeS003G032082P08AtanH3 q11EdgeS003G032082P08AtanH2 q11EdgeS003G032082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ee5ad3636baba6d4 : q11EdgeS003G032082P08AtanH1 = N3.frac (37548632218586451765148509868891736001693704370768629542660202817569766121827541145373149882843) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G032082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P08AtanH1_exact : hsum (-q11EdgeS003G032082P08AtanDown ^ 2) 1 5 = q11EdgeS003G032082P08AtanH1 := by
  have hBridge1 : q11EdgeS003G032082P08AtanDown = N3.frac (-17928276923) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17928276923 : Int) * (-17928276923 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (321423113427774347929 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G032082P08AtanDown * q11EdgeS003G032082P08AtanDown) = N3.frac (321423113427774347929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P08AtanDown ^ 2) = (q11EdgeS003G032082P08AtanDown * q11EdgeS003G032082P08AtanDown) := pow_two q11EdgeS003G032082P08AtanDown
  have hBridge8 : (q11EdgeS003G032082P08AtanDown ^ 2) = N3.frac (321423113427774347929) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082P08AtanDown ^ 2)) = N3.frac (-321423113427774347929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (321423113427774347929) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082P08AtanH1 = N3.frac (37548632218586451765148509868891736001693704370768629542660202817569766121827541145373149882843) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_ee5ad3636baba6d4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082P08AtanH2 = N3.frac (298026557745904827594297959584905268207838860545872586578289022368332653) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_b7bd8d014762117d
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-321423113427774347929 : Int) * (298026557745904827594297959584905268207838860545872586578289022368332653 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-95792624074851109092366452913572414537431544177872369095672686499200297798921184896033625637 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G032082P08AtanDown ^ 2)) * q11EdgeS003G032082P08AtanH2) = N3.frac (-95792624074851109092366452913572414537431544177872369095672686499200297798921184896033625637) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-95792624074851109092366452913572414537431544177872369095672686499200297798921184896033625637 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37548632218586451765148509868891736001693704370768629542660202817569766121827541145373149882843 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G032082P08AtanDown ^ 2)) * q11EdgeS003G032082P08AtanH2)) = N3.frac (37548632218586451765148509868891736001693704370768629542660202817569766121827541145373149882843) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37548632218586451765148509868891736001693704370768629542660202817569766121827541145373149882843 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37548632218586451765148509868891736001693704370768629542660202817569766121827541145373149882843 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G032082P08AtanDown ^ 2)) * q11EdgeS003G032082P08AtanH2)) = q11EdgeS003G032082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082P08AtanDown ^ 2) 1 4 q11EdgeS003G032082P08AtanH2 q11EdgeS003G032082P08AtanH1 q11EdgeS003G032082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7427de56055daef4 : q11EdgeS003G032082P08AtanH0 = N3.frac (8520927968634026908960269582740030746159931288378797796890416633914989042070000132263090800854300144125408427081137693) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G032082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P08AtanH0_exact : hsum (-q11EdgeS003G032082P08AtanDown ^ 2) 0 6 = q11EdgeS003G032082P08AtanH0 := by
  have hBridge1 : q11EdgeS003G032082P08AtanDown = N3.frac (-17928276923) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17928276923 : Int) * (-17928276923 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (321423113427774347929 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G032082P08AtanDown * q11EdgeS003G032082P08AtanDown) = N3.frac (321423113427774347929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P08AtanDown ^ 2) = (q11EdgeS003G032082P08AtanDown * q11EdgeS003G032082P08AtanDown) := pow_two q11EdgeS003G032082P08AtanDown
  have hBridge8 : (q11EdgeS003G032082P08AtanDown ^ 2) = N3.frac (321423113427774347929) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082P08AtanDown ^ 2)) = N3.frac (-321423113427774347929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (321423113427774347929) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082P08AtanH0 = N3.frac (8520927968634026908960269582740030746159931288378797796890416633914989042070000132263090800854300144125408427081137693) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_7427de56055daef4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082P08AtanH1 = N3.frac (37548632218586451765148509868891736001693704370768629542660202817569766121827541145373149882843) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_ee5ad3636baba6d4
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-321423113427774347929 : Int) * (37548632218586451765148509868891736001693704370768629542660202817569766121827541145373149882843 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-12068998272652495448910038947320618502649747381375497137135656441975079069864540771311234969214399336776947069682147 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G032082P08AtanDown ^ 2)) * q11EdgeS003G032082P08AtanH1) = N3.frac (-12068998272652495448910038947320618502649747381375497137135656441975079069864540771311234969214399336776947069682147) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-12068998272652495448910038947320618502649747381375497137135656441975079069864540771311234969214399336776947069682147 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8520927968634026908960269582740030746159931288378797796890416633914989042070000132263090800854300144125408427081137693 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G032082P08AtanDown ^ 2)) * q11EdgeS003G032082P08AtanH1)) = N3.frac (8520927968634026908960269582740030746159931288378797796890416633914989042070000132263090800854300144125408427081137693) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8520927968634026908960269582740030746159931288378797796890416633914989042070000132263090800854300144125408427081137693 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8520927968634026908960269582740030746159931288378797796890416633914989042070000132263090800854300144125408427081137693 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G032082P08AtanDown ^ 2)) * q11EdgeS003G032082P08AtanH1)) = q11EdgeS003G032082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082P08AtanDown ^ 2) 0 5 q11EdgeS003G032082P08AtanH1 q11EdgeS003G032082P08AtanH0 q11EdgeS003G032082P08AtanH1_exact hBridge33
theorem q11EdgeS003G032082P08AtanP0_exact : (q11EdgeS003G032082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G032082P08AtanP0 := by
  have hBridge1 : q11EdgeS003G032082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G032082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_09de3e8a5fa4766f : q11EdgeS003G032082P08AtanP1 = N3.frac (321423113427774347929) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G032082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P08AtanP1_exact : (q11EdgeS003G032082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G032082P08AtanP1 := by
  have hBridge1 : q11EdgeS003G032082P08AtanP1 = N3.frac (321423113427774347929) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_09de3e8a5fa4766f
  have hBridge2 : q11EdgeS003G032082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G032082P08AtanDown = N3.frac (-17928276923) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17928276923 : Int) * (-17928276923 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (321423113427774347929 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G032082P08AtanDown * q11EdgeS003G032082P08AtanDown) = N3.frac (321423113427774347929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P08AtanDown ^ 2) = (q11EdgeS003G032082P08AtanDown * q11EdgeS003G032082P08AtanDown) := pow_two q11EdgeS003G032082P08AtanDown
  have hBridge10 : (q11EdgeS003G032082P08AtanDown ^ 2) = N3.frac (321423113427774347929) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (321423113427774347929 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (321423113427774347929 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082P08AtanP0 * (q11EdgeS003G032082P08AtanDown ^ 2)) = N3.frac (321423113427774347929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (321423113427774347929 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (321423113427774347929 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082P08AtanP0 * (q11EdgeS003G032082P08AtanDown ^ 2)) = q11EdgeS003G032082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P08AtanDown ^ 2) 0 q11EdgeS003G032082P08AtanP0 q11EdgeS003G032082P08AtanP1 q11EdgeS003G032082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e451e6467be357fe : q11EdgeS003G032082P08AtanP2 = N3.frac (103312817845603894328759458700081146589041) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G032082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P08AtanP2_exact : (q11EdgeS003G032082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G032082P08AtanP2 := by
  have hBridge1 : q11EdgeS003G032082P08AtanP2 = N3.frac (103312817845603894328759458700081146589041) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_e451e6467be357fe
  have hBridge2 : q11EdgeS003G032082P08AtanP1 = N3.frac (321423113427774347929) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_09de3e8a5fa4766f
  have hBridge3 : q11EdgeS003G032082P08AtanDown = N3.frac (-17928276923) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17928276923 : Int) * (-17928276923 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (321423113427774347929 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G032082P08AtanDown * q11EdgeS003G032082P08AtanDown) = N3.frac (321423113427774347929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P08AtanDown ^ 2) = (q11EdgeS003G032082P08AtanDown * q11EdgeS003G032082P08AtanDown) := pow_two q11EdgeS003G032082P08AtanDown
  have hBridge10 : (q11EdgeS003G032082P08AtanDown ^ 2) = N3.frac (321423113427774347929) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (321423113427774347929 : Int) * (321423113427774347929 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (103312817845603894328759458700081146589041 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082P08AtanP1 * (q11EdgeS003G032082P08AtanDown ^ 2)) = N3.frac (103312817845603894328759458700081146589041) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (103312817845603894328759458700081146589041 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (103312817845603894328759458700081146589041 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082P08AtanP1 * (q11EdgeS003G032082P08AtanDown ^ 2)) = q11EdgeS003G032082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P08AtanDown ^ 2) 1 q11EdgeS003G032082P08AtanP1 q11EdgeS003G032082P08AtanP2 q11EdgeS003G032082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_dc80e939bae0cbfc : q11EdgeS003G032082P08AtanP3 = N3.frac (33207127568930530366683671139283114086177108366146676312446089) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G032082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P08AtanP3_exact : (q11EdgeS003G032082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G032082P08AtanP3 := by
  have hBridge1 : q11EdgeS003G032082P08AtanP3 = N3.frac (33207127568930530366683671139283114086177108366146676312446089) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_dc80e939bae0cbfc
  have hBridge2 : q11EdgeS003G032082P08AtanP2 = N3.frac (103312817845603894328759458700081146589041) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_e451e6467be357fe
  have hBridge3 : q11EdgeS003G032082P08AtanDown = N3.frac (-17928276923) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17928276923 : Int) * (-17928276923 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (321423113427774347929 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G032082P08AtanDown * q11EdgeS003G032082P08AtanDown) = N3.frac (321423113427774347929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P08AtanDown ^ 2) = (q11EdgeS003G032082P08AtanDown * q11EdgeS003G032082P08AtanDown) := pow_two q11EdgeS003G032082P08AtanDown
  have hBridge10 : (q11EdgeS003G032082P08AtanDown ^ 2) = N3.frac (321423113427774347929) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (103312817845603894328759458700081146589041 : Int) * (321423113427774347929 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (33207127568930530366683671139283114086177108366146676312446089 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082P08AtanP2 * (q11EdgeS003G032082P08AtanDown ^ 2)) = N3.frac (33207127568930530366683671139283114086177108366146676312446089) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33207127568930530366683671139283114086177108366146676312446089 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (33207127568930530366683671139283114086177108366146676312446089 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082P08AtanP2 * (q11EdgeS003G032082P08AtanDown ^ 2)) = q11EdgeS003G032082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P08AtanDown ^ 2) 2 q11EdgeS003G032082P08AtanP2 q11EdgeS003G032082P08AtanP3 q11EdgeS003G032082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_39219a07845f04d3 : q11EdgeS003G032082P08AtanP4 = N3.frac (10673538331198930493594873691364875805731907105120135758684947608982312988941299681) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G032082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P08AtanP4_exact : (q11EdgeS003G032082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G032082P08AtanP4 := by
  have hBridge1 : q11EdgeS003G032082P08AtanP4 = N3.frac (10673538331198930493594873691364875805731907105120135758684947608982312988941299681) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_39219a07845f04d3
  have hBridge2 : q11EdgeS003G032082P08AtanP3 = N3.frac (33207127568930530366683671139283114086177108366146676312446089) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_dc80e939bae0cbfc
  have hBridge3 : q11EdgeS003G032082P08AtanDown = N3.frac (-17928276923) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17928276923 : Int) * (-17928276923 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (321423113427774347929 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G032082P08AtanDown * q11EdgeS003G032082P08AtanDown) = N3.frac (321423113427774347929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P08AtanDown ^ 2) = (q11EdgeS003G032082P08AtanDown * q11EdgeS003G032082P08AtanDown) := pow_two q11EdgeS003G032082P08AtanDown
  have hBridge10 : (q11EdgeS003G032082P08AtanDown ^ 2) = N3.frac (321423113427774347929) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (33207127568930530366683671139283114086177108366146676312446089 : Int) * (321423113427774347929 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (10673538331198930493594873691364875805731907105120135758684947608982312988941299681 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082P08AtanP3 * (q11EdgeS003G032082P08AtanDown ^ 2)) = N3.frac (10673538331198930493594873691364875805731907105120135758684947608982312988941299681) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10673538331198930493594873691364875805731907105120135758684947608982312988941299681 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (10673538331198930493594873691364875805731907105120135758684947608982312988941299681 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082P08AtanP3 * (q11EdgeS003G032082P08AtanDown ^ 2)) = q11EdgeS003G032082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P08AtanDown ^ 2) 3 q11EdgeS003G032082P08AtanP3 q11EdgeS003G032082P08AtanP4 q11EdgeS003G032082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_bb6d1898805b9d88 : q11EdgeS003G032082P08AtanP5 = N3.frac (3430721921704651161245700191400040804757459770965567317021500778100410964825783719871478412097550710649) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G032082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P08AtanP5_exact : (q11EdgeS003G032082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G032082P08AtanP5 := by
  have hBridge1 : q11EdgeS003G032082P08AtanP5 = N3.frac (3430721921704651161245700191400040804757459770965567317021500778100410964825783719871478412097550710649) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_bb6d1898805b9d88
  have hBridge2 : q11EdgeS003G032082P08AtanP4 = N3.frac (10673538331198930493594873691364875805731907105120135758684947608982312988941299681) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_39219a07845f04d3
  have hBridge3 : q11EdgeS003G032082P08AtanDown = N3.frac (-17928276923) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17928276923 : Int) * (-17928276923 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (321423113427774347929 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G032082P08AtanDown * q11EdgeS003G032082P08AtanDown) = N3.frac (321423113427774347929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P08AtanDown ^ 2) = (q11EdgeS003G032082P08AtanDown * q11EdgeS003G032082P08AtanDown) := pow_two q11EdgeS003G032082P08AtanDown
  have hBridge10 : (q11EdgeS003G032082P08AtanDown ^ 2) = N3.frac (321423113427774347929) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10673538331198930493594873691364875805731907105120135758684947608982312988941299681 : Int) * (321423113427774347929 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (3430721921704651161245700191400040804757459770965567317021500778100410964825783719871478412097550710649 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082P08AtanP4 * (q11EdgeS003G032082P08AtanDown ^ 2)) = N3.frac (3430721921704651161245700191400040804757459770965567317021500778100410964825783719871478412097550710649) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3430721921704651161245700191400040804757459770965567317021500778100410964825783719871478412097550710649 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (3430721921704651161245700191400040804757459770965567317021500778100410964825783719871478412097550710649 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082P08AtanP4 * (q11EdgeS003G032082P08AtanDown ^ 2)) = q11EdgeS003G032082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P08AtanDown ^ 2) 4 q11EdgeS003G032082P08AtanP4 q11EdgeS003G032082P08AtanP5 q11EdgeS003G032082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_81e3cabbfaf03844 : q11EdgeS003G032082P08AtanP6 = N3.frac (1102713321379226075809590856012788978523350878395134417371353913779382836718506329671081936983097286512393930722886531395921) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS003G032082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P08AtanP6_exact : (q11EdgeS003G032082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G032082P08AtanP6 := by
  have hBridge1 : q11EdgeS003G032082P08AtanP6 = N3.frac (1102713321379226075809590856012788978523350878395134417371353913779382836718506329671081936983097286512393930722886531395921) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_81e3cabbfaf03844
  have hBridge2 : q11EdgeS003G032082P08AtanP5 = N3.frac (3430721921704651161245700191400040804757459770965567317021500778100410964825783719871478412097550710649) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_bb6d1898805b9d88
  have hBridge3 : q11EdgeS003G032082P08AtanDown = N3.frac (-17928276923) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17928276923 : Int) * (-17928276923 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (321423113427774347929 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G032082P08AtanDown * q11EdgeS003G032082P08AtanDown) = N3.frac (321423113427774347929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P08AtanDown ^ 2) = (q11EdgeS003G032082P08AtanDown * q11EdgeS003G032082P08AtanDown) := pow_two q11EdgeS003G032082P08AtanDown
  have hBridge10 : (q11EdgeS003G032082P08AtanDown ^ 2) = N3.frac (321423113427774347929) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3430721921704651161245700191400040804757459770965567317021500778100410964825783719871478412097550710649 : Int) * (321423113427774347929 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (1102713321379226075809590856012788978523350878395134417371353913779382836718506329671081936983097286512393930722886531395921 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082P08AtanP5 * (q11EdgeS003G032082P08AtanDown ^ 2)) = N3.frac (1102713321379226075809590856012788978523350878395134417371353913779382836718506329671081936983097286512393930722886531395921) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1102713321379226075809590856012788978523350878395134417371353913779382836718506329671081936983097286512393930722886531395921 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (1102713321379226075809590856012788978523350878395134417371353913779382836718506329671081936983097286512393930722886531395921 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082P08AtanP5 * (q11EdgeS003G032082P08AtanDown ^ 2)) = q11EdgeS003G032082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P08AtanDown ^ 2) 5 q11EdgeS003G032082P08AtanP5 q11EdgeS003G032082P08AtanP6 q11EdgeS003G032082P08AtanP5_exact hBridge19
def q11EdgeS003G032082P08AtanSeries : QI := ⟨((-150054308067346009309197819394437226338192190258680353852744850988946295197627864237416709470970979965275636235915598361813155229156271115149182784409347 : Rat) / (45045 * 2 ^ 494)), ((-150054308065250483483334439092530983017939558280192903101332799039877175169883755667378055537641014817578835722542759994111039255911193085878378591514877 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS003G032082P08AtanShifted : QI := ⟨((87561173084279407844903550693500078647368622700970025688584060489475865441798648253053119046543653187915703113345566271431399209356595006065903423291928626286503403117 : Rat) / (4295825958251953125 * 2 ^ 494)), ((17512234616895850552214491660990329355712700236911743066316518379826702590995297377746748240976108090069093039972640254323651093744755850709527891389930305576850474679 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS003G032082P08AtanPositive : QI := ⟨((51514035827677602307821907190480017264755894832532217594045076555449260817310054513200492194206604439490867402802409832681932000195657431825261468115886822078551112009 : Rat) / (859165191650390625 * 2 ^ 494)), ((257570179138587856456377030778296840939838290515125036802618020462969136173872257492669996176050662134558467760002301318603503792473313291985585984115856549581300162963 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS003G032082P08AtanValue : QI := ⟨((1288934566173 : Rat) / 1099511627776), ((1288934566175 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_b4ee9ee085927c9d : q11EdgeS003G032082P08AtanSeries.lo = N3.frac (-150054308067346009309197819394437226338192190258680353852744850988946295197627864237416709470970979965275636235915598361813155229156271115149182784409347) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G032082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e99afeeae797c9b9 : q11EdgeS003G032082P08AtanSeries.hi = N3.frac (-150054308065250483483334439092530983017939558280192903101332799039877175169883755667378055537641014817578835722542759994111039255911193085878378591514877) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G032082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P08AtanSeries_exact : atser q11EdgeS003G032082P08AtanRatio = q11EdgeS003G032082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G032082P08AtanRatio q11EdgeS003G032082P08AtanDown q11EdgeS003G032082P08AtanUp q11EdgeS003G032082P08AtanH0 q11EdgeS003G032082P08AtanP6 q11EdgeS003G032082P08AtanSeries
    q11EdgeS003G032082P08AtanDown_exact q11EdgeS003G032082P08AtanUp_exact q11EdgeS003G032082P08AtanH0_exact q11EdgeS003G032082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082P08AtanDown = N3.frac (-17928276923) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G032082P08AtanUp = N3.frac (-71713107691) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G032082P08AtanH0 = N3.frac (8520927968634026908960269582740030746159931288378797796890416633914989042070000132263090800854300144125408427081137693) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_7427de56055daef4
  have hBridge7 : q11EdgeS003G032082P08AtanP6 = N3.frac (1102713321379226075809590856012788978523350878395134417371353913779382836718506329671081936983097286512393930722886531395921) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_81e3cabbfaf03844
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-17928276923 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17928276922 rfl
  have hBridge11 : q11EdgeS003G032082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-17928276923 : Int) * (8520927968634026908960269582740030746159931288378797796890416633914989042070000132263090800854300144125408427081137693 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (-152765556262606692464473423084096932334689566984707258624473697697673437186741459521859318569609737959239133921188489149997358639 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G032082P08AtanDown * q11EdgeS003G032082P08AtanH0) = N3.frac (-152765556262606692464473423084096932334689566984707258624473697697673437186741459521859318569609737959239133921188489149997358639) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G032082P08AtanDown) = N3.frac (17928276923) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-17928276923) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (17928276923 : Int) * (1102713321379226075809590856012788978523350878395134417371353913779382836718506329671081936983097286512393930722886531395921 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (19769749792367861386536936285925900436528934169763267650441894693676641024722674077271488471256203322844071261664387308773005440631083 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G032082P08AtanDown) * q11EdgeS003G032082P08AtanP6) = N3.frac (19769749792367861386536936285925900436528934169763267650441894693676641024722674077271488471256203322844071261664387308773005440631083) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (19769749792367861386536936285925900436528934169763267650441894693676641024722674077271488471256203322844071261664387308773005440631083 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (19769749792367861386536936285925900436528934169763267650441894693676641024722674077271488471256203322844071261664387308773005440631083 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G032082P08AtanDown) * q11EdgeS003G032082P08AtanP6) / (13 : Rat)) = N3.frac (19769749792367861386536936285925900436528934169763267650441894693676641024722674077271488471256203322844071261664387308773005440631083) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-152765556262606692464473423084096932334689566984707258624473697697673437186741459521859318569609737959239133921188489149997358639 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (19769749792367861386536936285925900436528934169763267650441894693676641024722674077271488471256203322844071261664387308773005440631083 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-150054308067346009309197819394437226338192190258680353852744850988946295197627864237416709470970979965275636235915598361813155229156271115149182784409347 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G032082P08AtanDown * q11EdgeS003G032082P08AtanH0) - (((-q11EdgeS003G032082P08AtanDown) * q11EdgeS003G032082P08AtanP6) / (13 : Rat))) = N3.frac (-150054308067346009309197819394437226338192190258680353852744850988946295197627864237416709470970979965275636235915598361813155229156271115149182784409347) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-152765556262606692464473423084096932334689566984707258624473697697673437186741459521859318569609737959239133921188489149997358639 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (19769749792367861386536936285925900436528934169763267650441894693676641024722674077271488471256203322844071261664387308773005440631083 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-150054308067345872304831758285157817637223728792190328707231054529501477635297637058294408142839624473860530430426571052399311894952221318221479211004157 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G032082P08AtanDown * q11EdgeS003G032082P08AtanH0) + (((-q11EdgeS003G032082P08AtanDown) * q11EdgeS003G032082P08AtanP6) / (13 : Rat))) = N3.frac (-150054308067345872304831758285157817637223728792190328707231054529501477635297637058294408142839624473860530430426571052399311894952221318221479211004157) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-71713107691 : Int) * 274877906944 - (-17928276923 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS003G032082P08AtanUp - q11EdgeS003G032082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-150054308067345872304831758285157817637223728792190328707231054529501477635297637058294408142839624473860530430426571052399311894952221318221479211004157 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-150054308065250483483334439092530983017939558280192903101332799039877175169883755667378055537641014817578835722542759994111039255911193085878378591514877 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G032082P08AtanDown * q11EdgeS003G032082P08AtanH0) + (((-q11EdgeS003G032082P08AtanDown) * q11EdgeS003G032082P08AtanP6) / (13 : Rat))) + (q11EdgeS003G032082P08AtanUp - q11EdgeS003G032082P08AtanDown)) = N3.frac (-150054308065250483483334439092530983017939558280192903101332799039877175169883755667378055537641014817578835722542759994111039255911193085878378591514877) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G032082P08AtanSeries.lo = N3.frac (-150054308067346009309197819394437226338192190258680353852744850988946295197627864237416709470970979965275636235915598361813155229156271115149182784409347) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b4ee9ee085927c9d
  have hBridge53 : q11EdgeS003G032082P08AtanSeries.hi = N3.frac (-150054308065250483483334439092530983017939558280192903101332799039877175169883755667378055537641014817578835722542759994111039255911193085878378591514877) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e99afeeae797c9b9
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-150054308067346009309197819394437226338192190258680353852744850988946295197627864237416709470970979965275636235915598361813155229156271115149182784409347 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-150054308067346009309197819394437226338192190258680353852744850988946295197627864237416709470970979965275636235915598361813155229156271115149182784409347 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G032082P08AtanDown * q11EdgeS003G032082P08AtanH0) - (((-q11EdgeS003G032082P08AtanDown) * q11EdgeS003G032082P08AtanP6) / (13 : Rat))) = q11EdgeS003G032082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-150054308065250483483334439092530983017939558280192903101332799039877175169883755667378055537641014817578835722542759994111039255911193085878378591514877 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-150054308065250483483334439092530983017939558280192903101332799039877175169883755667378055537641014817578835722542759994111039255911193085878378591514877 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G032082P08AtanDown * q11EdgeS003G032082P08AtanH0) + (((-q11EdgeS003G032082P08AtanDown) * q11EdgeS003G032082P08AtanP6) / (13 : Rat))) + (q11EdgeS003G032082P08AtanUp - q11EdgeS003G032082P08AtanDown)) = q11EdgeS003G032082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_a72cb0f807825a9c : q11EdgeS003G032082P08AtanShifted.lo = N3.frac (87561173084279407844903550693500078647368622700970025688584060489475865441798648253053119046543653187915703113345566271431399209356595006065903423291928626286503403117) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G032082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0d855b389fe66528 : q11EdgeS003G032082P08AtanShifted.hi = N3.frac (17512234616895850552214491660990329355712700236911743066316518379826702590995297377746748240976108090069093039972640254323651093744755850709527891389930305576850474679) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G032082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P08AtanShifted_exact : atanS q11EdgeS003G032082P08AtanReduced = q11EdgeS003G032082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G032082P08AtanReduced q11EdgeS003G032082P08AtanRatio q11EdgeS003G032082P08AtanIndex q11EdgeS003G032082P08AtanSeries q11EdgeS003G032082P08AtanShifted
    q11EdgeS003G032082P08AtanIndex_exact q11EdgeS003G032082P08AtanRatio_exact q11EdgeS003G032082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G032082P08AtanSeries.lo = N3.frac (-150054308067346009309197819394437226338192190258680353852744850988946295197627864237416709470970979965275636235915598361813155229156271115149182784409347) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b4ee9ee085927c9d
  have hBridge9 : q11EdgeS003G032082P08AtanSeries.hi = N3.frac (-150054308065250483483334439092530983017939558280192903101332799039877175169883755667378055537641014817578835722542759994111039255911193085878378591514877) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e99afeeae797c9b9
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-150054308067346009309197819394437226338192190258680353852744850988946295197627864237416709470970979965275636235915598361813155229156271115149182784409347 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (87561173084279407844903550693500078647368622700970025688584060489475865441798648253053119046543653187915703113345566271431399209356595006065903423291928626286503403117 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS003G032082P08AtanSeries.lo) = N3.frac (87561173084279407844903550693500078647368622700970025688584060489475865441798648253053119046543653187915703113345566271431399209356595006065903423291928626286503403117) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-150054308065250483483334439092530983017939558280192903101332799039877175169883755667378055537641014817578835722542759994111039255911193085878378591514877 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (17512234616895850552214491660990329355712700236911743066316518379826702590995297377746748240976108090069093039972640254323651093744755850709527891389930305576850474679 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS003G032082P08AtanSeries.hi) = N3.frac (17512234616895850552214491660990329355712700236911743066316518379826702590995297377746748240976108090069093039972640254323651093744755850709527891389930305576850474679) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G032082P08AtanShifted.lo = N3.frac (87561173084279407844903550693500078647368622700970025688584060489475865441798648253053119046543653187915703113345566271431399209356595006065903423291928626286503403117) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a72cb0f807825a9c
  have hBridge21 : q11EdgeS003G032082P08AtanShifted.hi = N3.frac (17512234616895850552214491660990329355712700236911743066316518379826702590995297377746748240976108090069093039972640254323651093744755850709527891389930305576850474679) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0d855b389fe66528
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (87561173084279407844903550693500078647368622700970025688584060489475865441798648253053119046543653187915703113345566271431399209356595006065903423291928626286503403117 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (87561173084279407844903550693500078647368622700970025688584060489475865441798648253053119046543653187915703113345566271431399209356595006065903423291928626286503403117 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS003G032082P08AtanSeries.lo) = q11EdgeS003G032082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (17512234616895850552214491660990329355712700236911743066316518379826702590995297377746748240976108090069093039972640254323651093744755850709527891389930305576850474679 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (17512234616895850552214491660990329355712700236911743066316518379826702590995297377746748240976108090069093039972640254323651093744755850709527891389930305576850474679 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS003G032082P08AtanSeries.hi) = q11EdgeS003G032082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G032082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_8057609ba0e77584 : q11EdgeS003G032082P08AtanPositive.lo = N3.frac (51514035827677602307821907190480017264755894832532217594045076555449260817310054513200492194206604439490867402802409832681932000195657431825261468115886822078551112009) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G032082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a6e60bfeb14cd2c8 : q11EdgeS003G032082P08AtanPositive.hi = N3.frac (257570179138587856456377030778296840939838290515125036802618020462969136173872257492669996176050662134558467760002301318603503792473313291985585984115856549581300162963) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G032082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P08AtanPositive_exact : atanP q11EdgeS003G032082P08AtanMagnitude = q11EdgeS003G032082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G032082P08AtanMagnitude q11EdgeS003G032082P08AtanReduced q11EdgeS003G032082P08AtanShifted q11EdgeS003G032082P08AtanPositive
    q11EdgeS003G032082P08AtanReduced_exact q11EdgeS003G032082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082P08AtanMagnitude = N3.frac (23288296138961304109) (9805453675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (9805453675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9805453674999999999 rfl
  have hInt7 : (1 : Int) * 9805453675000000000 < (23288296138961304109 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13482842463961304108 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G032082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G032082P08AtanShifted.lo = N3.frac (87561173084279407844903550693500078647368622700970025688584060489475865441798648253053119046543653187915703113345566271431399209356595006065903423291928626286503403117) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a72cb0f807825a9c
  have hBridge24 : q11EdgeS003G032082P08AtanShifted.hi = N3.frac (17512234616895850552214491660990329355712700236911743066316518379826702590995297377746748240976108090069093039972640254323651093744755850709527891389930305576850474679) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0d855b389fe66528
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) - (17512234616895850552214491660990329355712700236911743066316518379826702590995297377746748240976108090069093039972640254323651093744755850709527891389930305576850474679 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (51514035827677602307821907190480017264755894832532217594045076555449260817310054513200492194206604439490867402802409832681932000195657431825261468115886822078551112009 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G032082P08AtanShifted.hi) = N3.frac (51514035827677602307821907190480017264755894832532217594045076555449260817310054513200492194206604439490867402802409832681932000195657431825261468115886822078551112009) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (87561173084279407844903550693500078647368622700970025688584060489475865441798648253053119046543653187915703113345566271431399209356595006065903423291928626286503403117 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (257570179138587856456377030778296840939838290515125036802618020462969136173872257492669996176050662134558467760002301318603503792473313291985585984115856549581300162963 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G032082P08AtanShifted.lo) = N3.frac (257570179138587856456377030778296840939838290515125036802618020462969136173872257492669996176050662134558467760002301318603503792473313291985585984115856549581300162963) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G032082P08AtanPositive.lo = N3.frac (51514035827677602307821907190480017264755894832532217594045076555449260817310054513200492194206604439490867402802409832681932000195657431825261468115886822078551112009) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8057609ba0e77584
  have hBridge46 : q11EdgeS003G032082P08AtanPositive.hi = N3.frac (257570179138587856456377030778296840939838290515125036802618020462969136173872257492669996176050662134558467760002301318603503792473313291985585984115856549581300162963) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a6e60bfeb14cd2c8
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (51514035827677602307821907190480017264755894832532217594045076555449260817310054513200492194206604439490867402802409832681932000195657431825261468115886822078551112009 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (51514035827677602307821907190480017264755894832532217594045076555449260817310054513200492194206604439490867402802409832681932000195657431825261468115886822078551112009 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G032082P08AtanShifted.hi) = q11EdgeS003G032082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (257570179138587856456377030778296840939838290515125036802618020462969136173872257492669996176050662134558467760002301318603503792473313291985585984115856549581300162963 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (257570179138587856456377030778296840939838290515125036802618020462969136173872257492669996176050662134558467760002301318603503792473313291985585984115856549581300162963 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G032082P08AtanShifted.lo) = q11EdgeS003G032082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G032082P08AtanValue_exact : atanI q11EdgeS003G032082P08AtanArgument = q11EdgeS003G032082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G032082P08AtanArgument q11EdgeS003G032082P08AtanMagnitude q11EdgeS003G032082P08AtanPositive q11EdgeS003G032082P08AtanValue
    q11EdgeS003G032082P08AtanMagnitude_exact q11EdgeS003G032082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082P08AtanArgument = N3.frac (23288296138961304109) (9805453675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (9805453675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9805453674999999999 rfl
  have hInt7 : (0 : Int) * 9805453675000000000 ≤ (23288296138961304109 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23288296138961304109 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G032082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G032082P08AtanPositive.lo = N3.frac (51514035827677602307821907190480017264755894832532217594045076555449260817310054513200492194206604439490867402802409832681932000195657431825261468115886822078551112009) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8057609ba0e77584
  have hBridge10 : q11EdgeS003G032082P08AtanPositive.hi = N3.frac (257570179138587856456377030778296840939838290515125036802618020462969136173872257492669996176050662134558467760002301318603503792473313291985585984115856549581300162963) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a6e60bfeb14cd2c8
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1288934566173 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (51514035827677602307821907190480017264755894832532217594045076555449260817310054513200492194206604439490867402802409832681932000195657431825261468115886822078551112009 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 36545516962735874071148164187376456083555385045250394174000370459368341079697566296271177640392934468663895073927809966719947832350009415251096080575428900630491561984 rfl
  have hInt13 : (51514035827677602307821907190480017264755894832532217594045076555449260817310054513200492194206604439490867402802409832681932000195657431825261468115886822078551112009 : Int) * 1099511627776 < ((1288934566173 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7397971615071585323409350567633911492208865997356988791765481180108180787532540690703568738511751731615606211185865448381756562797972088380729225024571099369508438015 rfl
  have hBridge14 : (rdn q11EdgeS003G032082P08AtanPositive.lo) = N3.frac (1288934566173) 1099511627776 := root129_rdn_cert (1288934566173 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1288934566175 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (257570179138587856456377030778296840939838290515125036802618020462969136173872257492669996176050662134558467760002301318603503792473313291985585984115856549581300162963 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 182741952212185359418351633980301519992438999074018714628485217599578515413894920989213326346670297479193301129946032759058945133774042057981451130646193429902197260287 rfl
  have hInt17 : (257570179138587856456377030778296840939838290515125036802618020462969136173872257492669996176050662134558467760002301318603503792473313291985585984115856549581300162963 : Int) * 1099511627776 ≤ (1288934566175 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 36975490676851937554435939794750317886382256139018200200344040597804093922255613945660405547853133522204205295622344316449576841965865460177675397353806570097802739712 rfl
  have hBridge18 : (rup q11EdgeS003G032082P08AtanPositive.hi) = N3.frac (1288934566175) 1099511627776 := root129_rup_cert (1288934566175 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G032082P08AtanValue.lo = N3.frac (1288934566173) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G032082P08AtanValue.hi = N3.frac (1288934566175) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1288934566173 : Int) * 1099511627776 = (1288934566173 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G032082P08AtanPositive.lo) = q11EdgeS003G032082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1288934566175 : Int) * 1099511627776 = (1288934566175 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G032082P08AtanPositive.hi) = q11EdgeS003G032082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G032082P08 : EV := ⟨⟨((-429928511327 : Rat) / 1099511627776), ((-429928511313 : Rat) / 1099511627776)⟩, ⟨((299417195083 : Rat) / 2199023255552), ((299417195107 : Rat) / 2199023255552)⟩, ⟨((1288934566173 : Rat) / 1099511627776), ((1288934566175 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G032082P08AtU_exact : edge q11EdgeS003G032082P08U q11EdgeS003G032082Y = q11EdgeS003G032082P08 := by
  refine q11Edge082_exact q11EdgeS003G032082P08U q11EdgeS003G032082Y q11EdgeS003G032082P08LogArgument q11EdgeS003G032082P08AtanArgument q11EdgeS003G032082P08LogValue q11EdgeS003G032082P08AtanValue q11EdgeS003G032082P08
    q11EdgeS003G032082P08LogArgument_exact q11EdgeS003G032082P08AtanArgument_exact q11EdgeS003G032082P08LogValue_exact q11EdgeS003G032082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082P08U = N3.frac (1374009472198716942431) (1301057368805372845000) := rfl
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
  have hInt18 : (0 : Int) * 1301057368805372845000 ≤ (1374009472198716942431 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1374009472198716942431 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G032082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (260211473761074569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260211473761074568 rfl
  have hInt22 : (0 : Int) * 260211473761074569 ≤ (115704353365000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 115704353365000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G032082P08LogValue.lo = N3.frac (299417195083) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G032082P08LogValue.hi = N3.frac (299417195107) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (299417195083 : Int) * (2199023255552 : Int) = (299417195083 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P08LogValue.lo) = N3.frac (299417195083) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (299417195107 : Int) * (2199023255552 : Int) = (299417195107 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P08LogValue.hi) = N3.frac (299417195107) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G032082P08AtanValue.lo = N3.frac (1288934566173) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G032082P08AtanValue.hi = N3.frac (1288934566175) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((299417195083 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1899606060469 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1899606060469) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2861055410810310122681076285440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1374009472198716942431 : Int) * (-1899606060469 : Int) * (2861055410810310122681076285440000 : Int) = (-2610076720530494670527796977860139 : Int) * 1301057368805372845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G032082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P08LogValue.lo) - (1 : Rat))) = N3.frac (-2610076720530494670527796977860139) (2861055410810310122681076285440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (260211473761074569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4470399079391109566689181696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (115704353365000000 : Int) * (1288934566173 : Int) * (4470399079391109566689181696 : Int) = (2330239695450683870658515625 : Int) * 260211473761074569 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G032082Y * q11EdgeS003G032082P08AtanValue.lo) = N3.frac (2330239695450683870658515625) (4470399079391109566689181696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2861055410810310122681076285440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4470399079391109566689181696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2861055410810310122681076285440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2610076720530494670527796977860139 : Int) * 4470399079391109566689181696 + (2330239695450683870658515625 : Int) * 2861055410810310122681076285440000) * (2861055410810310122681076285440000 : Int) = (-1118723315442056993306346977860139 : Int) * 2861055410810310122681076285440000 * 4470399079391109566689181696 := rfl
  have hBridge57 : ((q11EdgeS003G032082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082P08AtanValue.lo)) = N3.frac (-1118723315442056993306346977860139) (2861055410810310122681076285440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((299417195107 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1899606060445 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1899606060445) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (572211082162062024536215257088000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1374009472198716942431 : Int) * (-1899606060445 : Int) * (572211082162062024536215257088000 : Int) = (-522015344099503688639005554248359 : Int) * 1301057368805372845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G032082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P08LogValue.hi) - (1 : Rat))) = N3.frac (-522015344099503688639005554248359) (572211082162062024536215257088000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (260211473761074569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4470399079391109566689181696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (115704353365000000 : Int) * (1288934566175 : Int) * (4470399079391109566689181696 : Int) = (2330239695454299631701171875 : Int) * 260211473761074569 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G032082Y * q11EdgeS003G032082P08AtanValue.hi) = N3.frac (2330239695454299631701171875) (4470399079391109566689181696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (572211082162062024536215257088000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4470399079391109566689181696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (572211082162062024536215257088000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-522015344099503688639005554248359 : Int) * 4470399079391109566689181696 + (2330239695454299631701171875 : Int) * 572211082162062024536215257088000) * (572211082162062024536215257088000 : Int) = (-223744663081353335781255554248359 : Int) * 572211082162062024536215257088000 * 4470399079391109566689181696 := rfl
  have hBridge77 : ((q11EdgeS003G032082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082P08AtanValue.hi)) = N3.frac (-223744663081353335781255554248359) (572211082162062024536215257088000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2861055410810310122681076285440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-429928511327 : Int) * 2861055410810310122681076285440000 ≤ (-1118723315442056993306346977860139 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1075452107447963534082460023259136 rfl
  have hInt80 : (-1118723315442056993306346977860139 : Int) * 1099511627776 < ((-429928511327 : Int)+1) * 2861055410810310122681076285440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1785603303362346588598616262180863 rfl
  have hBridge81 : (rdn ((q11EdgeS003G032082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082P08AtanValue.lo))) = N3.frac (-429928511327) 1099511627776 := root129_rdn_cert (-429928511327 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (572211082162062024536215257088000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-429928511313 : Int)-1) * 572211082162062024536215257088000 < (-223744663081353335781255554248359 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 536768559532167639043350426812415 rfl
  have hInt84 : (-223744663081353335781255554248359 : Int) * 1099511627776 ≤ (-429928511313 : Int) * 572211082162062024536215257088000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35442522629894385492864830275584 rfl
  have hBridge85 : (rup ((q11EdgeS003G032082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082P08AtanValue.hi))) = N3.frac (-429928511313) 1099511627776 := root129_rup_cert (-429928511313 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G032082P08.g.lo = N3.frac (-429928511327) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-429928511327 : Int) * 1099511627776 = (-429928511327 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G032082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082P08AtanValue.lo))) = q11EdgeS003G032082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G032082P08.g.hi = N3.frac (-429928511313) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-429928511313 : Int) * 1099511627776 = (-429928511313 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G032082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082P08AtanValue.hi))) = q11EdgeS003G032082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G032082P08.l.lo = N3.frac (299417195083) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (299417195083 : Int) * 2199023255552 = (299417195083 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P08LogValue.lo) = q11EdgeS003G032082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G032082P08.l.hi = N3.frac (299417195107) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (299417195107 : Int) * 2199023255552 = (299417195107 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P08LogValue.hi) = q11EdgeS003G032082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G032082P08.a.lo = N3.frac (1288934566173) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1288934566173 : Int) * 1099511627776 = (1288934566173 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G032082P08AtanValue.lo = q11EdgeS003G032082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G032082P08.a.hi = N3.frac (1288934566175) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1288934566175 : Int) * 1099511627776 = (1288934566175 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G032082P08AtanValue.hi = q11EdgeS003G032082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G032082P08_exact : edge (q11EdgeS003G032082X - pinnedEdge 8) q11EdgeS003G032082Y = q11EdgeS003G032082P08 := by
  rw [q11EdgeS003G032082P08U_exact]
  exact q11EdgeS003G032082P08AtU_exact

end Li2Lean.P0.Q11Data
end
