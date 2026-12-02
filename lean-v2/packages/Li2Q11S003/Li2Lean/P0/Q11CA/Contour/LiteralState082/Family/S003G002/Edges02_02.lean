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
def q11EdgeS003G002082P02U : Rat := ((9503131103404877645909 : Rat) / 5044400025523104205000)
def q11EdgeS003G002082P02LogArgument : Rat := ((91473691637729761115860903123410813584436281 : Rat) / 25445971617497494354832848259288682025000000)
def q11EdgeS003G002082P02AtanArgument : Rat := ((9503131103404877645909 : Rat) / 1078976769550000000000)
theorem q11EdgeS003G002082P02U_exact : q11EdgeS003G002082X - pinnedEdge 2 = q11EdgeS003G002082P02U := by
  have hBridge1 : q11EdgeS003G002082X = N3.frac (12025331116166429748409) (5044400025523104205000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12025331116166429748409 : Int) * 32 - (16 : Int) * 5044400025523104205000) * (5044400025523104205000 : Int) = (9503131103404877645909 : Int) * 5044400025523104205000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G002082X - pinnedEdge 2) = N3.frac (9503131103404877645909) (5044400025523104205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G002082P02U = N3.frac (9503131103404877645909) (5044400025523104205000) := rfl
  have hInt9 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9503131103404877645909 : Int) * 5044400025523104205000 = (9503131103404877645909 : Int) * 5044400025523104205000 := rfl
  have hBridge12 : (q11EdgeS003G002082X - pinnedEdge 2) = q11EdgeS003G002082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G002082P02LogArgument_exact : q11EdgeS003G002082P02U ^ 2 + q11EdgeS003G002082Y ^ 2 = q11EdgeS003G002082P02LogArgument := by
  have hBridge1 : q11EdgeS003G002082P02U = N3.frac (9503131103404877645909) (5044400025523104205000) := rfl
  have hInt2 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25445971617497494354832848259288682025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9503131103404877645909 : Int) * (9503131103404877645909 : Int) * (25445971617497494354832848259288682025000000 : Int) = (90309500768501207308658403123410813584436281 : Int) * 5044400025523104205000 * 5044400025523104205000 := rfl
  have hBridge6 : (q11EdgeS003G002082P02U * q11EdgeS003G002082P02U) = N3.frac (90309500768501207308658403123410813584436281) (25445971617497494354832848259288682025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P02U ^ 2) = (q11EdgeS003G002082P02U * q11EdgeS003G002082P02U) := pow_two q11EdgeS003G002082P02U
  have hBridge8 : (q11EdgeS003G002082P02U ^ 2) = N3.frac (90309500768501207308658403123410813584436281) (25445971617497494354832848259288682025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((90309500768501207308658403123410813584436281 : Int) * 1017838864699899774193313930371547281 + (46567634769142152288100000000000000 : Int) * 25445971617497494354832848259288682025000000) * (25445971617497494354832848259288682025000000 : Int) = (91473691637729761115860903123410813584436281 : Int) * 25445971617497494354832848259288682025000000 * 1017838864699899774193313930371547281 := rfl
  have hBridge21 : ((q11EdgeS003G002082P02U ^ 2) + (q11EdgeS003G002082Y ^ 2)) = N3.frac (91473691637729761115860903123410813584436281) (25445971617497494354832848259288682025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G002082P02LogArgument = N3.frac (91473691637729761115860903123410813584436281) (25445971617497494354832848259288682025000000) := rfl
  have hInt23 : (25445971617497494354832848259288682025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25445971617497494354832848259288682025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (91473691637729761115860903123410813584436281 : Int) * 25445971617497494354832848259288682025000000 = (91473691637729761115860903123410813584436281 : Int) * 25445971617497494354832848259288682025000000 := rfl
  have hBridge26 : ((q11EdgeS003G002082P02U ^ 2) + (q11EdgeS003G002082Y ^ 2)) = q11EdgeS003G002082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G002082P02AtanArgument_exact : q11EdgeS003G002082P02U / q11EdgeS003G002082Y = q11EdgeS003G002082P02AtanArgument := by
  have hBridge1 : q11EdgeS003G002082P02U = N3.frac (9503131103404877645909) (5044400025523104205000) := rfl
  have hBridge2 : q11EdgeS003G002082Y = N3.frac (215795353910000000) (1008880005104620841) := rfl
  have hInt3 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1008880005104620841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1078976769550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (215795353910000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9503131103404877645909 : Int) * 1008880005104620841 * (1078976769550000000000 : Int) = (9503131103404877645909 : Int) * 5044400025523104205000 * (215795353910000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G002082P02U / q11EdgeS003G002082Y) = N3.frac (9503131103404877645909) (1078976769550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G002082P02AtanArgument = N3.frac (9503131103404877645909) (1078976769550000000000) := rfl
  have hInt10 : (1078976769550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1078976769550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9503131103404877645909 : Int) * 1078976769550000000000 = (9503131103404877645909 : Int) * 1078976769550000000000 := rfl
  have hBridge13 : (q11EdgeS003G002082P02U / q11EdgeS003G002082Y) = q11EdgeS003G002082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G002082P02LogK : Int := 2
def q11EdgeS003G002082P02LogDown : Rat := ((988136640085 : Rat) / 1099511627776)
def q11EdgeS003G002082P02LogUp : Rat := ((494068320043 : Rat) / 549755813888)
def q11EdgeS003G002082P02LogY : Rat := ((-111374987691 : Rat) / 2087648267861)
theorem q11EdgeS003G002082P02LogK_exact : logRed q11EdgeS003G002082P02LogArgument = q11EdgeS003G002082P02LogK := by
  have hBridge1 : q11EdgeS003G002082P02LogArgument = N3.frac (91473691637729761115860903123410813584436281) (25445971617497494354832848259288682025000000) := rfl
  have hInt2 : (25445971617497494354832848259288682025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-8721376521198019276173005066446748506589879 : Int) * 91473691637729761115860903123410813584436281 + (31351780098977487471925203720181360834253195 : Int) * 25445971617497494354832848259288682025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G002082P02LogArgument.num = (91473691637729761115860903123410813584436281 : Int) ∧ q11EdgeS003G002082P02LogArgument.den = (25445971617497494354832848259288682025000000 : Nat) := N3.canonical hInt2 (-8721376521198019276173005066446748506589879) (31351780098977487471925203720181360834253195) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 91473691637729761115860903123410813584436281 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (91473691637729761115860903123410813584436281 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 91473691637729761115860903123410813584436281 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25445971617497494354832848259288682025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25445971617497494354832848259288682025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25445971617497494354832848259288682025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25445971617497494354832848259288682025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (101783886469989977419331393037154728100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (91473691637729761115860903123410813584436281 : Int) * 1 * (101783886469989977419331393037154728100000000 : Int) = (91473691637729761115860903123410813584436281 : Int) * 25445971617497494354832848259288682025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G002082P02LogArgument / pow2z (2 : Int)) = N3.frac (91473691637729761115860903123410813584436281) (101783886469989977419331393037154728100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (101783886469989977419331393037154728100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101783886469989977419331393037154728099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (91473691637729761115860903123410813584436281 : Int) * 3 ≤ (4 : Int) * 101783886469989977419331393037154728100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 132714470966770626329742862778386471646691157 rfl
  have hBridge42 : (q11EdgeS003G002082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (101783886469989977419331393037154728100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101783886469989977419331393037154728099999999 rfl
  have hInt45 : (2 : Int) * 101783886469989977419331393037154728100000000 ≤ (91473691637729761115860903123410813584436281 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70853301973209328508919923295922984553308843 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G002082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G002082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G002082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 91473691637729761115860903123410813584436281 : Int) - (Nat.log2 25445971617497494354832848259288682025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G002082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G002082P02LogDown_exact : rdn (q11EdgeS003G002082P02LogArgument / pow2z q11EdgeS003G002082P02LogK) = q11EdgeS003G002082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G002082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G002082P02LogK]
  have hBridge8 : pow2z q11EdgeS003G002082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082P02LogArgument = N3.frac (91473691637729761115860903123410813584436281) (25445971617497494354832848259288682025000000) := rfl
  have hInt10 : (25445971617497494354832848259288682025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101783886469989977419331393037154728100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91473691637729761115860903123410813584436281 : Int) * 1 * (101783886469989977419331393037154728100000000 : Int) = (91473691637729761115860903123410813584436281 : Int) * 25445971617497494354832848259288682025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082P02LogArgument / pow2z q11EdgeS003G002082P02LogK) = N3.frac (91473691637729761115860903123410813584436281) (101783886469989977419331393037154728100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101783886469989977419331393037154728100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (988136640085 : Int) * 101783886469989977419331393037154728100000000 ≤ (91473691637729761115860903123410813584436281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31141470936709881922229664378292653161741056 rfl
  have hInt18 : (91473691637729761115860903123410813584436281 : Int) * 1099511627776 < ((988136640085 : Int)+1) * 101783886469989977419331393037154728100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70642415533280095497101728658862074938258943 rfl
  have hBridge19 : (rdn (q11EdgeS003G002082P02LogArgument / pow2z q11EdgeS003G002082P02LogK)) = N3.frac (988136640085) 1099511627776 := root129_rdn_cert (988136640085 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G002082P02LogDown = N3.frac (988136640085) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (988136640085 : Int) * 1099511627776 = (988136640085 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G002082P02LogArgument / pow2z q11EdgeS003G002082P02LogK)) = q11EdgeS003G002082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G002082P02LogUp_exact : rup (q11EdgeS003G002082P02LogArgument / pow2z q11EdgeS003G002082P02LogK) = q11EdgeS003G002082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G002082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G002082P02LogK]
  have hBridge8 : pow2z q11EdgeS003G002082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082P02LogArgument = N3.frac (91473691637729761115860903123410813584436281) (25445971617497494354832848259288682025000000) := rfl
  have hInt10 : (25445971617497494354832848259288682025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101783886469989977419331393037154728100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91473691637729761115860903123410813584436281 : Int) * 1 * (101783886469989977419331393037154728100000000 : Int) = (91473691637729761115860903123410813584436281 : Int) * 25445971617497494354832848259288682025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082P02LogArgument / pow2z q11EdgeS003G002082P02LogK) = N3.frac (91473691637729761115860903123410813584436281) (101783886469989977419331393037154728100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101783886469989977419331393037154728100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((988136640086 : Int)-1) * 101783886469989977419331393037154728100000000 < (91473691637729761115860903123410813584436281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31141470936709881922229664378292653161741055 rfl
  have hInt18 : (91473691637729761115860903123410813584436281 : Int) * 1099511627776 ≤ (988136640086 : Int) * 101783886469989977419331393037154728100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70642415533280095497101728658862074938258944 rfl
  have hBridge19 : (rup (q11EdgeS003G002082P02LogArgument / pow2z q11EdgeS003G002082P02LogK)) = N3.frac (988136640086) 1099511627776 := root129_rup_cert (988136640086 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G002082P02LogUp = N3.frac (494068320043) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (988136640086 : Int) * 549755813888 = (494068320043 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G002082P02LogArgument / pow2z q11EdgeS003G002082P02LogK)) = q11EdgeS003G002082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G002082P02LogY_exact : logCoordinate q11EdgeS003G002082P02LogDown = q11EdgeS003G002082P02LogY := by
  have hBridge1 : q11EdgeS003G002082P02LogDown = N3.frac (988136640085) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((988136640085 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-111374987691 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G002082P02LogDown - (1 : Rat)) = N3.frac (-111374987691) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((988136640085 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2087648267861 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G002082P02LogDown + (1 : Rat)) = N3.frac (2087648267861) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2087648267861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2087648267861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-111374987691 : Int) * 1099511627776 * (2087648267861 : Int) = (-111374987691 : Int) * 1099511627776 * (2087648267861 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G002082P02LogDown - (1 : Rat)) / (q11EdgeS003G002082P02LogDown + (1 : Rat))) = N3.frac (-111374987691) (2087648267861) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G002082P02LogDown = ((q11EdgeS003G002082P02LogDown - (1 : Rat)) / (q11EdgeS003G002082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G002082P02LogDown = N3.frac (-111374987691) (2087648267861) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G002082P02LogY = N3.frac (-111374987691) (2087648267861) := rfl
  have hInt23 : (2087648267861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2087648267861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-111374987691 : Int) * 2087648267861 = (-111374987691 : Int) * 2087648267861 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G002082P02LogDown = q11EdgeS003G002082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G002082P02LogH0 : Rat := ((55087602731680427787498698034634722843455211804125711138970378546294976149057865223681340338527576881071493872736873977801732 : Rat) / 55035300130911510003428469015480661507368328562285949618889547073865382776982766560038188101584606637759057581536938899821035)
def q11EdgeS003G002082P02LogH1 : Rat := ((12649378895966105684178287155215899378685954995807161080822429972299209224546701376059581172914651811 : Rat) / 37883311492527268404801678413318330820914170881569989742863661032559882517304548569615367470306306505)
def q11EdgeS003G002082P02LogH2 : Rat := ((580665451089645331741614665056651065759861376221150483431958754175625305632 : Rat) / 2897423787250270895877924266573512629477167167793012966644379594101249740635)
def q11EdgeS003G002082P02LogH3 : Rat := ((19036709440423955915704372252596596461090025698421 : Rat) / 132961944542461942950041242792554566301929760131287)
def q11EdgeS003G002082P02LogH4 : Rat := ((4368424334934718479479260 : Rat) / 39224477612727302449637889)
def q11EdgeS003G002082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G002082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G002082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G002082P02LogP1 : Rat := ((12404387883170401511481 : Rat) / 4358275290303033605515321)
def q11EdgeS003G002082P02LogP2 : Rat := ((153868838756144674577548640244561009374813361 : Rat) / 18994563506065991850005891827507795185989965733041)
def q11EdgeS003G002082P02LogP3 : Rat := ((1908648759064221275818595821417081904788653762061691970566673697641 : Rat) / 82783536778579168453654979044957503699347633365514656189839416974321421161)
def q11EdgeS003G002082P02LogP4 : Rat := ((23675619540164449446025869217808209592515437909888778111090129105185628646167553584116321 : Rat) / 360793442785973984807635032507793626865849246491142759455844390786284595402900462567765404479107681)
def q11EdgeS003G002082P02LogP5 : Rat := ((293681568150568289890542475002827864130664215616398278803553680660000230572401557222951836343651922972120981401 : Rat) / 1572437146597471714383670543299447471639095101779598560539701344967582365056650473143948231473845903935973073758198254280601)
def q11EdgeS003G002082P02LogP6 : Rat := ((3642940085477391797789243619608366158344694052730878272114370564516370694348088867574060619388664043102449684714434365138123488964881 : Rat) / 6853113961570369847251944128679826745493891629928604250682393229949301026670913736277660524316787379379771723541238241338347360290795685190738587921)
theorem q11EdgeS003G002082P02LogH6_exact : hsum (q11EdgeS003G002082P02LogY ^ 2) 6 0 = q11EdgeS003G002082P02LogH6 := by
  have hBridge1 : q11EdgeS003G002082P02LogY = N3.frac (-111374987691) (2087648267861) := rfl
  have hInt2 : (2087648267861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2087648267861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4358275290303033605515321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-111374987691 : Int) * (-111374987691 : Int) * (4358275290303033605515321 : Int) = (12404387883170401511481 : Int) * 2087648267861 * 2087648267861 := rfl
  have hBridge6 : (q11EdgeS003G002082P02LogY * q11EdgeS003G002082P02LogY) = N3.frac (12404387883170401511481) (4358275290303033605515321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P02LogY ^ 2) = (q11EdgeS003G002082P02LogY * q11EdgeS003G002082P02LogY) := pow_two q11EdgeS003G002082P02LogY
  have hBridge8 : (q11EdgeS003G002082P02LogY ^ 2) = N3.frac (12404387883170401511481) (4358275290303033605515321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G002082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G002082P02LogH5_exact : hsum (q11EdgeS003G002082P02LogY ^ 2) 5 1 = q11EdgeS003G002082P02LogH5 := by
  have hBridge1 : q11EdgeS003G002082P02LogY = N3.frac (-111374987691) (2087648267861) := rfl
  have hInt2 : (2087648267861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2087648267861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4358275290303033605515321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-111374987691 : Int) * (-111374987691 : Int) * (4358275290303033605515321 : Int) = (12404387883170401511481 : Int) * 2087648267861 * 2087648267861 := rfl
  have hBridge6 : (q11EdgeS003G002082P02LogY * q11EdgeS003G002082P02LogY) = N3.frac (12404387883170401511481) (4358275290303033605515321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P02LogY ^ 2) = (q11EdgeS003G002082P02LogY * q11EdgeS003G002082P02LogY) := pow_two q11EdgeS003G002082P02LogY
  have hBridge8 : (q11EdgeS003G002082P02LogY ^ 2) = N3.frac (12404387883170401511481) (4358275290303033605515321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4358275290303033605515321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12404387883170401511481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4358275290303033605515321 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G002082P02LogY ^ 2) * q11EdgeS003G002082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G002082P02LogY ^ 2) * q11EdgeS003G002082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G002082P02LogY ^ 2) * q11EdgeS003G002082P02LogH6)) = q11EdgeS003G002082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082P02LogY ^ 2) 5 0 q11EdgeS003G002082P02LogH6 q11EdgeS003G002082P02LogH5 q11EdgeS003G002082P02LogH6_exact hBridge32
theorem q11EdgeS003G002082P02LogH4_exact : hsum (q11EdgeS003G002082P02LogY ^ 2) 4 2 = q11EdgeS003G002082P02LogH4 := by
  have hBridge1 : q11EdgeS003G002082P02LogY = N3.frac (-111374987691) (2087648267861) := rfl
  have hInt2 : (2087648267861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2087648267861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4358275290303033605515321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-111374987691 : Int) * (-111374987691 : Int) * (4358275290303033605515321 : Int) = (12404387883170401511481 : Int) * 2087648267861 * 2087648267861 := rfl
  have hBridge6 : (q11EdgeS003G002082P02LogY * q11EdgeS003G002082P02LogY) = N3.frac (12404387883170401511481) (4358275290303033605515321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P02LogY ^ 2) = (q11EdgeS003G002082P02LogY * q11EdgeS003G002082P02LogY) := pow_two q11EdgeS003G002082P02LogY
  have hBridge8 : (q11EdgeS003G002082P02LogY ^ 2) = N3.frac (12404387883170401511481) (4358275290303033605515321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082P02LogH4 = N3.frac (4368424334934718479479260) (39224477612727302449637889) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4358275290303033605515321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4358275290303033605515321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12404387883170401511481 : Int) * (1 : Int) * (4358275290303033605515321 : Int) = (1127671625742763773771 : Int) * 4358275290303033605515321 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G002082P02LogY ^ 2) * q11EdgeS003G002082P02LogH5) = N3.frac (1127671625742763773771) (4358275290303033605515321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4358275290303033605515321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (39224477612727302449637889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4358275290303033605515321 + (1127671625742763773771 : Int) * 9) * (39224477612727302449637889 : Int) = (4368424334934718479479260 : Int) * 9 * 4358275290303033605515321 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G002082P02LogY ^ 2) * q11EdgeS003G002082P02LogH5)) = N3.frac (4368424334934718479479260) (39224477612727302449637889) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (39224477612727302449637889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39224477612727302449637889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4368424334934718479479260 : Int) * 39224477612727302449637889 = (4368424334934718479479260 : Int) * 39224477612727302449637889 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G002082P02LogY ^ 2) * q11EdgeS003G002082P02LogH5)) = q11EdgeS003G002082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082P02LogY ^ 2) 4 1 q11EdgeS003G002082P02LogH5 q11EdgeS003G002082P02LogH4 q11EdgeS003G002082P02LogH5_exact hBridge32
theorem q11EdgeS003G002082P02LogH3_exact : hsum (q11EdgeS003G002082P02LogY ^ 2) 3 3 = q11EdgeS003G002082P02LogH3 := by
  have hBridge1 : q11EdgeS003G002082P02LogY = N3.frac (-111374987691) (2087648267861) := rfl
  have hInt2 : (2087648267861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2087648267861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4358275290303033605515321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-111374987691 : Int) * (-111374987691 : Int) * (4358275290303033605515321 : Int) = (12404387883170401511481 : Int) * 2087648267861 * 2087648267861 := rfl
  have hBridge6 : (q11EdgeS003G002082P02LogY * q11EdgeS003G002082P02LogY) = N3.frac (12404387883170401511481) (4358275290303033605515321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P02LogY ^ 2) = (q11EdgeS003G002082P02LogY * q11EdgeS003G002082P02LogY) := pow_two q11EdgeS003G002082P02LogY
  have hBridge8 : (q11EdgeS003G002082P02LogY ^ 2) = N3.frac (12404387883170401511481) (4358275290303033605515321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082P02LogH3 = N3.frac (19036709440423955915704372252596596461090025698421) (132961944542461942950041242792554566301929760131287) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082P02LogH4 = N3.frac (4368424334934718479479260) (39224477612727302449637889) := rfl
  have hInt19 : (4358275290303033605515321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (39224477612727302449637889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18994563506065991850005891827507795185989965733041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12404387883170401511481 : Int) * (4368424334934718479479260 : Int) * (18994563506065991850005891827507795185989965733041 : Int) = (6020847765423437956925775012685896442865709340 : Int) * 4358275290303033605515321 * 39224477612727302449637889 := rfl
  have hBridge23 : ((q11EdgeS003G002082P02LogY ^ 2) * q11EdgeS003G002082P02LogH4) = N3.frac (6020847765423437956925775012685896442865709340) (18994563506065991850005891827507795185989965733041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18994563506065991850005891827507795185989965733041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (132961944542461942950041242792554566301929760131287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18994563506065991850005891827507795185989965733041 + (6020847765423437956925775012685896442865709340 : Int) * 7) * (132961944542461942950041242792554566301929760131287 : Int) = (19036709440423955915704372252596596461090025698421 : Int) * 7 * 18994563506065991850005891827507795185989965733041 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G002082P02LogY ^ 2) * q11EdgeS003G002082P02LogH4)) = N3.frac (19036709440423955915704372252596596461090025698421) (132961944542461942950041242792554566301929760131287) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (132961944542461942950041242792554566301929760131287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (132961944542461942950041242792554566301929760131287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19036709440423955915704372252596596461090025698421 : Int) * 132961944542461942950041242792554566301929760131287 = (19036709440423955915704372252596596461090025698421 : Int) * 132961944542461942950041242792554566301929760131287 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G002082P02LogY ^ 2) * q11EdgeS003G002082P02LogH4)) = q11EdgeS003G002082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082P02LogY ^ 2) 3 2 q11EdgeS003G002082P02LogH4 q11EdgeS003G002082P02LogH3 q11EdgeS003G002082P02LogH4_exact hBridge32
theorem q11EdgeS003G002082P02LogH2_exact : hsum (q11EdgeS003G002082P02LogY ^ 2) 2 4 = q11EdgeS003G002082P02LogH2 := by
  have hBridge1 : q11EdgeS003G002082P02LogY = N3.frac (-111374987691) (2087648267861) := rfl
  have hInt2 : (2087648267861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2087648267861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4358275290303033605515321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-111374987691 : Int) * (-111374987691 : Int) * (4358275290303033605515321 : Int) = (12404387883170401511481 : Int) * 2087648267861 * 2087648267861 := rfl
  have hBridge6 : (q11EdgeS003G002082P02LogY * q11EdgeS003G002082P02LogY) = N3.frac (12404387883170401511481) (4358275290303033605515321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P02LogY ^ 2) = (q11EdgeS003G002082P02LogY * q11EdgeS003G002082P02LogY) := pow_two q11EdgeS003G002082P02LogY
  have hBridge8 : (q11EdgeS003G002082P02LogY ^ 2) = N3.frac (12404387883170401511481) (4358275290303033605515321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082P02LogH2 = N3.frac (580665451089645331741614665056651065759861376221150483431958754175625305632) (2897423787250270895877924266573512629477167167793012966644379594101249740635) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082P02LogH3 = N3.frac (19036709440423955915704372252596596461090025698421) (132961944542461942950041242792554566301929760131287) := rfl
  have hInt19 : (4358275290303033605515321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (132961944542461942950041242792554566301929760131287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (579484757450054179175584853314702525895433433558602593328875918820249948127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12404387883170401511481 : Int) * (19036709440423955915704372252596596461090025698421 : Int) * (579484757450054179175584853314702525895433433558602593328875918820249948127 : Int) = (236138727918230513205962348389707972885588532509578020616567071075071501 : Int) * 4358275290303033605515321 * 132961944542461942950041242792554566301929760131287 := rfl
  have hBridge23 : ((q11EdgeS003G002082P02LogY ^ 2) * q11EdgeS003G002082P02LogH3) = N3.frac (236138727918230513205962348389707972885588532509578020616567071075071501) (579484757450054179175584853314702525895433433558602593328875918820249948127) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (579484757450054179175584853314702525895433433558602593328875918820249948127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2897423787250270895877924266573512629477167167793012966644379594101249740635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 579484757450054179175584853314702525895433433558602593328875918820249948127 + (236138727918230513205962348389707972885588532509578020616567071075071501 : Int) * 5) * (2897423787250270895877924266573512629477167167793012966644379594101249740635 : Int) = (580665451089645331741614665056651065759861376221150483431958754175625305632 : Int) * 5 * 579484757450054179175584853314702525895433433558602593328875918820249948127 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G002082P02LogY ^ 2) * q11EdgeS003G002082P02LogH3)) = N3.frac (580665451089645331741614665056651065759861376221150483431958754175625305632) (2897423787250270895877924266573512629477167167793012966644379594101249740635) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2897423787250270895877924266573512629477167167793012966644379594101249740635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2897423787250270895877924266573512629477167167793012966644379594101249740635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (580665451089645331741614665056651065759861376221150483431958754175625305632 : Int) * 2897423787250270895877924266573512629477167167793012966644379594101249740635 = (580665451089645331741614665056651065759861376221150483431958754175625305632 : Int) * 2897423787250270895877924266573512629477167167793012966644379594101249740635 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G002082P02LogY ^ 2) * q11EdgeS003G002082P02LogH3)) = q11EdgeS003G002082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082P02LogY ^ 2) 2 3 q11EdgeS003G002082P02LogH3 q11EdgeS003G002082P02LogH2 q11EdgeS003G002082P02LogH3_exact hBridge32
theorem q11EdgeS003G002082P02LogH1_exact : hsum (q11EdgeS003G002082P02LogY ^ 2) 1 5 = q11EdgeS003G002082P02LogH1 := by
  have hBridge1 : q11EdgeS003G002082P02LogY = N3.frac (-111374987691) (2087648267861) := rfl
  have hInt2 : (2087648267861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2087648267861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4358275290303033605515321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-111374987691 : Int) * (-111374987691 : Int) * (4358275290303033605515321 : Int) = (12404387883170401511481 : Int) * 2087648267861 * 2087648267861 := rfl
  have hBridge6 : (q11EdgeS003G002082P02LogY * q11EdgeS003G002082P02LogY) = N3.frac (12404387883170401511481) (4358275290303033605515321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P02LogY ^ 2) = (q11EdgeS003G002082P02LogY * q11EdgeS003G002082P02LogY) := pow_two q11EdgeS003G002082P02LogY
  have hBridge8 : (q11EdgeS003G002082P02LogY ^ 2) = N3.frac (12404387883170401511481) (4358275290303033605515321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082P02LogH1 = N3.frac (12649378895966105684178287155215899378685954995807161080822429972299209224546701376059581172914651811) (37883311492527268404801678413318330820914170881569989742863661032559882517304548569615367470306306505) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082P02LogH2 = N3.frac (580665451089645331741614665056651065759861376221150483431958754175625305632) (2897423787250270895877924266573512629477167167793012966644379594101249740635) := rfl
  have hInt19 : (4358275290303033605515321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2897423787250270895877924266573512629477167167793012966644379594101249740635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12627770497509089468267226137772776940304723627189996580954553677519960839101516189871789156768768835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12404387883170401511481 : Int) * (580665451089645331741614665056651065759861376221150483431958754175625305632 : Int) * (12627770497509089468267226137772776940304723627189996580954553677519960839101516189871789156768768835 : Int) = (7202799485672071970353672481040812793743789539054833289292098259749461815061728729264005381960992 : Int) * 4358275290303033605515321 * 2897423787250270895877924266573512629477167167793012966644379594101249740635 := rfl
  have hBridge23 : ((q11EdgeS003G002082P02LogY ^ 2) * q11EdgeS003G002082P02LogH2) = N3.frac (7202799485672071970353672481040812793743789539054833289292098259749461815061728729264005381960992) (12627770497509089468267226137772776940304723627189996580954553677519960839101516189871789156768768835) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12627770497509089468267226137772776940304723627189996580954553677519960839101516189871789156768768835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37883311492527268404801678413318330820914170881569989742863661032559882517304548569615367470306306505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12627770497509089468267226137772776940304723627189996580954553677519960839101516189871789156768768835 + (7202799485672071970353672481040812793743789539054833289292098259749461815061728729264005381960992 : Int) * 3) * (37883311492527268404801678413318330820914170881569989742863661032559882517304548569615367470306306505 : Int) = (12649378895966105684178287155215899378685954995807161080822429972299209224546701376059581172914651811 : Int) * 3 * 12627770497509089468267226137772776940304723627189996580954553677519960839101516189871789156768768835 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G002082P02LogY ^ 2) * q11EdgeS003G002082P02LogH2)) = N3.frac (12649378895966105684178287155215899378685954995807161080822429972299209224546701376059581172914651811) (37883311492527268404801678413318330820914170881569989742863661032559882517304548569615367470306306505) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37883311492527268404801678413318330820914170881569989742863661032559882517304548569615367470306306505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37883311492527268404801678413318330820914170881569989742863661032559882517304548569615367470306306505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12649378895966105684178287155215899378685954995807161080822429972299209224546701376059581172914651811 : Int) * 37883311492527268404801678413318330820914170881569989742863661032559882517304548569615367470306306505 = (12649378895966105684178287155215899378685954995807161080822429972299209224546701376059581172914651811 : Int) * 37883311492527268404801678413318330820914170881569989742863661032559882517304548569615367470306306505 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G002082P02LogY ^ 2) * q11EdgeS003G002082P02LogH2)) = q11EdgeS003G002082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082P02LogY ^ 2) 1 4 q11EdgeS003G002082P02LogH2 q11EdgeS003G002082P02LogH1 q11EdgeS003G002082P02LogH2_exact hBridge32
theorem q11EdgeS003G002082P02LogH0_exact : hsum (q11EdgeS003G002082P02LogY ^ 2) 0 6 = q11EdgeS003G002082P02LogH0 := by
  have hBridge1 : q11EdgeS003G002082P02LogY = N3.frac (-111374987691) (2087648267861) := rfl
  have hInt2 : (2087648267861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2087648267861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4358275290303033605515321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-111374987691 : Int) * (-111374987691 : Int) * (4358275290303033605515321 : Int) = (12404387883170401511481 : Int) * 2087648267861 * 2087648267861 := rfl
  have hBridge6 : (q11EdgeS003G002082P02LogY * q11EdgeS003G002082P02LogY) = N3.frac (12404387883170401511481) (4358275290303033605515321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P02LogY ^ 2) = (q11EdgeS003G002082P02LogY * q11EdgeS003G002082P02LogY) := pow_two q11EdgeS003G002082P02LogY
  have hBridge8 : (q11EdgeS003G002082P02LogY ^ 2) = N3.frac (12404387883170401511481) (4358275290303033605515321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082P02LogH0 = N3.frac (55087602731680427787498698034634722843455211804125711138970378546294976149057865223681340338527576881071493872736873977801732) (55035300130911510003428469015480661507368328562285949618889547073865382776982766560038188101584606637759057581536938899821035) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082P02LogH1 = N3.frac (12649378895966105684178287155215899378685954995807161080822429972299209224546701376059581172914651811) (37883311492527268404801678413318330820914170881569989742863661032559882517304548569615367470306306505) := rfl
  have hInt19 : (4358275290303033605515321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37883311492527268404801678413318330820914170881569989742863661032559882517304548569615367470306306505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55035300130911510003428469015480661507368328562285949618889547073865382776982766560038188101584606637759057581536938899821035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12404387883170401511481 : Int) * (12649378895966105684178287155215899378685954995807161080822429972299209224546701376059581172914651811 : Int) * (55035300130911510003428469015480661507368328562285949618889547073865382776982766560038188101584606637759057581536938899821035 : Int) = (52302600768917784070229019154061336086883241839761520080831472429593372075098663643152236942970243312436291199935077980697 : Int) * 4358275290303033605515321 * 37883311492527268404801678413318330820914170881569989742863661032559882517304548569615367470306306505 := rfl
  have hBridge23 : ((q11EdgeS003G002082P02LogY ^ 2) * q11EdgeS003G002082P02LogH1) = N3.frac (52302600768917784070229019154061336086883241839761520080831472429593372075098663643152236942970243312436291199935077980697) (55035300130911510003428469015480661507368328562285949618889547073865382776982766560038188101584606637759057581536938899821035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55035300130911510003428469015480661507368328562285949618889547073865382776982766560038188101584606637759057581536938899821035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (55035300130911510003428469015480661507368328562285949618889547073865382776982766560038188101584606637759057581536938899821035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 55035300130911510003428469015480661507368328562285949618889547073865382776982766560038188101584606637759057581536938899821035 + (52302600768917784070229019154061336086883241839761520080831472429593372075098663643152236942970243312436291199935077980697 : Int) * 1) * (55035300130911510003428469015480661507368328562285949618889547073865382776982766560038188101584606637759057581536938899821035 : Int) = (55087602731680427787498698034634722843455211804125711138970378546294976149057865223681340338527576881071493872736873977801732 : Int) * 1 * 55035300130911510003428469015480661507368328562285949618889547073865382776982766560038188101584606637759057581536938899821035 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G002082P02LogY ^ 2) * q11EdgeS003G002082P02LogH1)) = N3.frac (55087602731680427787498698034634722843455211804125711138970378546294976149057865223681340338527576881071493872736873977801732) (55035300130911510003428469015480661507368328562285949618889547073865382776982766560038188101584606637759057581536938899821035) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (55035300130911510003428469015480661507368328562285949618889547073865382776982766560038188101584606637759057581536938899821035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (55035300130911510003428469015480661507368328562285949618889547073865382776982766560038188101584606637759057581536938899821035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (55087602731680427787498698034634722843455211804125711138970378546294976149057865223681340338527576881071493872736873977801732 : Int) * 55035300130911510003428469015480661507368328562285949618889547073865382776982766560038188101584606637759057581536938899821035 = (55087602731680427787498698034634722843455211804125711138970378546294976149057865223681340338527576881071493872736873977801732 : Int) * 55035300130911510003428469015480661507368328562285949618889547073865382776982766560038188101584606637759057581536938899821035 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G002082P02LogY ^ 2) * q11EdgeS003G002082P02LogH1)) = q11EdgeS003G002082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082P02LogY ^ 2) 0 5 q11EdgeS003G002082P02LogH1 q11EdgeS003G002082P02LogH0 q11EdgeS003G002082P02LogH1_exact hBridge32
theorem q11EdgeS003G002082P02LogP0_exact : (q11EdgeS003G002082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G002082P02LogP0 := by
  have hBridge1 : q11EdgeS003G002082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G002082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G002082P02LogP1_exact : (q11EdgeS003G002082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G002082P02LogP1 := by
  have hBridge1 : q11EdgeS003G002082P02LogP1 = N3.frac (12404387883170401511481) (4358275290303033605515321) := rfl
  have hBridge2 : q11EdgeS003G002082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G002082P02LogY = N3.frac (-111374987691) (2087648267861) := rfl
  have hInt4 : (2087648267861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2087648267861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4358275290303033605515321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-111374987691 : Int) * (-111374987691 : Int) * (4358275290303033605515321 : Int) = (12404387883170401511481 : Int) * 2087648267861 * 2087648267861 := rfl
  have hBridge8 : (q11EdgeS003G002082P02LogY * q11EdgeS003G002082P02LogY) = N3.frac (12404387883170401511481) (4358275290303033605515321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P02LogY ^ 2) = (q11EdgeS003G002082P02LogY * q11EdgeS003G002082P02LogY) := pow_two q11EdgeS003G002082P02LogY
  have hBridge10 : (q11EdgeS003G002082P02LogY ^ 2) = N3.frac (12404387883170401511481) (4358275290303033605515321) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4358275290303033605515321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4358275290303033605515321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (12404387883170401511481 : Int) * (4358275290303033605515321 : Int) = (12404387883170401511481 : Int) * 1 * 4358275290303033605515321 := rfl
  have hBridge15 : (q11EdgeS003G002082P02LogP0 * (q11EdgeS003G002082P02LogY ^ 2)) = N3.frac (12404387883170401511481) (4358275290303033605515321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4358275290303033605515321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4358275290303033605515321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12404387883170401511481 : Int) * 4358275290303033605515321 = (12404387883170401511481 : Int) * 4358275290303033605515321 := rfl
  have hBridge19 : (q11EdgeS003G002082P02LogP0 * (q11EdgeS003G002082P02LogY ^ 2)) = q11EdgeS003G002082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P02LogY ^ 2) 0 q11EdgeS003G002082P02LogP0 q11EdgeS003G002082P02LogP1 q11EdgeS003G002082P02LogP0_exact hBridge19
theorem q11EdgeS003G002082P02LogP2_exact : (q11EdgeS003G002082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G002082P02LogP2 := by
  have hBridge1 : q11EdgeS003G002082P02LogP2 = N3.frac (153868838756144674577548640244561009374813361) (18994563506065991850005891827507795185989965733041) := rfl
  have hBridge2 : q11EdgeS003G002082P02LogP1 = N3.frac (12404387883170401511481) (4358275290303033605515321) := rfl
  have hBridge3 : q11EdgeS003G002082P02LogY = N3.frac (-111374987691) (2087648267861) := rfl
  have hInt4 : (2087648267861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2087648267861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4358275290303033605515321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-111374987691 : Int) * (-111374987691 : Int) * (4358275290303033605515321 : Int) = (12404387883170401511481 : Int) * 2087648267861 * 2087648267861 := rfl
  have hBridge8 : (q11EdgeS003G002082P02LogY * q11EdgeS003G002082P02LogY) = N3.frac (12404387883170401511481) (4358275290303033605515321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P02LogY ^ 2) = (q11EdgeS003G002082P02LogY * q11EdgeS003G002082P02LogY) := pow_two q11EdgeS003G002082P02LogY
  have hBridge10 : (q11EdgeS003G002082P02LogY ^ 2) = N3.frac (12404387883170401511481) (4358275290303033605515321) := hBridge9.trans hBridge8
  have hInt11 : (4358275290303033605515321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4358275290303033605515321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (18994563506065991850005891827507795185989965733041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12404387883170401511481 : Int) * (12404387883170401511481 : Int) * (18994563506065991850005891827507795185989965733041 : Int) = (153868838756144674577548640244561009374813361 : Int) * 4358275290303033605515321 * 4358275290303033605515321 := rfl
  have hBridge15 : (q11EdgeS003G002082P02LogP1 * (q11EdgeS003G002082P02LogY ^ 2)) = N3.frac (153868838756144674577548640244561009374813361) (18994563506065991850005891827507795185989965733041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18994563506065991850005891827507795185989965733041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (18994563506065991850005891827507795185989965733041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (153868838756144674577548640244561009374813361 : Int) * 18994563506065991850005891827507795185989965733041 = (153868838756144674577548640244561009374813361 : Int) * 18994563506065991850005891827507795185989965733041 := rfl
  have hBridge19 : (q11EdgeS003G002082P02LogP1 * (q11EdgeS003G002082P02LogY ^ 2)) = q11EdgeS003G002082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P02LogY ^ 2) 1 q11EdgeS003G002082P02LogP1 q11EdgeS003G002082P02LogP2 q11EdgeS003G002082P02LogP1_exact hBridge19
theorem q11EdgeS003G002082P02LogP3_exact : (q11EdgeS003G002082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G002082P02LogP3 := by
  have hBridge1 : q11EdgeS003G002082P02LogP3 = N3.frac (1908648759064221275818595821417081904788653762061691970566673697641) (82783536778579168453654979044957503699347633365514656189839416974321421161) := rfl
  have hBridge2 : q11EdgeS003G002082P02LogP2 = N3.frac (153868838756144674577548640244561009374813361) (18994563506065991850005891827507795185989965733041) := rfl
  have hBridge3 : q11EdgeS003G002082P02LogY = N3.frac (-111374987691) (2087648267861) := rfl
  have hInt4 : (2087648267861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2087648267861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4358275290303033605515321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-111374987691 : Int) * (-111374987691 : Int) * (4358275290303033605515321 : Int) = (12404387883170401511481 : Int) * 2087648267861 * 2087648267861 := rfl
  have hBridge8 : (q11EdgeS003G002082P02LogY * q11EdgeS003G002082P02LogY) = N3.frac (12404387883170401511481) (4358275290303033605515321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P02LogY ^ 2) = (q11EdgeS003G002082P02LogY * q11EdgeS003G002082P02LogY) := pow_two q11EdgeS003G002082P02LogY
  have hBridge10 : (q11EdgeS003G002082P02LogY ^ 2) = N3.frac (12404387883170401511481) (4358275290303033605515321) := hBridge9.trans hBridge8
  have hInt11 : (18994563506065991850005891827507795185989965733041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4358275290303033605515321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (82783536778579168453654979044957503699347633365514656189839416974321421161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (153868838756144674577548640244561009374813361 : Int) * (12404387883170401511481 : Int) * (82783536778579168453654979044957503699347633365514656189839416974321421161 : Int) = (1908648759064221275818595821417081904788653762061691970566673697641 : Int) * 18994563506065991850005891827507795185989965733041 * 4358275290303033605515321 := rfl
  have hBridge15 : (q11EdgeS003G002082P02LogP2 * (q11EdgeS003G002082P02LogY ^ 2)) = N3.frac (1908648759064221275818595821417081904788653762061691970566673697641) (82783536778579168453654979044957503699347633365514656189839416974321421161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (82783536778579168453654979044957503699347633365514656189839416974321421161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (82783536778579168453654979044957503699347633365514656189839416974321421161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1908648759064221275818595821417081904788653762061691970566673697641 : Int) * 82783536778579168453654979044957503699347633365514656189839416974321421161 = (1908648759064221275818595821417081904788653762061691970566673697641 : Int) * 82783536778579168453654979044957503699347633365514656189839416974321421161 := rfl
  have hBridge19 : (q11EdgeS003G002082P02LogP2 * (q11EdgeS003G002082P02LogY ^ 2)) = q11EdgeS003G002082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P02LogY ^ 2) 2 q11EdgeS003G002082P02LogP2 q11EdgeS003G002082P02LogP3 q11EdgeS003G002082P02LogP2_exact hBridge19
theorem q11EdgeS003G002082P02LogP4_exact : (q11EdgeS003G002082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G002082P02LogP4 := by
  have hBridge1 : q11EdgeS003G002082P02LogP4 = N3.frac (23675619540164449446025869217808209592515437909888778111090129105185628646167553584116321) (360793442785973984807635032507793626865849246491142759455844390786284595402900462567765404479107681) := rfl
  have hBridge2 : q11EdgeS003G002082P02LogP3 = N3.frac (1908648759064221275818595821417081904788653762061691970566673697641) (82783536778579168453654979044957503699347633365514656189839416974321421161) := rfl
  have hBridge3 : q11EdgeS003G002082P02LogY = N3.frac (-111374987691) (2087648267861) := rfl
  have hInt4 : (2087648267861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2087648267861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4358275290303033605515321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-111374987691 : Int) * (-111374987691 : Int) * (4358275290303033605515321 : Int) = (12404387883170401511481 : Int) * 2087648267861 * 2087648267861 := rfl
  have hBridge8 : (q11EdgeS003G002082P02LogY * q11EdgeS003G002082P02LogY) = N3.frac (12404387883170401511481) (4358275290303033605515321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P02LogY ^ 2) = (q11EdgeS003G002082P02LogY * q11EdgeS003G002082P02LogY) := pow_two q11EdgeS003G002082P02LogY
  have hBridge10 : (q11EdgeS003G002082P02LogY ^ 2) = N3.frac (12404387883170401511481) (4358275290303033605515321) := hBridge9.trans hBridge8
  have hInt11 : (82783536778579168453654979044957503699347633365514656189839416974321421161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4358275290303033605515321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (360793442785973984807635032507793626865849246491142759455844390786284595402900462567765404479107681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1908648759064221275818595821417081904788653762061691970566673697641 : Int) * (12404387883170401511481 : Int) * (360793442785973984807635032507793626865849246491142759455844390786284595402900462567765404479107681 : Int) = (23675619540164449446025869217808209592515437909888778111090129105185628646167553584116321 : Int) * 82783536778579168453654979044957503699347633365514656189839416974321421161 * 4358275290303033605515321 := rfl
  have hBridge15 : (q11EdgeS003G002082P02LogP3 * (q11EdgeS003G002082P02LogY ^ 2)) = N3.frac (23675619540164449446025869217808209592515437909888778111090129105185628646167553584116321) (360793442785973984807635032507793626865849246491142759455844390786284595402900462567765404479107681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (360793442785973984807635032507793626865849246491142759455844390786284595402900462567765404479107681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (360793442785973984807635032507793626865849246491142759455844390786284595402900462567765404479107681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23675619540164449446025869217808209592515437909888778111090129105185628646167553584116321 : Int) * 360793442785973984807635032507793626865849246491142759455844390786284595402900462567765404479107681 = (23675619540164449446025869217808209592515437909888778111090129105185628646167553584116321 : Int) * 360793442785973984807635032507793626865849246491142759455844390786284595402900462567765404479107681 := rfl
  have hBridge19 : (q11EdgeS003G002082P02LogP3 * (q11EdgeS003G002082P02LogY ^ 2)) = q11EdgeS003G002082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P02LogY ^ 2) 3 q11EdgeS003G002082P02LogP3 q11EdgeS003G002082P02LogP4 q11EdgeS003G002082P02LogP3_exact hBridge19
theorem q11EdgeS003G002082P02LogP5_exact : (q11EdgeS003G002082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G002082P02LogP5 := by
  have hBridge1 : q11EdgeS003G002082P02LogP5 = N3.frac (293681568150568289890542475002827864130664215616398278803553680660000230572401557222951836343651922972120981401) (1572437146597471714383670543299447471639095101779598560539701344967582365056650473143948231473845903935973073758198254280601) := rfl
  have hBridge2 : q11EdgeS003G002082P02LogP4 = N3.frac (23675619540164449446025869217808209592515437909888778111090129105185628646167553584116321) (360793442785973984807635032507793626865849246491142759455844390786284595402900462567765404479107681) := rfl
  have hBridge3 : q11EdgeS003G002082P02LogY = N3.frac (-111374987691) (2087648267861) := rfl
  have hInt4 : (2087648267861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2087648267861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4358275290303033605515321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-111374987691 : Int) * (-111374987691 : Int) * (4358275290303033605515321 : Int) = (12404387883170401511481 : Int) * 2087648267861 * 2087648267861 := rfl
  have hBridge8 : (q11EdgeS003G002082P02LogY * q11EdgeS003G002082P02LogY) = N3.frac (12404387883170401511481) (4358275290303033605515321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P02LogY ^ 2) = (q11EdgeS003G002082P02LogY * q11EdgeS003G002082P02LogY) := pow_two q11EdgeS003G002082P02LogY
  have hBridge10 : (q11EdgeS003G002082P02LogY ^ 2) = N3.frac (12404387883170401511481) (4358275290303033605515321) := hBridge9.trans hBridge8
  have hInt11 : (360793442785973984807635032507793626865849246491142759455844390786284595402900462567765404479107681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4358275290303033605515321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1572437146597471714383670543299447471639095101779598560539701344967582365056650473143948231473845903935973073758198254280601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23675619540164449446025869217808209592515437909888778111090129105185628646167553584116321 : Int) * (12404387883170401511481 : Int) * (1572437146597471714383670543299447471639095101779598560539701344967582365056650473143948231473845903935973073758198254280601 : Int) = (293681568150568289890542475002827864130664215616398278803553680660000230572401557222951836343651922972120981401 : Int) * 360793442785973984807635032507793626865849246491142759455844390786284595402900462567765404479107681 * 4358275290303033605515321 := rfl
  have hBridge15 : (q11EdgeS003G002082P02LogP4 * (q11EdgeS003G002082P02LogY ^ 2)) = N3.frac (293681568150568289890542475002827864130664215616398278803553680660000230572401557222951836343651922972120981401) (1572437146597471714383670543299447471639095101779598560539701344967582365056650473143948231473845903935973073758198254280601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1572437146597471714383670543299447471639095101779598560539701344967582365056650473143948231473845903935973073758198254280601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1572437146597471714383670543299447471639095101779598560539701344967582365056650473143948231473845903935973073758198254280601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (293681568150568289890542475002827864130664215616398278803553680660000230572401557222951836343651922972120981401 : Int) * 1572437146597471714383670543299447471639095101779598560539701344967582365056650473143948231473845903935973073758198254280601 = (293681568150568289890542475002827864130664215616398278803553680660000230572401557222951836343651922972120981401 : Int) * 1572437146597471714383670543299447471639095101779598560539701344967582365056650473143948231473845903935973073758198254280601 := rfl
  have hBridge19 : (q11EdgeS003G002082P02LogP4 * (q11EdgeS003G002082P02LogY ^ 2)) = q11EdgeS003G002082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P02LogY ^ 2) 4 q11EdgeS003G002082P02LogP4 q11EdgeS003G002082P02LogP5 q11EdgeS003G002082P02LogP4_exact hBridge19
theorem q11EdgeS003G002082P02LogP6_exact : (q11EdgeS003G002082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G002082P02LogP6 := by
  have hBridge1 : q11EdgeS003G002082P02LogP6 = N3.frac (3642940085477391797789243619608366158344694052730878272114370564516370694348088867574060619388664043102449684714434365138123488964881) (6853113961570369847251944128679826745493891629928604250682393229949301026670913736277660524316787379379771723541238241338347360290795685190738587921) := rfl
  have hBridge2 : q11EdgeS003G002082P02LogP5 = N3.frac (293681568150568289890542475002827864130664215616398278803553680660000230572401557222951836343651922972120981401) (1572437146597471714383670543299447471639095101779598560539701344967582365056650473143948231473845903935973073758198254280601) := rfl
  have hBridge3 : q11EdgeS003G002082P02LogY = N3.frac (-111374987691) (2087648267861) := rfl
  have hInt4 : (2087648267861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2087648267861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4358275290303033605515321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-111374987691 : Int) * (-111374987691 : Int) * (4358275290303033605515321 : Int) = (12404387883170401511481 : Int) * 2087648267861 * 2087648267861 := rfl
  have hBridge8 : (q11EdgeS003G002082P02LogY * q11EdgeS003G002082P02LogY) = N3.frac (12404387883170401511481) (4358275290303033605515321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P02LogY ^ 2) = (q11EdgeS003G002082P02LogY * q11EdgeS003G002082P02LogY) := pow_two q11EdgeS003G002082P02LogY
  have hBridge10 : (q11EdgeS003G002082P02LogY ^ 2) = N3.frac (12404387883170401511481) (4358275290303033605515321) := hBridge9.trans hBridge8
  have hInt11 : (1572437146597471714383670543299447471639095101779598560539701344967582365056650473143948231473845903935973073758198254280601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4358275290303033605515321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6853113961570369847251944128679826745493891629928604250682393229949301026670913736277660524316787379379771723541238241338347360290795685190738587921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (293681568150568289890542475002827864130664215616398278803553680660000230572401557222951836343651922972120981401 : Int) * (12404387883170401511481 : Int) * (6853113961570369847251944128679826745493891629928604250682393229949301026670913736277660524316787379379771723541238241338347360290795685190738587921 : Int) = (3642940085477391797789243619608366158344694052730878272114370564516370694348088867574060619388664043102449684714434365138123488964881 : Int) * 1572437146597471714383670543299447471639095101779598560539701344967582365056650473143948231473845903935973073758198254280601 * 4358275290303033605515321 := rfl
  have hBridge15 : (q11EdgeS003G002082P02LogP5 * (q11EdgeS003G002082P02LogY ^ 2)) = N3.frac (3642940085477391797789243619608366158344694052730878272114370564516370694348088867574060619388664043102449684714434365138123488964881) (6853113961570369847251944128679826745493891629928604250682393229949301026670913736277660524316787379379771723541238241338347360290795685190738587921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6853113961570369847251944128679826745493891629928604250682393229949301026670913736277660524316787379379771723541238241338347360290795685190738587921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6853113961570369847251944128679826745493891629928604250682393229949301026670913736277660524316787379379771723541238241338347360290795685190738587921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3642940085477391797789243619608366158344694052730878272114370564516370694348088867574060619388664043102449684714434365138123488964881 : Int) * 6853113961570369847251944128679826745493891629928604250682393229949301026670913736277660524316787379379771723541238241338347360290795685190738587921 = (3642940085477391797789243619608366158344694052730878272114370564516370694348088867574060619388664043102449684714434365138123488964881 : Int) * 6853113961570369847251944128679826745493891629928604250682393229949301026670913736277660524316787379379771723541238241338347360290795685190738587921 := rfl
  have hBridge19 : (q11EdgeS003G002082P02LogP5 * (q11EdgeS003G002082P02LogY ^ 2)) = q11EdgeS003G002082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P02LogY ^ 2) 5 q11EdgeS003G002082P02LogP5 q11EdgeS003G002082P02LogP6 q11EdgeS003G002082P02LogP5_exact hBridge19
def q11EdgeS003G002082P02LogPositive : QI := ⟨((1406818490575 : Rat) / 1099511627776), ((703409245289 : Rat) / 549755813888)⟩
theorem q11EdgeS003G002082P02LogPositive_exact : logPos q11EdgeS003G002082P02LogArgument q11EdgeS003G002082P02LogK = q11EdgeS003G002082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G002082P02LogArgument q11EdgeS003G002082P02LogK q11EdgeS003G002082P02LogDown q11EdgeS003G002082P02LogUp q11EdgeS003G002082P02LogY q11EdgeS003G002082P02LogH0 q11EdgeS003G002082P02LogP6 q11EdgeS003G002082P02LogPositive
    q11EdgeS003G002082P02LogDown_exact q11EdgeS003G002082P02LogUp_exact q11EdgeS003G002082P02LogY_exact q11EdgeS003G002082P02LogH0_exact q11EdgeS003G002082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082P02LogDown = N3.frac (988136640085) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G002082P02LogUp = N3.frac (494068320043) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G002082P02LogY = N3.frac (-111374987691) (2087648267861) := rfl
  have hBridge7 : q11EdgeS003G002082P02LogH0 = N3.frac (55087602731680427787498698034634722843455211804125711138970378546294976149057865223681340338527576881071493872736873977801732) (55035300130911510003428469015480661507368328562285949618889547073865382776982766560038188101584606637759057581536938899821035) := rfl
  have hBridge8 : q11EdgeS003G002082P02LogP6 = N3.frac (3642940085477391797789243619608366158344694052730878272114370564516370694348088867574060619388664043102449684714434365138123488964881) (6853113961570369847251944128679826745493891629928604250682393229949301026670913736277660524316787379379771723541238241338347360290795685190738587921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (988136640085 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 988136640084 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G002082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2087648267861 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2087648267860 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-111374987691 : Int) * 1 < (0 : Int) * 2087648267861 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 111374987690 rfl
  have hBridge16 : q11EdgeS003G002082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G002082P02LogY) = N3.frac (111374987691) (2087648267861) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-111374987691) (2087648267861))
  have hInt18 : (2087648267861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (55035300130911510003428469015480661507368328562285949618889547073865382776982766560038188101584606637759057581536938899821035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (114894348989507680401725417511583310990199948411586995172452276035033887376257814668911436852286003956658739638759350268399574720642256135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-111374987691 : Int) * (55087602731680427787498698034634722843455211804125711138970378546294976149057865223681340338527576881071493872736873977801732 : Int) * (114894348989507680401725417511583310990199948411586995172452276035033887376257814668911436852286003956658739638759350268399574720642256135 : Int) = (-6135381076167605620578281857285968148371020734594298981119447501007213442256458320534246241909890648193393800967051259759486108738480812 : Int) * 2087648267861 * 55035300130911510003428469015480661507368328562285949618889547073865382776982766560038188101584606637759057581536938899821035 := rfl
  have hBridge22 : (q11EdgeS003G002082P02LogY * q11EdgeS003G002082P02LogH0) = N3.frac (-6135381076167605620578281857285968148371020734594298981119447501007213442256458320534246241909890648193393800967051259759486108738480812) (114894348989507680401725417511583310990199948411586995172452276035033887376257814668911436852286003956658739638759350268399574720642256135) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (114894348989507680401725417511583310990199948411586995172452276035033887376257814668911436852286003956658739638759350268399574720642256135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (114894348989507680401725417511583310990199948411586995172452276035033887376257814668911436852286003956658739638759350268399574720642256135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-6135381076167605620578281857285968148371020734594298981119447501007213442256458320534246241909890648193393800967051259759486108738480812 : Int) * (114894348989507680401725417511583310990199948411586995172452276035033887376257814668911436852286003956658739638759350268399574720642256135 : Int) = (-12270762152335211241156563714571936296742041469188597962238895002014426884512916641068492483819781296386787601934102519518972217476961624 : Int) * 1 * 114894348989507680401725417511583310990199948411586995172452276035033887376257814668911436852286003956658739638759350268399574720642256135 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G002082P02LogY * q11EdgeS003G002082P02LogH0)) = N3.frac (-12270762152335211241156563714571936296742041469188597962238895002014426884512916641068492483819781296386787601934102519518972217476961624) (114894348989507680401725417511583310990199948411586995172452276035033887376257814668911436852286003956658739638759350268399574720642256135) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2087648267861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6853113961570369847251944128679826745493891629928604250682393229949301026670913736277660524316787379379771723541238241338347360290795685190738587921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14306891491326418331076664311103189197883903748176496691034460053753731357177202024810209751339318243006405907152452571533134753147421305449898062472528707106981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (111374987691 : Int) * (3642940085477391797789243619608366158344694052730878272114370564516370694348088867574060619388664043102449684714434365138123488964881 : Int) * (14306891491326418331076664311103189197883903748176496691034460053753731357177202024810209751339318243006405907152452571533134753147421305449898062472528707106981 : Int) = (405732407179094999337561369146082067126261257058062472492357370167223507451011520895435130515300293745469627087016958267285903098301595706279771 : Int) * 2087648267861 * 6853113961570369847251944128679826745493891629928604250682393229949301026670913736277660524316787379379771723541238241338347360290795685190738587921 := rfl
  have hBridge32 : ((-q11EdgeS003G002082P02LogY) * q11EdgeS003G002082P02LogP6) = N3.frac (405732407179094999337561369146082067126261257058062472492357370167223507451011520895435130515300293745469627087016958267285903098301595706279771) (14306891491326418331076664311103189197883903748176496691034460053753731357177202024810209751339318243006405907152452571533134753147421305449898062472528707106981) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2087648267861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2087648267861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4358275290303033605515321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-111374987691 : Int) * (-111374987691 : Int) * (4358275290303033605515321 : Int) = (12404387883170401511481 : Int) * 2087648267861 * 2087648267861 := rfl
  have hBridge37 : (q11EdgeS003G002082P02LogY * q11EdgeS003G002082P02LogY) = N3.frac (12404387883170401511481) (4358275290303033605515321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G002082P02LogY ^ 2) = (q11EdgeS003G002082P02LogY * q11EdgeS003G002082P02LogY) := pow_two q11EdgeS003G002082P02LogY
  have hBridge39 : (q11EdgeS003G002082P02LogY ^ 2) = N3.frac (12404387883170401511481) (4358275290303033605515321) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4358275290303033605515321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4358275290303033605515321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4358275290303033605515321 - (12404387883170401511481 : Int) * 1) * (4358275290303033605515321 : Int) = (4345870902419863204003840 : Int) * 1 * 4358275290303033605515321 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G002082P02LogY ^ 2)) = N3.frac (4345870902419863204003840) (4358275290303033605515321) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (14306891491326418331076664311103189197883903748176496691034460053753731357177202024810209751339318243006405907152452571533134753147421305449898062472528707106981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4358275290303033605515321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (14266171660742126887201263255245351702814870418066722423328594649258986941344226381773607633023211481556376628662584157896813566756437171091554306730200651530240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4345870902419863204003840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (405732407179094999337561369146082067126261257058062472492357370167223507451011520895435130515300293745469627087016958267285903098301595706279771 : Int) * 4358275290303033605515321 * (14266171660742126887201263255245351702814870418066722423328594649258986941344226381773607633023211481556376628662584157896813566756437171091554306730200651530240 : Int) = (405732407179094999337561369146082067126261257058062472492357370167223507451011520895435130515300293745469627087016958267285903098301595706279771 : Int) * 14306891491326418331076664311103189197883903748176496691034460053753731357177202024810209751339318243006405907152452571533134753147421305449898062472528707106981 * (4345870902419863204003840 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G002082P02LogY) * q11EdgeS003G002082P02LogP6) / ((1 : Rat) - (q11EdgeS003G002082P02LogY ^ 2))) = N3.frac (405732407179094999337561369146082067126261257058062472492357370167223507451011520895435130515300293745469627087016958267285903098301595706279771) (14266171660742126887201263255245351702814870418066722423328594649258986941344226381773607633023211481556376628662584157896813566756437171091554306730200651530240) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (14266171660742126887201263255245351702814870418066722423328594649258986941344226381773607633023211481556376628662584157896813566756437171091554306730200651530240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7133085830371063443600631627622675851407435209033361211664297324629493470672113190886803816511605740778188314331292078948406783378218585545777153365100325765120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (405732407179094999337561369146082067126261257058062472492357370167223507451011520895435130515300293745469627087016958267285903098301595706279771 : Int) * (7133085830371063443600631627622675851407435209033361211664297324629493470672113190886803816511605740778188314331292078948406783378218585545777153365100325765120 : Int) = (405732407179094999337561369146082067126261257058062472492357370167223507451011520895435130515300293745469627087016958267285903098301595706279771 : Int) * 1 * 14266171660742126887201263255245351702814870418066722423328594649258986941344226381773607633023211481556376628662584157896813566756437171091554306730200651530240 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G002082P02LogY) * q11EdgeS003G002082P02LogP6) / ((1 : Rat) - (q11EdgeS003G002082P02LogY ^ 2)))) = N3.frac (405732407179094999337561369146082067126261257058062472492357370167223507451011520895435130515300293745469627087016958267285903098301595706279771) (7133085830371063443600631627622675851407435209033361211664297324629493470672113190886803816511605740778188314331292078948406783378218585545777153365100325765120) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G002082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G002082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G002082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G002082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((494068320043 : Int) * 1099511627776 - (988136640085 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G002082P02LogUp - q11EdgeS003G002082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (988136640085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (988136640085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (988136640085 : Int) = (1 : Int) * 1099511627776 * (988136640085 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G002082P02LogUp - q11EdgeS003G002082P02LogDown) / q11EdgeS003G002082P02LogDown) = N3.frac (1) (988136640085) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (114894348989507680401725417511583310990199948411586995172452276035033887376257814668911436852286003956658739638759350268399574720642256135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7133085830371063443600631627622675851407435209033361211664297324629493470672113190886803816511605740778188314331292078948406783378218585545777153365100325765120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (7133085830371063443600631627622675851407435209033361211664297324629493470672113190886803816511605740778188314331292078948406783378218585545777153365100325765120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-12270762152335211241156563714571936296742041469188597962238895002014426884512916641068492483819781296386787601934102519518972217476961624 : Int) * 7133085830371063443600631627622675851407435209033361211664297324629493470672113190886803816511605740778188314331292078948406783378218585545777153365100325765120 - (405732407179094999337561369146082067126261257058062472492357370167223507451011520895435130515300293745469627087016958267285903098301595706279771 : Int) * 114894348989507680401725417511583310990199948411586995172452276035033887376257814668911436852286003956658739638759350268399574720642256135) * (7133085830371063443600631627622675851407435209033361211664297324629493470672113190886803816511605740778188314331292078948406783378218585545777153365100325765120 : Int) = (-761816402690693654244037645864442052644301021620953154295605486945656876168106738028281825782643155229121551319120506713284837616682246497389949800921346688859 : Int) * 114894348989507680401725417511583310990199948411586995172452276035033887376257814668911436852286003956658739638759350268399574720642256135 * 7133085830371063443600631627622675851407435209033361211664297324629493470672113190886803816511605740778188314331292078948406783378218585545777153365100325765120 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G002082P02LogY * q11EdgeS003G002082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G002082P02LogY) * q11EdgeS003G002082P02LogP6) / ((1 : Rat) - (q11EdgeS003G002082P02LogY ^ 2))))) = N3.frac (-761816402690693654244037645864442052644301021620953154295605486945656876168106738028281825782643155229121551319120506713284837616682246497389949800921346688859) (7133085830371063443600631627622675851407435209033361211664297324629493470672113190886803816511605740778188314331292078948406783378218585545777153365100325765120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G002082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (7133085830371063443600631627622675851407435209033361211664297324629493470672113190886803816511605740778188314331292078948406783378218585545777153365100325765120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (680264075314623207435668146860377869740241547492347832838468296492528292720042533005409604693565916135615188058022697348442724550077303461625781380186112000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-761816402690693654244037645864442052644301021620953154295605486945656876168106738028281825782643155229121551319120506713284837616682246497389949800921346688859 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 7133085830371063443600631627622675851407435209033361211664297324629493470672113190886803816511605740778188314331292078948406783378218585545777153365100325765120) * (680264075314623207435668146860377869740241547492347832838468296492528292720042533005409604693565916135615188058022697348442724550077303461625781380186112000000000000000000000 : Int) = (870393777974787159880827242245395669830480153866870593203592981513317203695732423822274491760500703151019865039765279189245625910817869385499480873999862639521662719993136533 : Int) * 7133085830371063443600631627622675851407435209033361211664297324629493470672113190886803816511605740778188314331292078948406783378218585545777153365100325765120 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G002082P02LogY * q11EdgeS003G002082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G002082P02LogY) * q11EdgeS003G002082P02LogP6) / ((1 : Rat) - (q11EdgeS003G002082P02LogY ^ 2))))) + ((q11EdgeS003G002082P02LogK : Rat) * L2.lo)) = N3.frac (870393777974787159880827242245395669830480153866870593203592981513317203695732423822274491760500703151019865039765279189245625910817869385499480873999862639521662719993136533) (680264075314623207435668146860377869740241547492347832838468296492528292720042533005409604693565916135615188058022697348442724550077303461625781380186112000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (114894348989507680401725417511583310990199948411586995172452276035033887376257814668911436852286003956658739638759350268399574720642256135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7133085830371063443600631627622675851407435209033361211664297324629493470672113190886803816511605740778188314331292078948406783378218585545777153365100325765120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (7133085830371063443600631627622675851407435209033361211664297324629493470672113190886803816511605740778188314331292078948406783378218585545777153365100325765120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-12270762152335211241156563714571936296742041469188597962238895002014426884512916641068492483819781296386787601934102519518972217476961624 : Int) * 7133085830371063443600631627622675851407435209033361211664297324629493470672113190886803816511605740778188314331292078948406783378218585545777153365100325765120 + (405732407179094999337561369146082067126261257058062472492357370167223507451011520895435130515300293745469627087016958267285903098301595706279771 : Int) * 114894348989507680401725417511583310990199948411586995172452276035033887376257814668911436852286003956658739638759350268399574720642256135) * (7133085830371063443600631627622675851407435209033361211664297324629493470672113190886803816511605740778188314331292078948406783378218585545777153365100325765120 : Int) = (-761816402690692842779223287674443377521562729456818901773091370820711891453366403581266923759601364358860520718533015774030663582765711925583753197729934129317 : Int) * 114894348989507680401725417511583310990199948411586995172452276035033887376257814668911436852286003956658739638759350268399574720642256135 * 7133085830371063443600631627622675851407435209033361211664297324629493470672113190886803816511605740778188314331292078948406783378218585545777153365100325765120 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G002082P02LogY * q11EdgeS003G002082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G002082P02LogY) * q11EdgeS003G002082P02LogP6) / ((1 : Rat) - (q11EdgeS003G002082P02LogY ^ 2))))) = N3.frac (-761816402690692842779223287674443377521562729456818901773091370820711891453366403581266923759601364358860520718533015774030663582765711925583753197729934129317) (7133085830371063443600631627622675851407435209033361211664297324629493470672113190886803816511605740778188314331292078948406783378218585545777153365100325765120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (7133085830371063443600631627622675851407435209033361211664297324629493470672113190886803816511605740778188314331292078948406783378218585545777153365100325765120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (988136640085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1426617166074212688720126325524535170281487041806672242332859464925898694134422638177360763302321148155637662866258415789681356675643717109155430673020065153024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-761816402690692842779223287674443377521562729456818901773091370820711891453366403581266923759601364358860520718533015774030663582765711925583753197729934129317 : Int) * 988136640085 + (1 : Int) * 7133085830371063443600631627622675851407435209033361211664297324629493470672113190886803816511605740778188314331292078948406783378218585545777153365100325765120) * (1426617166074212688720126325524535170281487041806672242332859464925898694134422638177360763302321148155637662866258415789681356675643717109155430673020065153024 : Int) = (-152363280536694823725219315701478903076802212387342404632769871390639570795165210033826067179553926078224218225111309127670717088727449140596984839418409998369 : Int) * 7133085830371063443600631627622675851407435209033361211664297324629493470672113190886803816511605740778188314331292078948406783378218585545777153365100325765120 * 988136640085 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G002082P02LogY * q11EdgeS003G002082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G002082P02LogY) * q11EdgeS003G002082P02LogP6) / ((1 : Rat) - (q11EdgeS003G002082P02LogY ^ 2))))) + ((q11EdgeS003G002082P02LogUp - q11EdgeS003G002082P02LogDown) / q11EdgeS003G002082P02LogDown)) = N3.frac (-152363280536694823725219315701478903076802212387342404632769871390639570795165210033826067179553926078224218225111309127670717088727449140596984839418409998369) (1426617166074212688720126325524535170281487041806672242332859464925898694134422638177360763302321148155637662866258415789681356675643717109155430673020065153024) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G002082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1426617166074212688720126325524535170281487041806672242332859464925898694134422638177360763302321148155637662866258415789681356675643717109155430673020065153024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (680264075314623207435668146860377869740241547492347832838468296492528292720042533005409604693565916135615188058022697348442724550077303461625781380186112000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-152363280536694823725219315701478903076802212387342404632769871390639570795165210033826067179553926078224218225111309127670717088727449140596984839418409998369 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1426617166074212688720126325524535170281487041806672242332859464925898694134422638177360763302321148155637662866258415789681356675643717109155430673020065153024) * (680264075314623207435668146860377869740241547492347832838468296492528292720042533005409604693565916135615188058022697348442724550077303461625781380186112000000000000000000000 : Int) = (870393777975475668451708822504507995894350700488144252226360143875466036457078218739229531435852585248242581163974413534918960871918217376708686422342160562429068030312102507 : Int) * 1426617166074212688720126325524535170281487041806672242332859464925898694134422638177360763302321148155637662866258415789681356675643717109155430673020065153024 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G002082P02LogY * q11EdgeS003G002082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G002082P02LogY) * q11EdgeS003G002082P02LogP6) / ((1 : Rat) - (q11EdgeS003G002082P02LogY ^ 2))))) + ((q11EdgeS003G002082P02LogUp - q11EdgeS003G002082P02LogDown) / q11EdgeS003G002082P02LogDown)) + ((q11EdgeS003G002082P02LogK : Rat) * L2.hi)) = N3.frac (870393777975475668451708822504507995894350700488144252226360143875466036457078218739229531435852585248242581163974413534918960871918217376708686422342160562429068030312102507) (680264075314623207435668146860377869740241547492347832838468296492528292720042533005409604693565916135615188058022697348442724550077303461625781380186112000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (680264075314623207435668146860377869740241547492347832838468296492528292720042533005409604693565916135615188058022697348442724550077303461625781380186112000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1406818490575 : Int) * 680264075314623207435668146860377869740241547492347832838468296492528292720042533005409604693565916135615188058022697348442724550077303461625781380186112000000000000000000000 ≤ (870393777974787159880827242245395669830480153866870593203592981513317203695732423822274491760500703151019865039765279189245625910817869385499480873999862639521662719993136533 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 644227938200544511955846194392506778738872175742855008866254927027323008900987777661390510197228301551900487508307120311070120068086869796201830362976887273709248946643140608 rfl
  have hInt115 : (870393777974787159880827242245395669830480153866870593203592981513317203695732423822274491760500703151019865039765279189245625910817869385499480873999862639521662719993136533 : Int) * 1099511627776 < ((1406818490575 : Int)+1) * 680264075314623207435668146860377869740241547492347832838468296492528292720042533005409604693565916135615188058022697348442724550077303461625781380186112000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36036137114078695479821952467871091001369371749492823972213369465205283819054755344019094496337614583714700549715577037372604481990433665423951017209224726290751053356859391 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G002082P02LogY * q11EdgeS003G002082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G002082P02LogY) * q11EdgeS003G002082P02LogP6) / ((1 : Rat) - (q11EdgeS003G002082P02LogY ^ 2))))) + ((q11EdgeS003G002082P02LogK : Rat) * L2.lo))) = N3.frac (1406818490575) 1099511627776 := root129_rdn_cert (1406818490575 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (680264075314623207435668146860377869740241547492347832838468296492528292720042533005409604693565916135615188058022697348442724550077303461625781380186112000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1406818490578 : Int)-1) * 680264075314623207435668146860377869740241547492347832838468296492528292720042533005409604693565916135615188058022697348442724550077303461625781380186112000000000000000000000 < (870393777975475668451708822504507995894350700488144252226360143875466036457078218739229531435852585248242581163974413534918960871918217376708686422342160562429068030312102507 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40722967079031883116291387983726697757886903232471475836062652647978325014805126503381771112677763813817216451418911452117930862417593886560915250869634547101936784540434431 rfl
  have hInt119 : (870393777975475668451708822504507995894350700488144252226360143875466036457078218739229531435852585248242581163974413534918960871918217376708686422342160562429068030312102507 : Int) * 1099511627776 ≤ (1406818490578 : Int) * 680264075314623207435668146860377869740241547492347832838468296492528292720042533005409604693565916135615188058022697348442724550077303461625781380186112000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 639541108235591324319376758876651171982354644259876357002405643844549967705237406502027833580888152321797971606603785896324793687659709575064866129316477452898063215459565568 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G002082P02LogY * q11EdgeS003G002082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G002082P02LogY) * q11EdgeS003G002082P02LogP6) / ((1 : Rat) - (q11EdgeS003G002082P02LogY ^ 2))))) + ((q11EdgeS003G002082P02LogUp - q11EdgeS003G002082P02LogDown) / q11EdgeS003G002082P02LogDown)) + ((q11EdgeS003G002082P02LogK : Rat) * L2.hi))) = N3.frac (1406818490578) 1099511627776 := root129_rup_cert (1406818490578 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G002082P02LogPositive.lo = N3.frac (1406818490575) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G002082P02LogPositive.hi = N3.frac (703409245289) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1406818490575 : Int) * 1099511627776 = (1406818490575 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G002082P02LogY * q11EdgeS003G002082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G002082P02LogY) * q11EdgeS003G002082P02LogP6) / ((1 : Rat) - (q11EdgeS003G002082P02LogY ^ 2))))) + ((q11EdgeS003G002082P02LogK : Rat) * L2.lo))) = q11EdgeS003G002082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1406818490578 : Int) * 549755813888 = (703409245289 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G002082P02LogY * q11EdgeS003G002082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G002082P02LogY) * q11EdgeS003G002082P02LogP6) / ((1 : Rat) - (q11EdgeS003G002082P02LogY ^ 2))))) + ((q11EdgeS003G002082P02LogUp - q11EdgeS003G002082P02LogDown) / q11EdgeS003G002082P02LogDown)) + ((q11EdgeS003G002082P02LogK : Rat) * L2.hi))) = q11EdgeS003G002082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G002082P02LogValue : QI := ⟨((1406818490575 : Rat) / 1099511627776), ((703409245289 : Rat) / 549755813888)⟩
theorem q11EdgeS003G002082P02LogValue_exact : logI q11EdgeS003G002082P02LogArgument = q11EdgeS003G002082P02LogValue := by
  refine q11LogI082_exact q11EdgeS003G002082P02LogArgument q11EdgeS003G002082P02LogK q11EdgeS003G002082P02LogPositive q11EdgeS003G002082P02LogValue q11EdgeS003G002082P02LogK_exact q11EdgeS003G002082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082P02LogArgument = N3.frac (91473691637729761115860903123410813584436281) (25445971617497494354832848259288682025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25445971617497494354832848259288682025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25445971617497494354832848259288682024999999 rfl
  have hInt7 : (0 : Int) * 25445971617497494354832848259288682025000000 < (91473691637729761115860903123410813584436281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91473691637729761115860903123410813584436280 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G002082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G002082P02LogPositive.lo = N3.frac (1406818490575) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G002082P02LogPositive.hi = N3.frac (703409245289) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G002082P02LogValue.lo = N3.frac (1406818490575) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G002082P02LogValue.hi = N3.frac (703409245289) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1406818490575 : Int) * 1099511627776 = (1406818490575 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G002082P02LogPositive.lo = q11EdgeS003G002082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (703409245289 : Int) * 549755813888 = (703409245289 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G002082P02LogPositive.hi = q11EdgeS003G002082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G002082P02AtanMagnitude : Rat := ((9503131103404877645909 : Rat) / 1078976769550000000000)
def q11EdgeS003G002082P02AtanReduced : Rat := ((1078976769550000000000 : Rat) / 9503131103404877645909)
def q11EdgeS003G002082P02AtanRatio : Rat := ((1078976769550000000000 : Rat) / 9503131103404877645909)
def q11EdgeS003G002082P02AtanDown : Rat := ((124837539471 : Rat) / 1099511627776)
def q11EdgeS003G002082P02AtanUp : Rat := ((7802346217 : Rat) / 68719476736)
def q11EdgeS003G002082P02AtanIndex : Nat := 0
theorem q11EdgeS003G002082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G002082P02AtanArgument = q11EdgeS003G002082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS003G002082P02AtanArgument = N3.frac (9503131103404877645909) (1078976769550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1078976769550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1078976769549999999999 rfl
  have hInt5 : (0 : Int) * 1078976769550000000000 ≤ (9503131103404877645909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9503131103404877645909 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G002082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G002082P02AtanMagnitude = N3.frac (9503131103404877645909) (1078976769550000000000) := rfl
  have hInt8 : (1078976769550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1078976769550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9503131103404877645909 : Int) * 1078976769550000000000 = (9503131103404877645909 : Int) * 1078976769550000000000 := rfl
  have hBridge11 : q11EdgeS003G002082P02AtanArgument = q11EdgeS003G002082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G002082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS003G002082P02AtanMagnitude = q11EdgeS003G002082P02AtanReduced := by
  have hBridge1 : q11EdgeS003G002082P02AtanMagnitude = N3.frac (9503131103404877645909) (1078976769550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1078976769550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1078976769549999999999 rfl
  have hInt5 : (1 : Int) * 1078976769550000000000 < (9503131103404877645909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8424154333854877645908 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G002082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1078976769550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9503131103404877645909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9503131103404877645909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1078976769550000000000 * (9503131103404877645909 : Int) = (1078976769550000000000 : Int) * 1 * (9503131103404877645909 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G002082P02AtanMagnitude) = N3.frac (1078976769550000000000) (9503131103404877645909) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G002082P02AtanReduced = N3.frac (1078976769550000000000) (9503131103404877645909) := rfl
  have hInt14 : (9503131103404877645909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9503131103404877645909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1078976769550000000000 : Int) * 9503131103404877645909 = (1078976769550000000000 : Int) * 9503131103404877645909 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G002082P02AtanMagnitude) = q11EdgeS003G002082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G002082P02AtanIndex_exact : atIdx q11EdgeS003G002082P02AtanReduced = q11EdgeS003G002082P02AtanIndex := by
  have hBridge1 : q11EdgeS003G002082P02AtanReduced = N3.frac (1078976769550000000000) (9503131103404877645909) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (9503131103404877645909 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9503131103404877645908 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1078976769550000000000 : Int) * 8 < (1 : Int) * 9503131103404877645909 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 871316947004877645908 rfl
  have hBridge13 : q11EdgeS003G002082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G002082P02AtanIndex]
theorem q11EdgeS003G002082P02AtanRatio_exact : (q11EdgeS003G002082P02AtanReduced - (q11EdgeS003G002082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS003G002082P02AtanReduced * ((q11EdgeS003G002082P02AtanIndex : Rat) / 4)) = q11EdgeS003G002082P02AtanRatio := by
  have hBridge1 : q11EdgeS003G002082P02AtanReduced = N3.frac (1078976769550000000000) (9503131103404877645909) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G002082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G002082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G002082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G002082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9503131103404877645909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9503131103404877645909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1078976769550000000000 : Int) * 1 - (0 : Int) * 9503131103404877645909) * (9503131103404877645909 : Int) = (1078976769550000000000 : Int) * 9503131103404877645909 * 1 := rfl
  have hBridge16 : (q11EdgeS003G002082P02AtanReduced - ((q11EdgeS003G002082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (1078976769550000000000) (9503131103404877645909) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9503131103404877645909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1078976769550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 9503131103404877645909 * 1 := rfl
  have hBridge22 : (q11EdgeS003G002082P02AtanReduced * ((q11EdgeS003G002082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G002082P02AtanReduced * ((q11EdgeS003G002082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9503131103404877645909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9503131103404877645909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1078976769550000000000 : Int) * 1 * (9503131103404877645909 : Int) = (1078976769550000000000 : Int) * 9503131103404877645909 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G002082P02AtanReduced - ((q11EdgeS003G002082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G002082P02AtanReduced * ((q11EdgeS003G002082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1078976769550000000000) (9503131103404877645909) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G002082P02AtanRatio = N3.frac (1078976769550000000000) (9503131103404877645909) := rfl
  have hInt35 : (9503131103404877645909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9503131103404877645909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1078976769550000000000 : Int) * 9503131103404877645909 = (1078976769550000000000 : Int) * 9503131103404877645909 := rfl
  have hBridge38 : ((q11EdgeS003G002082P02AtanReduced - ((q11EdgeS003G002082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G002082P02AtanReduced * ((q11EdgeS003G002082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G002082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G002082P02AtanDown_exact : rdn q11EdgeS003G002082P02AtanRatio = q11EdgeS003G002082P02AtanDown := by
  have hBridge1 : q11EdgeS003G002082P02AtanRatio = N3.frac (1078976769550000000000) (9503131103404877645909) := rfl
  have hInt2 : 0 < (9503131103404877645909 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (124837539471 : Int) * 9503131103404877645909 ≤ (1078976769550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1016335405709650825861 rfl
  have hInt4 : (1078976769550000000000 : Int) * 1099511627776 < ((124837539471 : Int)+1) * 9503131103404877645909 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8486795697695226820047 rfl
  have hBridge5 : (rdn q11EdgeS003G002082P02AtanRatio) = N3.frac (124837539471) 1099511627776 := root129_rdn_cert (124837539471 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G002082P02AtanDown = N3.frac (124837539471) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (124837539471 : Int) * 1099511627776 = (124837539471 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G002082P02AtanRatio) = q11EdgeS003G002082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G002082P02AtanUp_exact : rup q11EdgeS003G002082P02AtanRatio = q11EdgeS003G002082P02AtanUp := by
  have hBridge1 : q11EdgeS003G002082P02AtanRatio = N3.frac (1078976769550000000000) (9503131103404877645909) := rfl
  have hInt2 : 0 < (9503131103404877645909 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((124837539472 : Int)-1) * 9503131103404877645909 < (1078976769550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1016335405709650825860 rfl
  have hInt4 : (1078976769550000000000 : Int) * 1099511627776 ≤ (124837539472 : Int) * 9503131103404877645909 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8486795697695226820048 rfl
  have hBridge5 : (rup q11EdgeS003G002082P02AtanRatio) = N3.frac (124837539472) 1099511627776 := root129_rup_cert (124837539472 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G002082P02AtanUp = N3.frac (7802346217) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (124837539472 : Int) * 68719476736 = (7802346217 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G002082P02AtanRatio) = q11EdgeS003G002082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G002082P02AtanH0 : Rat := ((989926971259639160017761251104694144159626717843807141204354772131121196694036958051550918165555489114138262068775530566077 : Rat) / (385 * 2 ^ 400))
def q11EdgeS003G002082P02AtanH1 : Rat := ((816052348614952906078854071279176715914248511991013214197659478635653059526402063510777685080077289 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS003G002082P02AtanH2 : Rat := ((134806936430973325390347731880421325767275202887143351641904631243488564477 : Rat) / (385 * 2 ^ 240))
def q11EdgeS003G002082P02AtanH3 : Rat := ((15917028063193914731801429674621271185817092944455 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G002082P02AtanH4 : Rat := ((13157924314410359575129367 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G002082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G002082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G002082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G002082P02AtanP1 : Rat := ((15584411261173482959841 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G002082P02AtanP2 : Rat := ((242873874357390869706905478676357194018745281 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G002082P02AtanP3 : Rat := ((3785046342580155887030452831277319575521689159233134773984931260321 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G002082P02AtanP4 : Rat := ((58987718845369686243618990065760815987928480463548840063057179552009283316154413559768961 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G002082P02AtanP5 : Rat := ((919288869844714620062656046341690514610904812587894230419234255582233890676724218764110099800814125514401295201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G002082P02AtanP6 : Rat := ((14326575815479414800325342316515614841470361325204167620165302369751293574353328037628164273936927725730350101639170071823513469023041 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G002082P02AtanH6_exact : hsum (-q11EdgeS003G002082P02AtanDown ^ 2) 6 0 = q11EdgeS003G002082P02AtanH6 := by
  have hBridge1 : q11EdgeS003G002082P02AtanDown = N3.frac (124837539471) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124837539471 : Int) * (124837539471 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15584411261173482959841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G002082P02AtanDown * q11EdgeS003G002082P02AtanDown) = N3.frac (15584411261173482959841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P02AtanDown ^ 2) = (q11EdgeS003G002082P02AtanDown * q11EdgeS003G002082P02AtanDown) := pow_two q11EdgeS003G002082P02AtanDown
  have hBridge8 : (q11EdgeS003G002082P02AtanDown ^ 2) = N3.frac (15584411261173482959841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082P02AtanDown ^ 2)) = N3.frac (-15584411261173482959841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15584411261173482959841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G002082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G002082P02AtanH5_exact : hsum (-q11EdgeS003G002082P02AtanDown ^ 2) 5 1 = q11EdgeS003G002082P02AtanH5 := by
  have hBridge1 : q11EdgeS003G002082P02AtanDown = N3.frac (124837539471) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124837539471 : Int) * (124837539471 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15584411261173482959841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G002082P02AtanDown * q11EdgeS003G002082P02AtanDown) = N3.frac (15584411261173482959841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P02AtanDown ^ 2) = (q11EdgeS003G002082P02AtanDown * q11EdgeS003G002082P02AtanDown) := pow_two q11EdgeS003G002082P02AtanDown
  have hBridge8 : (q11EdgeS003G002082P02AtanDown ^ 2) = N3.frac (15584411261173482959841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082P02AtanDown ^ 2)) = N3.frac (-15584411261173482959841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15584411261173482959841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-15584411261173482959841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G002082P02AtanDown ^ 2)) * q11EdgeS003G002082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G002082P02AtanDown ^ 2)) * q11EdgeS003G002082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G002082P02AtanDown ^ 2)) * q11EdgeS003G002082P02AtanH6)) = q11EdgeS003G002082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082P02AtanDown ^ 2) 5 0 q11EdgeS003G002082P02AtanH6 q11EdgeS003G002082P02AtanH5 q11EdgeS003G002082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6369840fd5ba74ee : q11EdgeS003G002082P02AtanH4 = N3.frac (13157924314410359575129367) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G002082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P02AtanH4_exact : hsum (-q11EdgeS003G002082P02AtanDown ^ 2) 4 2 = q11EdgeS003G002082P02AtanH4 := by
  have hBridge1 : q11EdgeS003G002082P02AtanDown = N3.frac (124837539471) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124837539471 : Int) * (124837539471 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15584411261173482959841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G002082P02AtanDown * q11EdgeS003G002082P02AtanDown) = N3.frac (15584411261173482959841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P02AtanDown ^ 2) = (q11EdgeS003G002082P02AtanDown * q11EdgeS003G002082P02AtanDown) := pow_two q11EdgeS003G002082P02AtanDown
  have hBridge8 : (q11EdgeS003G002082P02AtanDown ^ 2) = N3.frac (15584411261173482959841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082P02AtanDown ^ 2)) = N3.frac (-15584411261173482959841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15584411261173482959841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082P02AtanH4 = N3.frac (13157924314410359575129367) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6369840fd5ba74ee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-15584411261173482959841 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-15584411261173482959841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G002082P02AtanDown ^ 2)) * q11EdgeS003G002082P02AtanH5) = N3.frac (-15584411261173482959841) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-15584411261173482959841 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13157924314410359575129367 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G002082P02AtanDown ^ 2)) * q11EdgeS003G002082P02AtanH5)) = N3.frac (13157924314410359575129367) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13157924314410359575129367 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13157924314410359575129367 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G002082P02AtanDown ^ 2)) * q11EdgeS003G002082P02AtanH5)) = q11EdgeS003G002082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082P02AtanDown ^ 2) 4 1 q11EdgeS003G002082P02AtanH5 q11EdgeS003G002082P02AtanH4 q11EdgeS003G002082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_cf9ec424abbfcd9e : q11EdgeS003G002082P02AtanH3 = N3.frac (15917028063193914731801429674621271185817092944455) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G002082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P02AtanH3_exact : hsum (-q11EdgeS003G002082P02AtanDown ^ 2) 3 3 = q11EdgeS003G002082P02AtanH3 := by
  have hBridge1 : q11EdgeS003G002082P02AtanDown = N3.frac (124837539471) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124837539471 : Int) * (124837539471 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15584411261173482959841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G002082P02AtanDown * q11EdgeS003G002082P02AtanDown) = N3.frac (15584411261173482959841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P02AtanDown ^ 2) = (q11EdgeS003G002082P02AtanDown * q11EdgeS003G002082P02AtanDown) := pow_two q11EdgeS003G002082P02AtanDown
  have hBridge8 : (q11EdgeS003G002082P02AtanDown ^ 2) = N3.frac (15584411261173482959841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082P02AtanDown ^ 2)) = N3.frac (-15584411261173482959841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15584411261173482959841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082P02AtanH3 = N3.frac (15917028063193914731801429674621271185817092944455) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cf9ec424abbfcd9e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082P02AtanH4 = N3.frac (13157924314410359575129367) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6369840fd5ba74ee
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-15584411261173482959841 : Int) * (13157924314410359575129367 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-22784278206573909777014783608263147199737861183 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G002082P02AtanDown ^ 2)) * q11EdgeS003G002082P02AtanH4) = N3.frac (-22784278206573909777014783608263147199737861183) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-22784278206573909777014783608263147199737861183 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15917028063193914731801429674621271185817092944455 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G002082P02AtanDown ^ 2)) * q11EdgeS003G002082P02AtanH4)) = N3.frac (15917028063193914731801429674621271185817092944455) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15917028063193914731801429674621271185817092944455 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15917028063193914731801429674621271185817092944455 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G002082P02AtanDown ^ 2)) * q11EdgeS003G002082P02AtanH4)) = q11EdgeS003G002082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082P02AtanDown ^ 2) 3 2 q11EdgeS003G002082P02AtanH4 q11EdgeS003G002082P02AtanH3 q11EdgeS003G002082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c03b5e24c813fc3a : q11EdgeS003G002082P02AtanH2 = N3.frac (134806936430973325390347731880421325767275202887143351641904631243488564477) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G002082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P02AtanH2_exact : hsum (-q11EdgeS003G002082P02AtanDown ^ 2) 2 4 = q11EdgeS003G002082P02AtanH2 := by
  have hBridge1 : q11EdgeS003G002082P02AtanDown = N3.frac (124837539471) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124837539471 : Int) * (124837539471 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15584411261173482959841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G002082P02AtanDown * q11EdgeS003G002082P02AtanDown) = N3.frac (15584411261173482959841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P02AtanDown ^ 2) = (q11EdgeS003G002082P02AtanDown * q11EdgeS003G002082P02AtanDown) := pow_two q11EdgeS003G002082P02AtanDown
  have hBridge8 : (q11EdgeS003G002082P02AtanDown ^ 2) = N3.frac (15584411261173482959841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082P02AtanDown ^ 2)) = N3.frac (-15584411261173482959841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15584411261173482959841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082P02AtanH2 = N3.frac (134806936430973325390347731880421325767275202887143351641904631243488564477) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c03b5e24c813fc3a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082P02AtanH3 = N3.frac (15917028063193914731801429674621271185817092944455) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cf9ec424abbfcd9e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-15584411261173482959841 : Int) * (15917028063193914731801429674621271185817092944455 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-248057511392453597513235135356679990288211434455861626691809251208631655 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G002082P02AtanDown ^ 2)) * q11EdgeS003G002082P02AtanH3) = N3.frac (-248057511392453597513235135356679990288211434455861626691809251208631655) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-248057511392453597513235135356679990288211434455861626691809251208631655 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (134806936430973325390347731880421325767275202887143351641904631243488564477 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G002082P02AtanDown ^ 2)) * q11EdgeS003G002082P02AtanH3)) = N3.frac (134806936430973325390347731880421325767275202887143351641904631243488564477) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (134806936430973325390347731880421325767275202887143351641904631243488564477 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (134806936430973325390347731880421325767275202887143351641904631243488564477 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G002082P02AtanDown ^ 2)) * q11EdgeS003G002082P02AtanH3)) = q11EdgeS003G002082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082P02AtanDown ^ 2) 2 3 q11EdgeS003G002082P02AtanH3 q11EdgeS003G002082P02AtanH2 q11EdgeS003G002082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c118de40778e1fd6 : q11EdgeS003G002082P02AtanH1 = N3.frac (816052348614952906078854071279176715914248511991013214197659478635653059526402063510777685080077289) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G002082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P02AtanH1_exact : hsum (-q11EdgeS003G002082P02AtanDown ^ 2) 1 5 = q11EdgeS003G002082P02AtanH1 := by
  have hBridge1 : q11EdgeS003G002082P02AtanDown = N3.frac (124837539471) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124837539471 : Int) * (124837539471 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15584411261173482959841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G002082P02AtanDown * q11EdgeS003G002082P02AtanDown) = N3.frac (15584411261173482959841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P02AtanDown ^ 2) = (q11EdgeS003G002082P02AtanDown * q11EdgeS003G002082P02AtanDown) := pow_two q11EdgeS003G002082P02AtanDown
  have hBridge8 : (q11EdgeS003G002082P02AtanDown ^ 2) = N3.frac (15584411261173482959841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082P02AtanDown ^ 2)) = N3.frac (-15584411261173482959841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15584411261173482959841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082P02AtanH1 = N3.frac (816052348614952906078854071279176715914248511991013214197659478635653059526402063510777685080077289) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c118de40778e1fd6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082P02AtanH2 = N3.frac (134806936430973325390347731880421325767275202887143351641904631243488564477) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c03b5e24c813fc3a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-15584411261173482959841 : Int) * (134806936430973325390347731880421325767275202887143351641904631243488564477 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-2100886738199158547743095198700282735930909705432700743983846791967178299714849416020906130168157 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G002082P02AtanDown ^ 2)) * q11EdgeS003G002082P02AtanH2) = N3.frac (-2100886738199158547743095198700282735930909705432700743983846791967178299714849416020906130168157) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-2100886738199158547743095198700282735930909705432700743983846791967178299714849416020906130168157 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (816052348614952906078854071279176715914248511991013214197659478635653059526402063510777685080077289 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G002082P02AtanDown ^ 2)) * q11EdgeS003G002082P02AtanH2)) = N3.frac (816052348614952906078854071279176715914248511991013214197659478635653059526402063510777685080077289) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (816052348614952906078854071279176715914248511991013214197659478635653059526402063510777685080077289 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (816052348614952906078854071279176715914248511991013214197659478635653059526402063510777685080077289 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G002082P02AtanDown ^ 2)) * q11EdgeS003G002082P02AtanH2)) = q11EdgeS003G002082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082P02AtanDown ^ 2) 1 4 q11EdgeS003G002082P02AtanH2 q11EdgeS003G002082P02AtanH1 q11EdgeS003G002082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_206f8e41129d0bde : q11EdgeS003G002082P02AtanH0 = N3.frac (989926971259639160017761251104694144159626717843807141204354772131121196694036958051550918165555489114138262068775530566077) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G002082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P02AtanH0_exact : hsum (-q11EdgeS003G002082P02AtanDown ^ 2) 0 6 = q11EdgeS003G002082P02AtanH0 := by
  have hBridge1 : q11EdgeS003G002082P02AtanDown = N3.frac (124837539471) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124837539471 : Int) * (124837539471 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15584411261173482959841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G002082P02AtanDown * q11EdgeS003G002082P02AtanDown) = N3.frac (15584411261173482959841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P02AtanDown ^ 2) = (q11EdgeS003G002082P02AtanDown * q11EdgeS003G002082P02AtanDown) := pow_two q11EdgeS003G002082P02AtanDown
  have hBridge8 : (q11EdgeS003G002082P02AtanDown ^ 2) = N3.frac (15584411261173482959841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082P02AtanDown ^ 2)) = N3.frac (-15584411261173482959841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15584411261173482959841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082P02AtanH0 = N3.frac (989926971259639160017761251104694144159626717843807141204354772131121196694036958051550918165555489114138262068775530566077) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_206f8e41129d0bde
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082P02AtanH1 = N3.frac (816052348614952906078854071279176715914248511991013214197659478635653059526402063510777685080077289) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c118de40778e1fd6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-15584411261173482959841 : Int) * (816052348614952906078854071279176715914248511991013214197659478635653059526402063510777685080077289 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-4239231803820646999767630116465427457310012395443911235449080137028137782446901880862542847297575988684459140732254383683 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G002082P02AtanDown ^ 2)) * q11EdgeS003G002082P02AtanH1) = N3.frac (-4239231803820646999767630116465427457310012395443911235449080137028137782446901880862542847297575988684459140732254383683) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-4239231803820646999767630116465427457310012395443911235449080137028137782446901880862542847297575988684459140732254383683 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (989926971259639160017761251104694144159626717843807141204354772131121196694036958051550918165555489114138262068775530566077 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G002082P02AtanDown ^ 2)) * q11EdgeS003G002082P02AtanH1)) = N3.frac (989926971259639160017761251104694144159626717843807141204354772131121196694036958051550918165555489114138262068775530566077) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (989926971259639160017761251104694144159626717843807141204354772131121196694036958051550918165555489114138262068775530566077 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (989926971259639160017761251104694144159626717843807141204354772131121196694036958051550918165555489114138262068775530566077 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G002082P02AtanDown ^ 2)) * q11EdgeS003G002082P02AtanH1)) = q11EdgeS003G002082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082P02AtanDown ^ 2) 0 5 q11EdgeS003G002082P02AtanH1 q11EdgeS003G002082P02AtanH0 q11EdgeS003G002082P02AtanH1_exact hBridge33
theorem q11EdgeS003G002082P02AtanP0_exact : (q11EdgeS003G002082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G002082P02AtanP0 := by
  have hBridge1 : q11EdgeS003G002082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G002082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d344091463f9e66c : q11EdgeS003G002082P02AtanP1 = N3.frac (15584411261173482959841) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G002082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P02AtanP1_exact : (q11EdgeS003G002082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G002082P02AtanP1 := by
  have hBridge1 : q11EdgeS003G002082P02AtanP1 = N3.frac (15584411261173482959841) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d344091463f9e66c
  have hBridge2 : q11EdgeS003G002082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G002082P02AtanDown = N3.frac (124837539471) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124837539471 : Int) * (124837539471 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15584411261173482959841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G002082P02AtanDown * q11EdgeS003G002082P02AtanDown) = N3.frac (15584411261173482959841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P02AtanDown ^ 2) = (q11EdgeS003G002082P02AtanDown * q11EdgeS003G002082P02AtanDown) := pow_two q11EdgeS003G002082P02AtanDown
  have hBridge10 : (q11EdgeS003G002082P02AtanDown ^ 2) = N3.frac (15584411261173482959841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (15584411261173482959841 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15584411261173482959841 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082P02AtanP0 * (q11EdgeS003G002082P02AtanDown ^ 2)) = N3.frac (15584411261173482959841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15584411261173482959841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (15584411261173482959841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082P02AtanP0 * (q11EdgeS003G002082P02AtanDown ^ 2)) = q11EdgeS003G002082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P02AtanDown ^ 2) 0 q11EdgeS003G002082P02AtanP0 q11EdgeS003G002082P02AtanP1 q11EdgeS003G002082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_14e6e601f06e581f : q11EdgeS003G002082P02AtanP2 = N3.frac (242873874357390869706905478676357194018745281) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G002082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P02AtanP2_exact : (q11EdgeS003G002082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G002082P02AtanP2 := by
  have hBridge1 : q11EdgeS003G002082P02AtanP2 = N3.frac (242873874357390869706905478676357194018745281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_14e6e601f06e581f
  have hBridge2 : q11EdgeS003G002082P02AtanP1 = N3.frac (15584411261173482959841) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d344091463f9e66c
  have hBridge3 : q11EdgeS003G002082P02AtanDown = N3.frac (124837539471) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124837539471 : Int) * (124837539471 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15584411261173482959841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G002082P02AtanDown * q11EdgeS003G002082P02AtanDown) = N3.frac (15584411261173482959841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P02AtanDown ^ 2) = (q11EdgeS003G002082P02AtanDown * q11EdgeS003G002082P02AtanDown) := pow_two q11EdgeS003G002082P02AtanDown
  have hBridge10 : (q11EdgeS003G002082P02AtanDown ^ 2) = N3.frac (15584411261173482959841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15584411261173482959841 : Int) * (15584411261173482959841 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (242873874357390869706905478676357194018745281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082P02AtanP1 * (q11EdgeS003G002082P02AtanDown ^ 2)) = N3.frac (242873874357390869706905478676357194018745281) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (242873874357390869706905478676357194018745281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (242873874357390869706905478676357194018745281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082P02AtanP1 * (q11EdgeS003G002082P02AtanDown ^ 2)) = q11EdgeS003G002082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P02AtanDown ^ 2) 1 q11EdgeS003G002082P02AtanP1 q11EdgeS003G002082P02AtanP2 q11EdgeS003G002082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_48c1fc20a9ff8cea : q11EdgeS003G002082P02AtanP3 = N3.frac (3785046342580155887030452831277319575521689159233134773984931260321) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G002082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P02AtanP3_exact : (q11EdgeS003G002082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G002082P02AtanP3 := by
  have hBridge1 : q11EdgeS003G002082P02AtanP3 = N3.frac (3785046342580155887030452831277319575521689159233134773984931260321) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_48c1fc20a9ff8cea
  have hBridge2 : q11EdgeS003G002082P02AtanP2 = N3.frac (242873874357390869706905478676357194018745281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_14e6e601f06e581f
  have hBridge3 : q11EdgeS003G002082P02AtanDown = N3.frac (124837539471) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124837539471 : Int) * (124837539471 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15584411261173482959841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G002082P02AtanDown * q11EdgeS003G002082P02AtanDown) = N3.frac (15584411261173482959841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P02AtanDown ^ 2) = (q11EdgeS003G002082P02AtanDown * q11EdgeS003G002082P02AtanDown) := pow_two q11EdgeS003G002082P02AtanDown
  have hBridge10 : (q11EdgeS003G002082P02AtanDown ^ 2) = N3.frac (15584411261173482959841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (242873874357390869706905478676357194018745281 : Int) * (15584411261173482959841 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3785046342580155887030452831277319575521689159233134773984931260321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082P02AtanP2 * (q11EdgeS003G002082P02AtanDown ^ 2)) = N3.frac (3785046342580155887030452831277319575521689159233134773984931260321) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3785046342580155887030452831277319575521689159233134773984931260321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3785046342580155887030452831277319575521689159233134773984931260321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082P02AtanP2 * (q11EdgeS003G002082P02AtanDown ^ 2)) = q11EdgeS003G002082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P02AtanDown ^ 2) 2 q11EdgeS003G002082P02AtanP2 q11EdgeS003G002082P02AtanP3 q11EdgeS003G002082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8a22306e24b21867 : q11EdgeS003G002082P02AtanP4 = N3.frac (58987718845369686243618990065760815987928480463548840063057179552009283316154413559768961) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G002082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P02AtanP4_exact : (q11EdgeS003G002082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G002082P02AtanP4 := by
  have hBridge1 : q11EdgeS003G002082P02AtanP4 = N3.frac (58987718845369686243618990065760815987928480463548840063057179552009283316154413559768961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8a22306e24b21867
  have hBridge2 : q11EdgeS003G002082P02AtanP3 = N3.frac (3785046342580155887030452831277319575521689159233134773984931260321) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_48c1fc20a9ff8cea
  have hBridge3 : q11EdgeS003G002082P02AtanDown = N3.frac (124837539471) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124837539471 : Int) * (124837539471 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15584411261173482959841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G002082P02AtanDown * q11EdgeS003G002082P02AtanDown) = N3.frac (15584411261173482959841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P02AtanDown ^ 2) = (q11EdgeS003G002082P02AtanDown * q11EdgeS003G002082P02AtanDown) := pow_two q11EdgeS003G002082P02AtanDown
  have hBridge10 : (q11EdgeS003G002082P02AtanDown ^ 2) = N3.frac (15584411261173482959841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3785046342580155887030452831277319575521689159233134773984931260321 : Int) * (15584411261173482959841 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (58987718845369686243618990065760815987928480463548840063057179552009283316154413559768961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082P02AtanP3 * (q11EdgeS003G002082P02AtanDown ^ 2)) = N3.frac (58987718845369686243618990065760815987928480463548840063057179552009283316154413559768961) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (58987718845369686243618990065760815987928480463548840063057179552009283316154413559768961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (58987718845369686243618990065760815987928480463548840063057179552009283316154413559768961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082P02AtanP3 * (q11EdgeS003G002082P02AtanDown ^ 2)) = q11EdgeS003G002082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P02AtanDown ^ 2) 3 q11EdgeS003G002082P02AtanP3 q11EdgeS003G002082P02AtanP4 q11EdgeS003G002082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_fa04fa8e3c04c3cc : q11EdgeS003G002082P02AtanP5 = N3.frac (919288869844714620062656046341690514610904812587894230419234255582233890676724218764110099800814125514401295201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G002082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P02AtanP5_exact : (q11EdgeS003G002082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G002082P02AtanP5 := by
  have hBridge1 : q11EdgeS003G002082P02AtanP5 = N3.frac (919288869844714620062656046341690514610904812587894230419234255582233890676724218764110099800814125514401295201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fa04fa8e3c04c3cc
  have hBridge2 : q11EdgeS003G002082P02AtanP4 = N3.frac (58987718845369686243618990065760815987928480463548840063057179552009283316154413559768961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8a22306e24b21867
  have hBridge3 : q11EdgeS003G002082P02AtanDown = N3.frac (124837539471) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124837539471 : Int) * (124837539471 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15584411261173482959841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G002082P02AtanDown * q11EdgeS003G002082P02AtanDown) = N3.frac (15584411261173482959841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P02AtanDown ^ 2) = (q11EdgeS003G002082P02AtanDown * q11EdgeS003G002082P02AtanDown) := pow_two q11EdgeS003G002082P02AtanDown
  have hBridge10 : (q11EdgeS003G002082P02AtanDown ^ 2) = N3.frac (15584411261173482959841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (58987718845369686243618990065760815987928480463548840063057179552009283316154413559768961 : Int) * (15584411261173482959841 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (919288869844714620062656046341690514610904812587894230419234255582233890676724218764110099800814125514401295201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082P02AtanP4 * (q11EdgeS003G002082P02AtanDown ^ 2)) = N3.frac (919288869844714620062656046341690514610904812587894230419234255582233890676724218764110099800814125514401295201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (919288869844714620062656046341690514610904812587894230419234255582233890676724218764110099800814125514401295201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (919288869844714620062656046341690514610904812587894230419234255582233890676724218764110099800814125514401295201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082P02AtanP4 * (q11EdgeS003G002082P02AtanDown ^ 2)) = q11EdgeS003G002082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P02AtanDown ^ 2) 4 q11EdgeS003G002082P02AtanP4 q11EdgeS003G002082P02AtanP5 q11EdgeS003G002082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_df42580332456e93 : q11EdgeS003G002082P02AtanP6 = N3.frac (14326575815479414800325342316515614841470361325204167620165302369751293574353328037628164273936927725730350101639170071823513469023041) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G002082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P02AtanP6_exact : (q11EdgeS003G002082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G002082P02AtanP6 := by
  have hBridge1 : q11EdgeS003G002082P02AtanP6 = N3.frac (14326575815479414800325342316515614841470361325204167620165302369751293574353328037628164273936927725730350101639170071823513469023041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_df42580332456e93
  have hBridge2 : q11EdgeS003G002082P02AtanP5 = N3.frac (919288869844714620062656046341690514610904812587894230419234255582233890676724218764110099800814125514401295201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fa04fa8e3c04c3cc
  have hBridge3 : q11EdgeS003G002082P02AtanDown = N3.frac (124837539471) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124837539471 : Int) * (124837539471 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15584411261173482959841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G002082P02AtanDown * q11EdgeS003G002082P02AtanDown) = N3.frac (15584411261173482959841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P02AtanDown ^ 2) = (q11EdgeS003G002082P02AtanDown * q11EdgeS003G002082P02AtanDown) := pow_two q11EdgeS003G002082P02AtanDown
  have hBridge10 : (q11EdgeS003G002082P02AtanDown ^ 2) = N3.frac (15584411261173482959841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (919288869844714620062656046341690514610904812587894230419234255582233890676724218764110099800814125514401295201 : Int) * (15584411261173482959841 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (14326575815479414800325342316515614841470361325204167620165302369751293574353328037628164273936927725730350101639170071823513469023041 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082P02AtanP5 * (q11EdgeS003G002082P02AtanDown ^ 2)) = N3.frac (14326575815479414800325342316515614841470361325204167620165302369751293574353328037628164273936927725730350101639170071823513469023041) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14326575815479414800325342316515614841470361325204167620165302369751293574353328037628164273936927725730350101639170071823513469023041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (14326575815479414800325342316515614841470361325204167620165302369751293574353328037628164273936927725730350101639170071823513469023041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082P02AtanP5 * (q11EdgeS003G002082P02AtanDown ^ 2)) = q11EdgeS003G002082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P02AtanDown ^ 2) 5 q11EdgeS003G002082P02AtanP5 q11EdgeS003G002082P02AtanP6 q11EdgeS003G002082P02AtanP5_exact hBridge19
def q11EdgeS003G002082P02AtanSeries : QI := ⟨((1942188430366367674358682792730530212574572863413760077290006087494485350112226496301179182552306212058500797370911650123846558870961680024555312176419017882161 : Rat) / (5005 * 2 ^ 520)), ((1942188430383369166597878206651196276018598956349110926016545359604195816969150409103964174022900509141025607105641093283308541160396928463909149337194382722511 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS003G002082P02AtanShifted : QI := ⟨((1942188430366367674358682792730530212574572863413760077290006087494485350112226496301179182552306212058500797370911650123846558870961680024555312176419017882161 : Rat) / (5005 * 2 ^ 520)), ((1942188430383369166597878206651196276018598956349110926016545359604195816969150409103964174022900509141025607105641093283308541160396928463909149337194382722511 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS003G002082P02AtanPositive : QI := ⟨((477652872825562408847919997447257813431559623751900651485630637642103618405535853743916698743920784446834364850837873297147174894238510260181024559927478349896302608766656173 : Rat) / (95462799072265625 * 2 ^ 520)), ((477652872825886686579340346466175856901994520729971039924000828859578624047319990264986112893259649124925573065378467269899086103072608173456615953124000477926218085164982611 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS003G002082P02AtanValue : QI := ⟨((1602803607425 : Rat) / 1099511627776), ((1602803607427 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_56448b664446440a : q11EdgeS003G002082P02AtanSeries.lo = N3.frac (1942188430366367674358682792730530212574572863413760077290006087494485350112226496301179182552306212058500797370911650123846558870961680024555312176419017882161) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G002082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0a4359029566fff2 : q11EdgeS003G002082P02AtanSeries.hi = N3.frac (1942188430383369166597878206651196276018598956349110926016545359604195816969150409103964174022900509141025607105641093283308541160396928463909149337194382722511) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G002082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P02AtanSeries_exact : atser q11EdgeS003G002082P02AtanRatio = q11EdgeS003G002082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G002082P02AtanRatio q11EdgeS003G002082P02AtanDown q11EdgeS003G002082P02AtanUp q11EdgeS003G002082P02AtanH0 q11EdgeS003G002082P02AtanP6 q11EdgeS003G002082P02AtanSeries
    q11EdgeS003G002082P02AtanDown_exact q11EdgeS003G002082P02AtanUp_exact q11EdgeS003G002082P02AtanH0_exact q11EdgeS003G002082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082P02AtanDown = N3.frac (124837539471) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G002082P02AtanUp = N3.frac (7802346217) (68719476736) := rfl
  have hBridge6 : q11EdgeS003G002082P02AtanH0 = N3.frac (989926971259639160017761251104694144159626717843807141204354772131121196694036958051550918165555489114138262068775530566077) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_206f8e41129d0bde
  have hBridge7 : q11EdgeS003G002082P02AtanP6 = N3.frac (14326575815479414800325342316515614841470361325204167620165302369751293574353328037628164273936927725730350101639170071823513469023041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_df42580332456e93
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (124837539471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 124837539471 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G002082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (124837539471 : Int) * (989926971259639160017761251104694144159626717843807141204354772131121196694036958051550918165555489114138262068775530566077 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (123580047348032686227934555245836597574909964513452454003010309343006053179776593461093258999258824284926946115162107413681604461125267 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G002082P02AtanDown * q11EdgeS003G002082P02AtanH0) = N3.frac (123580047348032686227934555245836597574909964513452454003010309343006053179776593461093258999258824284926946115162107413681604461125267) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (124837539471 : Int) * (14326575815479414800325342316515614841470361325204167620165302369751293574353328037628164273936927725730350101639170071823513469023041 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1788494473849185457923596505079604642959889639611807142416086070128476948041642262197616930768873271525336843116028755640949767635064016645951311 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G002082P02AtanDown * q11EdgeS003G002082P02AtanP6) = N3.frac (1788494473849185457923596505079604642959889639611807142416086070128476948041642262197616930768873271525336843116028755640949767635064016645951311) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1788494473849185457923596505079604642959889639611807142416086070128476948041642262197616930768873271525336843116028755640949767635064016645951311 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1788494473849185457923596505079604642959889639611807142416086070128476948041642262197616930768873271525336843116028755640949767635064016645951311 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G002082P02AtanDown * q11EdgeS003G002082P02AtanP6) / (13 : Rat)) = N3.frac (1788494473849185457923596505079604642959889639611807142416086070128476948041642262197616930768873271525336843116028755640949767635064016645951311) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((123580047348032686227934555245836597574909964513452454003010309343006053179776593461093258999258824284926946115162107413681604461125267 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1788494473849185457923596505079604642959889639611807142416086070128476948041642262197616930768873271525336843116028755640949767635064016645951311 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1942188430366367674358682792730530212574572863413760077290006087494485350112226496301179182552306212058500797370911650123846558870961680024555312176419017882161 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G002082P02AtanDown * q11EdgeS003G002082P02AtanH0) - ((q11EdgeS003G002082P02AtanDown * q11EdgeS003G002082P02AtanP6) / (13 : Rat))) = N3.frac (1942188430366367674358682792730530212574572863413760077290006087494485350112226496301179182552306212058500797370911650123846558870961680024555312176419017882161) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((123580047348032686227934555245836597574909964513452454003010309343006053179776593461093258999258824284926946115162107413681604461125267 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1788494473849185457923596505079604642959889639611807142416086070128476948041642262197616930768873271525336843116028755640949767635064016645951311 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1942188430367744815103546665533131381883484158988839192312507178994145736386225423551171247094198377095192829789986159493045901012805211345634311469236400391631 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G002082P02AtanDown * q11EdgeS003G002082P02AtanH0) + ((q11EdgeS003G002082P02AtanDown * q11EdgeS003G002082P02AtanP6) / (13 : Rat))) = N3.frac (1942188430367744815103546665533131381883484158988839192312507178994145736386225423551171247094198377095192829789986159493045901012805211345634311469236400391631) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((7802346217 : Int) * 1099511627776 - (124837539471 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G002082P02AtanUp - q11EdgeS003G002082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1942188430367744815103546665533131381883484158988839192312507178994145736386225423551171247094198377095192829789986159493045901012805211345634311469236400391631 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1942188430383369166597878206651196276018598956349110926016545359604195816969150409103964174022900509141025607105641093283308541160396928463909149337194382722511 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G002082P02AtanDown * q11EdgeS003G002082P02AtanH0) + ((q11EdgeS003G002082P02AtanDown * q11EdgeS003G002082P02AtanP6) / (13 : Rat))) + (q11EdgeS003G002082P02AtanUp - q11EdgeS003G002082P02AtanDown)) = N3.frac (1942188430383369166597878206651196276018598956349110926016545359604195816969150409103964174022900509141025607105641093283308541160396928463909149337194382722511) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G002082P02AtanSeries.lo = N3.frac (1942188430366367674358682792730530212574572863413760077290006087494485350112226496301179182552306212058500797370911650123846558870961680024555312176419017882161) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_56448b664446440a
  have hBridge52 : q11EdgeS003G002082P02AtanSeries.hi = N3.frac (1942188430383369166597878206651196276018598956349110926016545359604195816969150409103964174022900509141025607105641093283308541160396928463909149337194382722511) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0a4359029566fff2
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1942188430366367674358682792730530212574572863413760077290006087494485350112226496301179182552306212058500797370911650123846558870961680024555312176419017882161 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1942188430366367674358682792730530212574572863413760077290006087494485350112226496301179182552306212058500797370911650123846558870961680024555312176419017882161 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G002082P02AtanDown * q11EdgeS003G002082P02AtanH0) - ((q11EdgeS003G002082P02AtanDown * q11EdgeS003G002082P02AtanP6) / (13 : Rat))) = q11EdgeS003G002082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1942188430383369166597878206651196276018598956349110926016545359604195816969150409103964174022900509141025607105641093283308541160396928463909149337194382722511 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1942188430383369166597878206651196276018598956349110926016545359604195816969150409103964174022900509141025607105641093283308541160396928463909149337194382722511 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G002082P02AtanDown * q11EdgeS003G002082P02AtanH0) + ((q11EdgeS003G002082P02AtanDown * q11EdgeS003G002082P02AtanP6) / (13 : Rat))) + (q11EdgeS003G002082P02AtanUp - q11EdgeS003G002082P02AtanDown)) = q11EdgeS003G002082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f13537bec0e7a28a : q11EdgeS003G002082P02AtanShifted.lo = N3.frac (1942188430366367674358682792730530212574572863413760077290006087494485350112226496301179182552306212058500797370911650123846558870961680024555312176419017882161) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G002082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9c0a7b0754c8e68b : q11EdgeS003G002082P02AtanShifted.hi = N3.frac (1942188430383369166597878206651196276018598956349110926016545359604195816969150409103964174022900509141025607105641093283308541160396928463909149337194382722511) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G002082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P02AtanShifted_exact : atanS q11EdgeS003G002082P02AtanReduced = q11EdgeS003G002082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G002082P02AtanReduced q11EdgeS003G002082P02AtanRatio q11EdgeS003G002082P02AtanIndex q11EdgeS003G002082P02AtanSeries q11EdgeS003G002082P02AtanShifted
    q11EdgeS003G002082P02AtanIndex_exact q11EdgeS003G002082P02AtanRatio_exact q11EdgeS003G002082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082P02AtanSeries.lo = N3.frac (1942188430366367674358682792730530212574572863413760077290006087494485350112226496301179182552306212058500797370911650123846558870961680024555312176419017882161) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_56448b664446440a
  have hBridge5 : q11EdgeS003G002082P02AtanSeries.hi = N3.frac (1942188430383369166597878206651196276018598956349110926016545359604195816969150409103964174022900509141025607105641093283308541160396928463909149337194382722511) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0a4359029566fff2
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1942188430366367674358682792730530212574572863413760077290006087494485350112226496301179182552306212058500797370911650123846558870961680024555312176419017882161 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1942188430366367674358682792730530212574572863413760077290006087494485350112226496301179182552306212058500797370911650123846558870961680024555312176419017882161 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G002082P02AtanSeries.lo) = N3.frac (1942188430366367674358682792730530212574572863413760077290006087494485350112226496301179182552306212058500797370911650123846558870961680024555312176419017882161) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1942188430383369166597878206651196276018598956349110926016545359604195816969150409103964174022900509141025607105641093283308541160396928463909149337194382722511 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1942188430383369166597878206651196276018598956349110926016545359604195816969150409103964174022900509141025607105641093283308541160396928463909149337194382722511 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G002082P02AtanSeries.hi) = N3.frac (1942188430383369166597878206651196276018598956349110926016545359604195816969150409103964174022900509141025607105641093283308541160396928463909149337194382722511) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G002082P02AtanShifted.lo = N3.frac (1942188430366367674358682792730530212574572863413760077290006087494485350112226496301179182552306212058500797370911650123846558870961680024555312176419017882161) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f13537bec0e7a28a
  have hBridge17 : q11EdgeS003G002082P02AtanShifted.hi = N3.frac (1942188430383369166597878206651196276018598956349110926016545359604195816969150409103964174022900509141025607105641093283308541160396928463909149337194382722511) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9c0a7b0754c8e68b
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (1942188430366367674358682792730530212574572863413760077290006087494485350112226496301179182552306212058500797370911650123846558870961680024555312176419017882161 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1942188430366367674358682792730530212574572863413760077290006087494485350112226496301179182552306212058500797370911650123846558870961680024555312176419017882161 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G002082P02AtanSeries.lo) = q11EdgeS003G002082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (1942188430383369166597878206651196276018598956349110926016545359604195816969150409103964174022900509141025607105641093283308541160396928463909149337194382722511 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1942188430383369166597878206651196276018598956349110926016545359604195816969150409103964174022900509141025607105641093283308541160396928463909149337194382722511 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G002082P02AtanSeries.hi) = q11EdgeS003G002082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G002082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_adcc76bc2ac8f611 : q11EdgeS003G002082P02AtanPositive.lo = N3.frac (477652872825562408847919997447257813431559623751900651485630637642103618405535853743916698743920784446834364850837873297147174894238510260181024559927478349896302608766656173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G002082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7db09cb34ce7e434 : q11EdgeS003G002082P02AtanPositive.hi = N3.frac (477652872825886686579340346466175856901994520729971039924000828859578624047319990264986112893259649124925573065378467269899086103072608173456615953124000477926218085164982611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G002082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P02AtanPositive_exact : atanP q11EdgeS003G002082P02AtanMagnitude = q11EdgeS003G002082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G002082P02AtanMagnitude q11EdgeS003G002082P02AtanReduced q11EdgeS003G002082P02AtanShifted q11EdgeS003G002082P02AtanPositive
    q11EdgeS003G002082P02AtanReduced_exact q11EdgeS003G002082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082P02AtanMagnitude = N3.frac (9503131103404877645909) (1078976769550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1078976769550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1078976769549999999999 rfl
  have hInt7 : (1 : Int) * 1078976769550000000000 < (9503131103404877645909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8424154333854877645908 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G002082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G002082P02AtanShifted.lo = N3.frac (1942188430366367674358682792730530212574572863413760077290006087494485350112226496301179182552306212058500797370911650123846558870961680024555312176419017882161) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f13537bec0e7a28a
  have hBridge24 : q11EdgeS003G002082P02AtanShifted.hi = N3.frac (1942188430383369166597878206651196276018598956349110926016545359604195816969150409103964174022900509141025607105641093283308541160396928463909149337194382722511) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9c0a7b0754c8e68b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1942188430383369166597878206651196276018598956349110926016545359604195816969150409103964174022900509141025607105641093283308541160396928463909149337194382722511 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (477652872825562408847919997447257813431559623751900651485630637642103618405535853743916698743920784446834364850837873297147174894238510260181024559927478349896302608766656173 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G002082P02AtanShifted.hi) = N3.frac (477652872825562408847919997447257813431559623751900651485630637642103618405535853743916698743920784446834364850837873297147174894238510260181024559927478349896302608766656173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1942188430366367674358682792730530212574572863413760077290006087494485350112226496301179182552306212058500797370911650123846558870961680024555312176419017882161 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (477652872825886686579340346466175856901994520729971039924000828859578624047319990264986112893259649124925573065378467269899086103072608173456615953124000477926218085164982611 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G002082P02AtanShifted.lo) = N3.frac (477652872825886686579340346466175856901994520729971039924000828859578624047319990264986112893259649124925573065378467269899086103072608173456615953124000477926218085164982611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G002082P02AtanPositive.lo = N3.frac (477652872825562408847919997447257813431559623751900651485630637642103618405535853743916698743920784446834364850837873297147174894238510260181024559927478349896302608766656173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_adcc76bc2ac8f611
  have hBridge46 : q11EdgeS003G002082P02AtanPositive.hi = N3.frac (477652872825886686579340346466175856901994520729971039924000828859578624047319990264986112893259649124925573065378467269899086103072608173456615953124000477926218085164982611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7db09cb34ce7e434
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (477652872825562408847919997447257813431559623751900651485630637642103618405535853743916698743920784446834364850837873297147174894238510260181024559927478349896302608766656173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (477652872825562408847919997447257813431559623751900651485630637642103618405535853743916698743920784446834364850837873297147174894238510260181024559927478349896302608766656173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G002082P02AtanShifted.hi) = q11EdgeS003G002082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (477652872825886686579340346466175856901994520729971039924000828859578624047319990264986112893259649124925573065378467269899086103072608173456615953124000477926218085164982611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (477652872825886686579340346466175856901994520729971039924000828859578624047319990264986112893259649124925573065378467269899086103072608173456615953124000477926218085164982611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G002082P02AtanShifted.lo) = q11EdgeS003G002082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G002082P02AtanValue_exact : atanI q11EdgeS003G002082P02AtanArgument = q11EdgeS003G002082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G002082P02AtanArgument q11EdgeS003G002082P02AtanMagnitude q11EdgeS003G002082P02AtanPositive q11EdgeS003G002082P02AtanValue
    q11EdgeS003G002082P02AtanMagnitude_exact q11EdgeS003G002082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082P02AtanArgument = N3.frac (9503131103404877645909) (1078976769550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1078976769550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1078976769549999999999 rfl
  have hInt7 : (0 : Int) * 1078976769550000000000 ≤ (9503131103404877645909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9503131103404877645909 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G002082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G002082P02AtanPositive.lo = N3.frac (477652872825562408847919997447257813431559623751900651485630637642103618405535853743916698743920784446834364850837873297147174894238510260181024559927478349896302608766656173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_adcc76bc2ac8f611
  have hBridge10 : q11EdgeS003G002082P02AtanPositive.hi = N3.frac (477652872825886686579340346466175856901994520729971039924000828859578624047319990264986112893259649124925573065378467269899086103072608173456615953124000477926218085164982611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7db09cb34ce7e434
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1602803607425 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (477652872825562408847919997447257813431559623751900651485630637642103618405535853743916698743920784446834364850837873297147174894238510260181024559927478349896302608766656173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 127147767479880796603791406250612074422902820970172652426802998335705782332566772243299906727522962959147461652380225351534077205366747979355041343330482168901416527748661248 rfl
  have hInt13 : (477652872825562408847919997447257813431559623751900651485630637642103618405535853743916698743920784446834364850837873297147174894238510260181024559927478349896302608766656173 : Int) * 1099511627776 < ((1602803607425 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 200518632370523004584528882401830600713983047838738133000474467610717210687541150700515429514300043171656295428788537756488570174876379865283144268366055431098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS003G002082P02AtanPositive.lo) = N3.frac (1602803607425) 1099511627776 := root129_rdn_cert (1602803607425 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1602803607427 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (477652872825886686579340346466175856901994520729971039924000828859578624047319990264986112893259649124925573065378467269899086103072608173456615953124000477926218085164982611 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 156028503954973485696093712113171106279053119538281469001848202182142296408100120925746026913554545392414815581559945683710297583333992957280552583809786047319828135344603135 rfl
  have hInt17 : (477652872825886686579340346466175856901994520729971039924000828859578624047319990264986112893259649124925573065378467269899086103072608173456615953124000477926218085164982611 : Int) * 1099511627776 ≤ (1602803607427 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 171637895895430315492226576539271568857832749270629316425429263764280696612007802018069309328268460738388941499608817424312349796909134887357633027886751552680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS003G002082P02AtanPositive.hi) = N3.frac (1602803607427) 1099511627776 := root129_rup_cert (1602803607427 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G002082P02AtanValue.lo = N3.frac (1602803607425) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G002082P02AtanValue.hi = N3.frac (1602803607427) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1602803607425 : Int) * 1099511627776 = (1602803607425 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G002082P02AtanPositive.lo) = q11EdgeS003G002082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1602803607427 : Int) * 1099511627776 = (1602803607427 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G002082P02AtanPositive.hi) = q11EdgeS003G002082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G002082P02 : EV := ⟨⟨((-201691479889 : Rat) / 549755813888), ((-201691479887 : Rat) / 549755813888)⟩, ⟨((1406818490575 : Rat) / 2199023255552), ((703409245289 : Rat) / 1099511627776)⟩, ⟨((1602803607425 : Rat) / 1099511627776), ((1602803607427 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G002082P02AtU_exact : edge q11EdgeS003G002082P02U q11EdgeS003G002082Y = q11EdgeS003G002082P02 := by
  refine q11Edge082_exact q11EdgeS003G002082P02U q11EdgeS003G002082Y q11EdgeS003G002082P02LogArgument q11EdgeS003G002082P02AtanArgument q11EdgeS003G002082P02LogValue q11EdgeS003G002082P02AtanValue q11EdgeS003G002082P02
    q11EdgeS003G002082P02LogArgument_exact q11EdgeS003G002082P02AtanArgument_exact q11EdgeS003G002082P02LogValue_exact q11EdgeS003G002082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082P02U = N3.frac (9503131103404877645909) (5044400025523104205000) := rfl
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
  have hInt18 : (0 : Int) * 5044400025523104205000 ≤ (9503131103404877645909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9503131103404877645909 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G002082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1008880005104620841 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008880005104620840 rfl
  have hInt22 : (0 : Int) * 1008880005104620841 ≤ (215795353910000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 215795353910000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G002082P02LogValue.lo = N3.frac (1406818490575) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G002082P02LogValue.hi = N3.frac (703409245289) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1406818490575 : Int) * (2199023255552 : Int) = (1406818490575 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P02LogValue.lo) = N3.frac (1406818490575) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (703409245289 : Int) * (1099511627776 : Int) = (703409245289 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P02LogValue.hi) = N3.frac (703409245289) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G002082P02AtanValue.lo = N3.frac (1602803607425) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G002082P02AtanValue.hi = N3.frac (1602803607427) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1406818490575 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-792204764977 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P02LogValue.lo) - (1 : Rat)) = N3.frac (-792204764977) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11092752966432408500672040796160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9503131103404877645909 : Int) * (-792204764977 : Int) * (11092752966432408500672040796160000 : Int) = (-7528425742318479779952780370529093 : Int) * 5044400025523104205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G002082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P02LogValue.lo) - (1 : Rat))) = N3.frac (-7528425742318479779952780370529093) (11092752966432408500672040796160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1008880005104620841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8666213255025319141150031872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (215795353910000000 : Int) * (1602803607425 : Int) * (8666213255025319141150031872 : Int) = (2702168529003926396732421875 : Int) * 1008880005104620841 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G002082Y * q11EdgeS003G002082P02AtanValue.lo) = N3.frac (2702168529003926396732421875) (8666213255025319141150031872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11092752966432408500672040796160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8666213255025319141150031872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11092752966432408500672040796160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-7528425742318479779952780370529093 : Int) * 8666213255025319141150031872 + (2702168529003926396732421875 : Int) * 11092752966432408500672040796160000) * (11092752966432408500672040796160000 : Int) = (-4069650025193453992135280370529093 : Int) * 11092752966432408500672040796160000 * 8666213255025319141150031872 := rfl
  have hBridge57 : ((q11EdgeS003G002082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082P02AtanValue.lo)) = N3.frac (-4069650025193453992135280370529093) (11092752966432408500672040796160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((703409245289 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-396102382487 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P02LogValue.hi) - (1 : Rat)) = N3.frac (-396102382487) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5546376483216204250336020398080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (9503131103404877645909 : Int) * (-396102382487 : Int) * (5546376483216204250336020398080000 : Int) = (-3764212871144985193321282868795683 : Int) * 5044400025523104205000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G002082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P02LogValue.hi) - (1 : Rat))) = N3.frac (-3764212871144985193321282868795683) (5546376483216204250336020398080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1008880005104620841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8666213255025319141150031872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (215795353910000000 : Int) * (1602803607427 : Int) * (8666213255025319141150031872 : Int) = (2702168529007298199137265625 : Int) * 1008880005104620841 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G002082Y * q11EdgeS003G002082P02AtanValue.hi) = N3.frac (2702168529007298199137265625) (8666213255025319141150031872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5546376483216204250336020398080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8666213255025319141150031872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5546376483216204250336020398080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3764212871144985193321282868795683 : Int) * 8666213255025319141150031872 + (2702168529007298199137265625 : Int) * 5546376483216204250336020398080000) * (5546376483216204250336020398080000 : Int) = (-2034825012580314345873432868795683 : Int) * 5546376483216204250336020398080000 * 8666213255025319141150031872 := rfl
  have hBridge77 : ((q11EdgeS003G002082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082P02AtanValue.hi)) = N3.frac (-2034825012580314345873432868795683) (5546376483216204250336020398080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11092752966432408500672040796160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-403382959778 : Int) * 11092752966432408500672040796160000 ≤ (-4069650025193453992135280370529093 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6600414189827496248000914057592832 rfl
  have hInt80 : (-4069650025193453992135280370529093 : Int) * 1099511627776 < ((-403382959778 : Int)+1) * 11092752966432408500672040796160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4492338776604912252671126738567167 rfl
  have hBridge81 : (rdn ((q11EdgeS003G002082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082P02AtanValue.lo))) = N3.frac (-403382959778) 1099511627776 := root129_rdn_cert (-403382959778 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5546376483216204250336020398080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-403382959774 : Int)-1) * 5546376483216204250336020398080000 < (-2034825012580314345873432868795683 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4706977376416104429681275140308991 rfl
  have hInt84 : (-2034825012580314345873432868795683 : Int) * 1099511627776 ≤ (-403382959774 : Int) * 5546376483216204250336020398080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 839399106800099820654745257771008 rfl
  have hBridge85 : (rup ((q11EdgeS003G002082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082P02AtanValue.hi))) = N3.frac (-403382959774) 1099511627776 := root129_rup_cert (-403382959774 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G002082P02.g.lo = N3.frac (-201691479889) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-403382959778 : Int) * 549755813888 = (-201691479889 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G002082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082P02AtanValue.lo))) = q11EdgeS003G002082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G002082P02.g.hi = N3.frac (-201691479887) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-403382959774 : Int) * 549755813888 = (-201691479887 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G002082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082P02AtanValue.hi))) = q11EdgeS003G002082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G002082P02.l.lo = N3.frac (1406818490575) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1406818490575 : Int) * 2199023255552 = (1406818490575 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P02LogValue.lo) = q11EdgeS003G002082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G002082P02.l.hi = N3.frac (703409245289) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (703409245289 : Int) * 1099511627776 = (703409245289 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P02LogValue.hi) = q11EdgeS003G002082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G002082P02.a.lo = N3.frac (1602803607425) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1602803607425 : Int) * 1099511627776 = (1602803607425 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G002082P02AtanValue.lo = q11EdgeS003G002082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G002082P02.a.hi = N3.frac (1602803607427) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1602803607427 : Int) * 1099511627776 = (1602803607427 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G002082P02AtanValue.hi = q11EdgeS003G002082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G002082P02_exact : edge (q11EdgeS003G002082X - pinnedEdge 2) q11EdgeS003G002082Y = q11EdgeS003G002082P02 := by
  rw [q11EdgeS003G002082P02U_exact]
  exact q11EdgeS003G002082P02AtU_exact

end Li2Lean.P0.Q11Data
end
