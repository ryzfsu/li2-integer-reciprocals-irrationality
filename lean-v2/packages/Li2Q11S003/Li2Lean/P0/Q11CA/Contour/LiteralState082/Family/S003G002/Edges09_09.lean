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
def q11EdgeS003G002082F00U : Rat := ((14547531128927981850909 : Rat) / 5044400025523104205000)
def q11EdgeS003G002082F00LogArgument : Rat := ((212794852816357195916699115506320493504126281 : Rat) / 25445971617497494354832848259288682025000000)
def q11EdgeS003G002082F00AtanArgument : Rat := ((14547531128927981850909 : Rat) / 1078976769550000000000)
theorem q11EdgeS003G002082F00U_exact : q11EdgeS003G002082X + frequencyEdge 0 = q11EdgeS003G002082F00U := by
  have hBridge1 : q11EdgeS003G002082X = N3.frac (12025331116166429748409) (5044400025523104205000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12025331116166429748409 : Int) * 2 + (1 : Int) * 5044400025523104205000) * (5044400025523104205000 : Int) = (14547531128927981850909 : Int) * 5044400025523104205000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G002082X + frequencyEdge 0) = N3.frac (14547531128927981850909) (5044400025523104205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G002082F00U = N3.frac (14547531128927981850909) (5044400025523104205000) := rfl
  have hInt9 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14547531128927981850909 : Int) * 5044400025523104205000 = (14547531128927981850909 : Int) * 5044400025523104205000 := rfl
  have hBridge12 : (q11EdgeS003G002082X + frequencyEdge 0) = q11EdgeS003G002082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G002082F00LogArgument_exact : q11EdgeS003G002082F00U ^ 2 + q11EdgeS003G002082Y ^ 2 = q11EdgeS003G002082F00LogArgument := by
  have hBridge1 : q11EdgeS003G002082F00U = N3.frac (14547531128927981850909) (5044400025523104205000) := rfl
  have hInt2 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25445971617497494354832848259288682025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14547531128927981850909 : Int) * (14547531128927981850909 : Int) * (25445971617497494354832848259288682025000000 : Int) = (211630661947128642109496615506320493504126281 : Int) * 5044400025523104205000 * 5044400025523104205000 := rfl
  have hBridge6 : (q11EdgeS003G002082F00U * q11EdgeS003G002082F00U) = N3.frac (211630661947128642109496615506320493504126281) (25445971617497494354832848259288682025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082F00U ^ 2) = (q11EdgeS003G002082F00U * q11EdgeS003G002082F00U) := pow_two q11EdgeS003G002082F00U
  have hBridge8 : (q11EdgeS003G002082F00U ^ 2) = N3.frac (211630661947128642109496615506320493504126281) (25445971617497494354832848259288682025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((211630661947128642109496615506320493504126281 : Int) * 1017838864699899774193313930371547281 + (46567634769142152288100000000000000 : Int) * 25445971617497494354832848259288682025000000) * (25445971617497494354832848259288682025000000 : Int) = (212794852816357195916699115506320493504126281 : Int) * 25445971617497494354832848259288682025000000 * 1017838864699899774193313930371547281 := rfl
  have hBridge21 : ((q11EdgeS003G002082F00U ^ 2) + (q11EdgeS003G002082Y ^ 2)) = N3.frac (212794852816357195916699115506320493504126281) (25445971617497494354832848259288682025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G002082F00LogArgument = N3.frac (212794852816357195916699115506320493504126281) (25445971617497494354832848259288682025000000) := rfl
  have hInt23 : (25445971617497494354832848259288682025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25445971617497494354832848259288682025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (212794852816357195916699115506320493504126281 : Int) * 25445971617497494354832848259288682025000000 = (212794852816357195916699115506320493504126281 : Int) * 25445971617497494354832848259288682025000000 := rfl
  have hBridge26 : ((q11EdgeS003G002082F00U ^ 2) + (q11EdgeS003G002082Y ^ 2)) = q11EdgeS003G002082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G002082F00AtanArgument_exact : q11EdgeS003G002082F00U / q11EdgeS003G002082Y = q11EdgeS003G002082F00AtanArgument := by
  have hBridge1 : q11EdgeS003G002082F00U = N3.frac (14547531128927981850909) (5044400025523104205000) := rfl
  have hBridge2 : q11EdgeS003G002082Y = N3.frac (215795353910000000) (1008880005104620841) := rfl
  have hInt3 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1008880005104620841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1078976769550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (215795353910000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14547531128927981850909 : Int) * 1008880005104620841 * (1078976769550000000000 : Int) = (14547531128927981850909 : Int) * 5044400025523104205000 * (215795353910000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G002082F00U / q11EdgeS003G002082Y) = N3.frac (14547531128927981850909) (1078976769550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G002082F00AtanArgument = N3.frac (14547531128927981850909) (1078976769550000000000) := rfl
  have hInt10 : (1078976769550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1078976769550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14547531128927981850909 : Int) * 1078976769550000000000 = (14547531128927981850909 : Int) * 1078976769550000000000 := rfl
  have hBridge13 : (q11EdgeS003G002082F00U / q11EdgeS003G002082Y) = q11EdgeS003G002082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G002082F00LogK : Int := 3
def q11EdgeS003G002082F00LogDown : Rat := ((574674496909 : Rat) / 549755813888)
def q11EdgeS003G002082F00LogUp : Rat := ((1149348993819 : Rat) / 1099511627776)
def q11EdgeS003G002082F00LogY : Rat := ((24918683021 : Rat) / 1124430310797)
theorem q11EdgeS003G002082F00LogK_exact : logRed q11EdgeS003G002082F00LogArgument = q11EdgeS003G002082F00LogK := by
  have hBridge1 : q11EdgeS003G002082F00LogArgument = N3.frac (212794852816357195916699115506320493504126281) (25445971617497494354832848259288682025000000) := rfl
  have hInt2 : (25445971617497494354832848259288682025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-10651927599740123631775374065509909387879879 : Int) * 212794852816357195916699115506320493504126281 + (89077964868849865637835836662240885910834675 : Int) * 25445971617497494354832848259288682025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G002082F00LogArgument.num = (212794852816357195916699115506320493504126281 : Int) ∧ q11EdgeS003G002082F00LogArgument.den = (25445971617497494354832848259288682025000000 : Nat) := N3.canonical hInt2 (-10651927599740123631775374065509909387879879) (89077964868849865637835836662240885910834675) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 212794852816357195916699115506320493504126281 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (212794852816357195916699115506320493504126281 : Nat) < 2 ^ (147 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 212794852816357195916699115506320493504126281 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25445971617497494354832848259288682025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25445971617497494354832848259288682025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25445971617497494354832848259288682025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (25445971617497494354832848259288682025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (203567772939979954838662786074309456200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (212794852816357195916699115506320493504126281 : Int) * 1 * (203567772939979954838662786074309456200000000 : Int) = (212794852816357195916699115506320493504126281 : Int) * 25445971617497494354832848259288682025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS003G002082F00LogArgument / pow2z (3 : Int)) = N3.frac (212794852816357195916699115506320493504126281) (203567772939979954838662786074309456200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (203567772939979954838662786074309456200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203567772939979954838662786074309456199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (212794852816357195916699115506320493504126281 : Int) * 3 ≤ (4 : Int) * 203567772939979954838662786074309456200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 175886533310848231604553797778276344287621157 rfl
  have hBridge42 : (q11EdgeS003G002082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (203567772939979954838662786074309456200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203567772939979954838662786074309456199999999 rfl
  have hInt45 : (2 : Int) * 203567772939979954838662786074309456200000000 ≤ (212794852816357195916699115506320493504126281 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 231249012569111678072771774370342568112378843 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G002082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 144 = 3 := rfl
  have he : (Nat.log2 q11EdgeS003G002082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G002082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 212794852816357195916699115506320493504126281 : Int) - (Nat.log2 25445971617497494354832848259288682025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G002082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS003G002082F00LogDown_exact : rdn (q11EdgeS003G002082F00LogArgument / pow2z q11EdgeS003G002082F00LogK) = q11EdgeS003G002082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G002082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G002082F00LogK]
  have hBridge8 : pow2z q11EdgeS003G002082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082F00LogArgument = N3.frac (212794852816357195916699115506320493504126281) (25445971617497494354832848259288682025000000) := rfl
  have hInt10 : (25445971617497494354832848259288682025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (203567772939979954838662786074309456200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (212794852816357195916699115506320493504126281 : Int) * 1 * (203567772939979954838662786074309456200000000 : Int) = (212794852816357195916699115506320493504126281 : Int) * 25445971617497494354832848259288682025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082F00LogArgument / pow2z q11EdgeS003G002082F00LogK) = N3.frac (212794852816357195916699115506320493504126281) (203567772939979954838662786074309456200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (203567772939979954838662786074309456200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1149348993818 : Int) * 203567772939979954838662786074309456200000000 ≤ (212794852816357195916699115506320493504126281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 130189682114631292065732566436779623371181056 rfl
  have hInt18 : (212794852816357195916699115506320493504126281 : Int) * 1099511627776 < ((1149348993818 : Int)+1) * 203567772939979954838662786074309456200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73378090825348662772930219637529832828818943 rfl
  have hBridge19 : (rdn (q11EdgeS003G002082F00LogArgument / pow2z q11EdgeS003G002082F00LogK)) = N3.frac (1149348993818) 1099511627776 := root129_rdn_cert (1149348993818 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G002082F00LogDown = N3.frac (574674496909) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1149348993818 : Int) * 549755813888 = (574674496909 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G002082F00LogArgument / pow2z q11EdgeS003G002082F00LogK)) = q11EdgeS003G002082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G002082F00LogUp_exact : rup (q11EdgeS003G002082F00LogArgument / pow2z q11EdgeS003G002082F00LogK) = q11EdgeS003G002082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G002082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G002082F00LogK]
  have hBridge8 : pow2z q11EdgeS003G002082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082F00LogArgument = N3.frac (212794852816357195916699115506320493504126281) (25445971617497494354832848259288682025000000) := rfl
  have hInt10 : (25445971617497494354832848259288682025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (203567772939979954838662786074309456200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (212794852816357195916699115506320493504126281 : Int) * 1 * (203567772939979954838662786074309456200000000 : Int) = (212794852816357195916699115506320493504126281 : Int) * 25445971617497494354832848259288682025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082F00LogArgument / pow2z q11EdgeS003G002082F00LogK) = N3.frac (212794852816357195916699115506320493504126281) (203567772939979954838662786074309456200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (203567772939979954838662786074309456200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1149348993819 : Int)-1) * 203567772939979954838662786074309456200000000 < (212794852816357195916699115506320493504126281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 130189682114631292065732566436779623371181055 rfl
  have hInt18 : (212794852816357195916699115506320493504126281 : Int) * 1099511627776 ≤ (1149348993819 : Int) * 203567772939979954838662786074309456200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73378090825348662772930219637529832828818944 rfl
  have hBridge19 : (rup (q11EdgeS003G002082F00LogArgument / pow2z q11EdgeS003G002082F00LogK)) = N3.frac (1149348993819) 1099511627776 := root129_rup_cert (1149348993819 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G002082F00LogUp = N3.frac (1149348993819) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1149348993819 : Int) * 1099511627776 = (1149348993819 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G002082F00LogArgument / pow2z q11EdgeS003G002082F00LogK)) = q11EdgeS003G002082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G002082F00LogY_exact : logCoordinate q11EdgeS003G002082F00LogDown = q11EdgeS003G002082F00LogY := by
  have hBridge1 : q11EdgeS003G002082F00LogDown = N3.frac (574674496909) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((574674496909 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (24918683021 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G002082F00LogDown - (1 : Rat)) = N3.frac (24918683021) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((574674496909 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1124430310797 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G002082F00LogDown + (1 : Rat)) = N3.frac (1124430310797) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1124430310797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1124430310797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24918683021 : Int) * 549755813888 * (1124430310797 : Int) = (24918683021 : Int) * 549755813888 * (1124430310797 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G002082F00LogDown - (1 : Rat)) / (q11EdgeS003G002082F00LogDown + (1 : Rat))) = N3.frac (24918683021) (1124430310797) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G002082F00LogDown = ((q11EdgeS003G002082F00LogDown - (1 : Rat)) / (q11EdgeS003G002082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G002082F00LogDown = N3.frac (24918683021) (1124430310797) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G002082F00LogY = N3.frac (24918683021) (1124430310797) := rfl
  have hInt23 : (1124430310797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1124430310797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24918683021 : Int) * 1124430310797 = (24918683021 : Int) * 1124430310797 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G002082F00LogDown = q11EdgeS003G002082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G002082F00LogH0 : Rat := ((414701903010998267881354485978952323450517695604035666838425918781804509405277098604931238271851328654936490219926069081636 : Rat) / 414634005048096039943163362687111123258686920863804280655426920181682428521393789289206316338063069031344751600431502197955)
def q11EdgeS003G002082F00LogH1 : Rat := ((109346924687946556242994659614788592573228495146878586694952202602613108521150915097127316378875641 : Rat) / 327944104770755779257529590606854624688284423926994389946827122128211068736035447137112648580985995)
def q11EdgeS003G002082F00LogH2 : Rat := ((51893996317692397622585463014108472984291706844341516963720877525780751136 : Rat) / 259378957211715770322451923615293794241813018348440317301332487754038305555)
def q11EdgeS003G002082F00LogH3 : Rat := ((5863643174784764963886977303766158498681181313805 : Rat) / 41029823354358712945035384689000471128897225504479)
def q11EdgeS003G002082F00LogH4 : Rat := ((515309897374108437989084 : Rat) / 4635926254076472720842433)
def q11EdgeS003G002082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G002082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G002082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G002082F00LogP1 : Rat := ((620940763501073686441 : Rat) / 1264343523839038014775209)
def q11EdgeS003G002082F00LogP2 : Rat := ((385567431777296323606869428209573587246481 : Rat) / 1598564546273716088767612390480537836190800993681)
def q11EdgeS003G002082F00LogP3 : Rat := ((239414535468942519669783052191556905193789816895261777174664121 : Rat) / 2021134731519863145369755248950341253832309233883950524425967437044454329)
def q11EdgeS003G002082F00LogP4 : Rat := ((148662244447340054841880173467163514825278634345255542055007127437094383655446883361 : Rat) / 2555408608603291786422308498235230841726891615015540700884367185414631704436639847821657001929761)
def q11EdgeS003G002082F00LogP5 : Rat := ((92310447570914585833800683243612878216150505735178103039985982496915751237462676008042891457960414208201 : Rat) / 3230914325050099012544130098860606155262495487250422966146183793623499443023847708747062205231660278166322739743622095049)
def q11EdgeS003G002082F00LogP6 : Rat := ((57319319793809535796846012736889519571064216109306285175353720466886636798803145609610277809126979410721423719713589164702641 : Rat) / 4084985602955869278217686031159907283181017735277052855578816820986636642425373213968653260375405846698102467493252402249457954177345733366840241)
theorem q11EdgeS003G002082F00LogH6_exact : hsum (q11EdgeS003G002082F00LogY ^ 2) 6 0 = q11EdgeS003G002082F00LogH6 := by
  have hBridge1 : q11EdgeS003G002082F00LogY = N3.frac (24918683021) (1124430310797) := rfl
  have hInt2 : (1124430310797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1124430310797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1264343523839038014775209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24918683021 : Int) * (24918683021 : Int) * (1264343523839038014775209 : Int) = (620940763501073686441 : Int) * 1124430310797 * 1124430310797 := rfl
  have hBridge6 : (q11EdgeS003G002082F00LogY * q11EdgeS003G002082F00LogY) = N3.frac (620940763501073686441) (1264343523839038014775209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082F00LogY ^ 2) = (q11EdgeS003G002082F00LogY * q11EdgeS003G002082F00LogY) := pow_two q11EdgeS003G002082F00LogY
  have hBridge8 : (q11EdgeS003G002082F00LogY ^ 2) = N3.frac (620940763501073686441) (1264343523839038014775209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G002082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G002082F00LogH5_exact : hsum (q11EdgeS003G002082F00LogY ^ 2) 5 1 = q11EdgeS003G002082F00LogH5 := by
  have hBridge1 : q11EdgeS003G002082F00LogY = N3.frac (24918683021) (1124430310797) := rfl
  have hInt2 : (1124430310797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1124430310797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1264343523839038014775209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24918683021 : Int) * (24918683021 : Int) * (1264343523839038014775209 : Int) = (620940763501073686441 : Int) * 1124430310797 * 1124430310797 := rfl
  have hBridge6 : (q11EdgeS003G002082F00LogY * q11EdgeS003G002082F00LogY) = N3.frac (620940763501073686441) (1264343523839038014775209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082F00LogY ^ 2) = (q11EdgeS003G002082F00LogY * q11EdgeS003G002082F00LogY) := pow_two q11EdgeS003G002082F00LogY
  have hBridge8 : (q11EdgeS003G002082F00LogY ^ 2) = N3.frac (620940763501073686441) (1264343523839038014775209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1264343523839038014775209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (620940763501073686441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1264343523839038014775209 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G002082F00LogY ^ 2) * q11EdgeS003G002082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G002082F00LogY ^ 2) * q11EdgeS003G002082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G002082F00LogY ^ 2) * q11EdgeS003G002082F00LogH6)) = q11EdgeS003G002082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082F00LogY ^ 2) 5 0 q11EdgeS003G002082F00LogH6 q11EdgeS003G002082F00LogH5 q11EdgeS003G002082F00LogH6_exact hBridge32
theorem q11EdgeS003G002082F00LogH4_exact : hsum (q11EdgeS003G002082F00LogY ^ 2) 4 2 = q11EdgeS003G002082F00LogH4 := by
  have hBridge1 : q11EdgeS003G002082F00LogY = N3.frac (24918683021) (1124430310797) := rfl
  have hInt2 : (1124430310797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1124430310797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1264343523839038014775209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24918683021 : Int) * (24918683021 : Int) * (1264343523839038014775209 : Int) = (620940763501073686441 : Int) * 1124430310797 * 1124430310797 := rfl
  have hBridge6 : (q11EdgeS003G002082F00LogY * q11EdgeS003G002082F00LogY) = N3.frac (620940763501073686441) (1264343523839038014775209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082F00LogY ^ 2) = (q11EdgeS003G002082F00LogY * q11EdgeS003G002082F00LogY) := pow_two q11EdgeS003G002082F00LogY
  have hBridge8 : (q11EdgeS003G002082F00LogY ^ 2) = N3.frac (620940763501073686441) (1264343523839038014775209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082F00LogH4 = N3.frac (515309897374108437989084) (4635926254076472720842433) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1264343523839038014775209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13907778762229418162527299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (620940763501073686441 : Int) * (1 : Int) * (13907778762229418162527299 : Int) = (620940763501073686441 : Int) * 1264343523839038014775209 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G002082F00LogY ^ 2) * q11EdgeS003G002082F00LogH5) = N3.frac (620940763501073686441) (13907778762229418162527299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13907778762229418162527299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4635926254076472720842433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13907778762229418162527299 + (620940763501073686441 : Int) * 9) * (4635926254076472720842433 : Int) = (515309897374108437989084 : Int) * 9 * 13907778762229418162527299 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G002082F00LogY ^ 2) * q11EdgeS003G002082F00LogH5)) = N3.frac (515309897374108437989084) (4635926254076472720842433) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4635926254076472720842433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4635926254076472720842433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (515309897374108437989084 : Int) * 4635926254076472720842433 = (515309897374108437989084 : Int) * 4635926254076472720842433 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G002082F00LogY ^ 2) * q11EdgeS003G002082F00LogH5)) = q11EdgeS003G002082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082F00LogY ^ 2) 4 1 q11EdgeS003G002082F00LogH5 q11EdgeS003G002082F00LogH4 q11EdgeS003G002082F00LogH5_exact hBridge32
theorem q11EdgeS003G002082F00LogH3_exact : hsum (q11EdgeS003G002082F00LogY ^ 2) 3 3 = q11EdgeS003G002082F00LogH3 := by
  have hBridge1 : q11EdgeS003G002082F00LogY = N3.frac (24918683021) (1124430310797) := rfl
  have hInt2 : (1124430310797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1124430310797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1264343523839038014775209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24918683021 : Int) * (24918683021 : Int) * (1264343523839038014775209 : Int) = (620940763501073686441 : Int) * 1124430310797 * 1124430310797 := rfl
  have hBridge6 : (q11EdgeS003G002082F00LogY * q11EdgeS003G002082F00LogY) = N3.frac (620940763501073686441) (1264343523839038014775209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082F00LogY ^ 2) = (q11EdgeS003G002082F00LogY * q11EdgeS003G002082F00LogY) := pow_two q11EdgeS003G002082F00LogY
  have hBridge8 : (q11EdgeS003G002082F00LogY ^ 2) = N3.frac (620940763501073686441) (1264343523839038014775209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082F00LogH3 = N3.frac (5863643174784764963886977303766158498681181313805) (41029823354358712945035384689000471128897225504479) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082F00LogH4 = N3.frac (515309897374108437989084) (4635926254076472720842433) := rfl
  have hInt19 : (1264343523839038014775209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4635926254076472720842433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5861403336336958992147912098428638732699603643497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (620940763501073686441 : Int) * (515309897374108437989084 : Int) * (5861403336336958992147912098428638732699603643497 : Int) = (319976921115138819866457905359966568796810044 : Int) * 1264343523839038014775209 * 4635926254076472720842433 := rfl
  have hBridge23 : ((q11EdgeS003G002082F00LogY ^ 2) * q11EdgeS003G002082F00LogH4) = N3.frac (319976921115138819866457905359966568796810044) (5861403336336958992147912098428638732699603643497) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5861403336336958992147912098428638732699603643497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (41029823354358712945035384689000471128897225504479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5861403336336958992147912098428638732699603643497 + (319976921115138819866457905359966568796810044 : Int) * 7) * (41029823354358712945035384689000471128897225504479 : Int) = (5863643174784764963886977303766158498681181313805 : Int) * 7 * 5861403336336958992147912098428638732699603643497 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G002082F00LogY ^ 2) * q11EdgeS003G002082F00LogH4)) = N3.frac (5863643174784764963886977303766158498681181313805) (41029823354358712945035384689000471128897225504479) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (41029823354358712945035384689000471128897225504479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (41029823354358712945035384689000471128897225504479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5863643174784764963886977303766158498681181313805 : Int) * 41029823354358712945035384689000471128897225504479 = (5863643174784764963886977303766158498681181313805 : Int) * 41029823354358712945035384689000471128897225504479 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G002082F00LogY ^ 2) * q11EdgeS003G002082F00LogH4)) = q11EdgeS003G002082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082F00LogY ^ 2) 3 2 q11EdgeS003G002082F00LogH4 q11EdgeS003G002082F00LogH3 q11EdgeS003G002082F00LogH4_exact hBridge32
theorem q11EdgeS003G002082F00LogH2_exact : hsum (q11EdgeS003G002082F00LogY ^ 2) 2 4 = q11EdgeS003G002082F00LogH2 := by
  have hBridge1 : q11EdgeS003G002082F00LogY = N3.frac (24918683021) (1124430310797) := rfl
  have hInt2 : (1124430310797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1124430310797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1264343523839038014775209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24918683021 : Int) * (24918683021 : Int) * (1264343523839038014775209 : Int) = (620940763501073686441 : Int) * 1124430310797 * 1124430310797 := rfl
  have hBridge6 : (q11EdgeS003G002082F00LogY * q11EdgeS003G002082F00LogY) = N3.frac (620940763501073686441) (1264343523839038014775209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082F00LogY ^ 2) = (q11EdgeS003G002082F00LogY * q11EdgeS003G002082F00LogY) := pow_two q11EdgeS003G002082F00LogY
  have hBridge8 : (q11EdgeS003G002082F00LogY ^ 2) = N3.frac (620940763501073686441) (1264343523839038014775209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082F00LogH2 = N3.frac (51893996317692397622585463014108472984291706844341516963720877525780751136) (259378957211715770322451923615293794241813018348440317301332487754038305555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082F00LogH3 = N3.frac (5863643174784764963886977303766158498681181313805) (41029823354358712945035384689000471128897225504479) := rfl
  have hInt19 : (1264343523839038014775209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (41029823354358712945035384689000471128897225504479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (51875791442343154064490384723058758848362603669688063460266497550807661111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (620940763501073686441 : Int) * (5863643174784764963886977303766158498681181313805 : Int) * (51875791442343154064490384723058758848362603669688063460266497550807661111 : Int) = (3640975069848711619015658209942827185820634930690700690875994994618005 : Int) * 1264343523839038014775209 * 41029823354358712945035384689000471128897225504479 := rfl
  have hBridge23 : ((q11EdgeS003G002082F00LogY ^ 2) * q11EdgeS003G002082F00LogH3) = N3.frac (3640975069848711619015658209942827185820634930690700690875994994618005) (51875791442343154064490384723058758848362603669688063460266497550807661111) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (51875791442343154064490384723058758848362603669688063460266497550807661111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (259378957211715770322451923615293794241813018348440317301332487754038305555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 51875791442343154064490384723058758848362603669688063460266497550807661111 + (3640975069848711619015658209942827185820634930690700690875994994618005 : Int) * 5) * (259378957211715770322451923615293794241813018348440317301332487754038305555 : Int) = (51893996317692397622585463014108472984291706844341516963720877525780751136 : Int) * 5 * 51875791442343154064490384723058758848362603669688063460266497550807661111 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G002082F00LogY ^ 2) * q11EdgeS003G002082F00LogH3)) = N3.frac (51893996317692397622585463014108472984291706844341516963720877525780751136) (259378957211715770322451923615293794241813018348440317301332487754038305555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (259378957211715770322451923615293794241813018348440317301332487754038305555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (259378957211715770322451923615293794241813018348440317301332487754038305555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (51893996317692397622585463014108472984291706844341516963720877525780751136 : Int) * 259378957211715770322451923615293794241813018348440317301332487754038305555 = (51893996317692397622585463014108472984291706844341516963720877525780751136 : Int) * 259378957211715770322451923615293794241813018348440317301332487754038305555 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G002082F00LogY ^ 2) * q11EdgeS003G002082F00LogH3)) = q11EdgeS003G002082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082F00LogY ^ 2) 2 3 q11EdgeS003G002082F00LogH3 q11EdgeS003G002082F00LogH2 q11EdgeS003G002082F00LogH3_exact hBridge32
theorem q11EdgeS003G002082F00LogH1_exact : hsum (q11EdgeS003G002082F00LogY ^ 2) 1 5 = q11EdgeS003G002082F00LogH1 := by
  have hBridge1 : q11EdgeS003G002082F00LogY = N3.frac (24918683021) (1124430310797) := rfl
  have hInt2 : (1124430310797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1124430310797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1264343523839038014775209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24918683021 : Int) * (24918683021 : Int) * (1264343523839038014775209 : Int) = (620940763501073686441 : Int) * 1124430310797 * 1124430310797 := rfl
  have hBridge6 : (q11EdgeS003G002082F00LogY * q11EdgeS003G002082F00LogY) = N3.frac (620940763501073686441) (1264343523839038014775209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082F00LogY ^ 2) = (q11EdgeS003G002082F00LogY * q11EdgeS003G002082F00LogY) := pow_two q11EdgeS003G002082F00LogY
  have hBridge8 : (q11EdgeS003G002082F00LogY ^ 2) = N3.frac (620940763501073686441) (1264343523839038014775209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082F00LogH1 = N3.frac (109346924687946556242994659614788592573228495146878586694952202602613108521150915097127316378875641) (327944104770755779257529590606854624688284423926994389946827122128211068736035447137112648580985995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082F00LogH2 = N3.frac (51893996317692397622585463014108472984291706844341516963720877525780751136) (259378957211715770322451923615293794241813018348440317301332487754038305555) := rfl
  have hInt19 : (1264343523839038014775209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (259378957211715770322451923615293794241813018348440317301332487754038305555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (327944104770755779257529590606854624688284423926994389946827122128211068736035447137112648580985995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (620940763501073686441 : Int) * (51893996317692397622585463014108472984291706844341516963720877525780751136 : Int) * (327944104770755779257529590606854624688284423926994389946827122128211068736035447137112648580985995 : Int) = (32223097694629823818129412503717677133687171213790046009828559876085609139099384756433518546976 : Int) * 1264343523839038014775209 * 259378957211715770322451923615293794241813018348440317301332487754038305555 := rfl
  have hBridge23 : ((q11EdgeS003G002082F00LogY ^ 2) * q11EdgeS003G002082F00LogH2) = N3.frac (32223097694629823818129412503717677133687171213790046009828559876085609139099384756433518546976) (327944104770755779257529590606854624688284423926994389946827122128211068736035447137112648580985995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (327944104770755779257529590606854624688284423926994389946827122128211068736035447137112648580985995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (327944104770755779257529590606854624688284423926994389946827122128211068736035447137112648580985995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 327944104770755779257529590606854624688284423926994389946827122128211068736035447137112648580985995 + (32223097694629823818129412503717677133687171213790046009828559876085609139099384756433518546976 : Int) * 3) * (327944104770755779257529590606854624688284423926994389946827122128211068736035447137112648580985995 : Int) = (109346924687946556242994659614788592573228495146878586694952202602613108521150915097127316378875641 : Int) * 3 * 327944104770755779257529590606854624688284423926994389946827122128211068736035447137112648580985995 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G002082F00LogY ^ 2) * q11EdgeS003G002082F00LogH2)) = N3.frac (109346924687946556242994659614788592573228495146878586694952202602613108521150915097127316378875641) (327944104770755779257529590606854624688284423926994389946827122128211068736035447137112648580985995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (327944104770755779257529590606854624688284423926994389946827122128211068736035447137112648580985995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (327944104770755779257529590606854624688284423926994389946827122128211068736035447137112648580985995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (109346924687946556242994659614788592573228495146878586694952202602613108521150915097127316378875641 : Int) * 327944104770755779257529590606854624688284423926994389946827122128211068736035447137112648580985995 = (109346924687946556242994659614788592573228495146878586694952202602613108521150915097127316378875641 : Int) * 327944104770755779257529590606854624688284423926994389946827122128211068736035447137112648580985995 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G002082F00LogY ^ 2) * q11EdgeS003G002082F00LogH2)) = q11EdgeS003G002082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082F00LogY ^ 2) 1 4 q11EdgeS003G002082F00LogH2 q11EdgeS003G002082F00LogH1 q11EdgeS003G002082F00LogH2_exact hBridge32
theorem q11EdgeS003G002082F00LogH0_exact : hsum (q11EdgeS003G002082F00LogY ^ 2) 0 6 = q11EdgeS003G002082F00LogH0 := by
  have hBridge1 : q11EdgeS003G002082F00LogY = N3.frac (24918683021) (1124430310797) := rfl
  have hInt2 : (1124430310797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1124430310797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1264343523839038014775209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24918683021 : Int) * (24918683021 : Int) * (1264343523839038014775209 : Int) = (620940763501073686441 : Int) * 1124430310797 * 1124430310797 := rfl
  have hBridge6 : (q11EdgeS003G002082F00LogY * q11EdgeS003G002082F00LogY) = N3.frac (620940763501073686441) (1264343523839038014775209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082F00LogY ^ 2) = (q11EdgeS003G002082F00LogY * q11EdgeS003G002082F00LogY) := pow_two q11EdgeS003G002082F00LogY
  have hBridge8 : (q11EdgeS003G002082F00LogY ^ 2) = N3.frac (620940763501073686441) (1264343523839038014775209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082F00LogH0 = N3.frac (414701903010998267881354485978952323450517695604035666838425918781804509405277098604931238271851328654936490219926069081636) (414634005048096039943163362687111123258686920863804280655426920181682428521393789289206316338063069031344751600431502197955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082F00LogH1 = N3.frac (109346924687946556242994659614788592573228495146878586694952202602613108521150915097127316378875641) (327944104770755779257529590606854624688284423926994389946827122128211068736035447137112648580985995) := rfl
  have hInt19 : (1264343523839038014775209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (327944104770755779257529590606854624688284423926994389946827122128211068736035447137112648580985995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (414634005048096039943163362687111123258686920863804280655426920181682428521393789289206316338063069031344751600431502197955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (620940763501073686441 : Int) * (109346924687946556242994659614788592573228495146878586694952202602613108521150915097127316378875641 : Int) * (414634005048096039943163362687111123258686920863804280655426920181682428521393789289206316338063069031344751600431502197955 : Int) = (67897962902227938191123291841200191830774740231386182998998600122080883883309315724921933788259623591738619494566883681 : Int) * 1264343523839038014775209 * 327944104770755779257529590606854624688284423926994389946827122128211068736035447137112648580985995 := rfl
  have hBridge23 : ((q11EdgeS003G002082F00LogY ^ 2) * q11EdgeS003G002082F00LogH1) = N3.frac (67897962902227938191123291841200191830774740231386182998998600122080883883309315724921933788259623591738619494566883681) (414634005048096039943163362687111123258686920863804280655426920181682428521393789289206316338063069031344751600431502197955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (414634005048096039943163362687111123258686920863804280655426920181682428521393789289206316338063069031344751600431502197955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (414634005048096039943163362687111123258686920863804280655426920181682428521393789289206316338063069031344751600431502197955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 414634005048096039943163362687111123258686920863804280655426920181682428521393789289206316338063069031344751600431502197955 + (67897962902227938191123291841200191830774740231386182998998600122080883883309315724921933788259623591738619494566883681 : Int) * 1) * (414634005048096039943163362687111123258686920863804280655426920181682428521393789289206316338063069031344751600431502197955 : Int) = (414701903010998267881354485978952323450517695604035666838425918781804509405277098604931238271851328654936490219926069081636 : Int) * 1 * 414634005048096039943163362687111123258686920863804280655426920181682428521393789289206316338063069031344751600431502197955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G002082F00LogY ^ 2) * q11EdgeS003G002082F00LogH1)) = N3.frac (414701903010998267881354485978952323450517695604035666838425918781804509405277098604931238271851328654936490219926069081636) (414634005048096039943163362687111123258686920863804280655426920181682428521393789289206316338063069031344751600431502197955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (414634005048096039943163362687111123258686920863804280655426920181682428521393789289206316338063069031344751600431502197955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (414634005048096039943163362687111123258686920863804280655426920181682428521393789289206316338063069031344751600431502197955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (414701903010998267881354485978952323450517695604035666838425918781804509405277098604931238271851328654936490219926069081636 : Int) * 414634005048096039943163362687111123258686920863804280655426920181682428521393789289206316338063069031344751600431502197955 = (414701903010998267881354485978952323450517695604035666838425918781804509405277098604931238271851328654936490219926069081636 : Int) * 414634005048096039943163362687111123258686920863804280655426920181682428521393789289206316338063069031344751600431502197955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G002082F00LogY ^ 2) * q11EdgeS003G002082F00LogH1)) = q11EdgeS003G002082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082F00LogY ^ 2) 0 5 q11EdgeS003G002082F00LogH1 q11EdgeS003G002082F00LogH0 q11EdgeS003G002082F00LogH1_exact hBridge32
theorem q11EdgeS003G002082F00LogP0_exact : (q11EdgeS003G002082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G002082F00LogP0 := by
  have hBridge1 : q11EdgeS003G002082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G002082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G002082F00LogP1_exact : (q11EdgeS003G002082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G002082F00LogP1 := by
  have hBridge1 : q11EdgeS003G002082F00LogP1 = N3.frac (620940763501073686441) (1264343523839038014775209) := rfl
  have hBridge2 : q11EdgeS003G002082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G002082F00LogY = N3.frac (24918683021) (1124430310797) := rfl
  have hInt4 : (1124430310797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1124430310797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1264343523839038014775209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24918683021 : Int) * (24918683021 : Int) * (1264343523839038014775209 : Int) = (620940763501073686441 : Int) * 1124430310797 * 1124430310797 := rfl
  have hBridge8 : (q11EdgeS003G002082F00LogY * q11EdgeS003G002082F00LogY) = N3.frac (620940763501073686441) (1264343523839038014775209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082F00LogY ^ 2) = (q11EdgeS003G002082F00LogY * q11EdgeS003G002082F00LogY) := pow_two q11EdgeS003G002082F00LogY
  have hBridge10 : (q11EdgeS003G002082F00LogY ^ 2) = N3.frac (620940763501073686441) (1264343523839038014775209) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1264343523839038014775209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1264343523839038014775209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (620940763501073686441 : Int) * (1264343523839038014775209 : Int) = (620940763501073686441 : Int) * 1 * 1264343523839038014775209 := rfl
  have hBridge15 : (q11EdgeS003G002082F00LogP0 * (q11EdgeS003G002082F00LogY ^ 2)) = N3.frac (620940763501073686441) (1264343523839038014775209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1264343523839038014775209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1264343523839038014775209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (620940763501073686441 : Int) * 1264343523839038014775209 = (620940763501073686441 : Int) * 1264343523839038014775209 := rfl
  have hBridge19 : (q11EdgeS003G002082F00LogP0 * (q11EdgeS003G002082F00LogY ^ 2)) = q11EdgeS003G002082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082F00LogY ^ 2) 0 q11EdgeS003G002082F00LogP0 q11EdgeS003G002082F00LogP1 q11EdgeS003G002082F00LogP0_exact hBridge19
theorem q11EdgeS003G002082F00LogP2_exact : (q11EdgeS003G002082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G002082F00LogP2 := by
  have hBridge1 : q11EdgeS003G002082F00LogP2 = N3.frac (385567431777296323606869428209573587246481) (1598564546273716088767612390480537836190800993681) := rfl
  have hBridge2 : q11EdgeS003G002082F00LogP1 = N3.frac (620940763501073686441) (1264343523839038014775209) := rfl
  have hBridge3 : q11EdgeS003G002082F00LogY = N3.frac (24918683021) (1124430310797) := rfl
  have hInt4 : (1124430310797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1124430310797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1264343523839038014775209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24918683021 : Int) * (24918683021 : Int) * (1264343523839038014775209 : Int) = (620940763501073686441 : Int) * 1124430310797 * 1124430310797 := rfl
  have hBridge8 : (q11EdgeS003G002082F00LogY * q11EdgeS003G002082F00LogY) = N3.frac (620940763501073686441) (1264343523839038014775209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082F00LogY ^ 2) = (q11EdgeS003G002082F00LogY * q11EdgeS003G002082F00LogY) := pow_two q11EdgeS003G002082F00LogY
  have hBridge10 : (q11EdgeS003G002082F00LogY ^ 2) = N3.frac (620940763501073686441) (1264343523839038014775209) := hBridge9.trans hBridge8
  have hInt11 : (1264343523839038014775209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1264343523839038014775209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1598564546273716088767612390480537836190800993681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (620940763501073686441 : Int) * (620940763501073686441 : Int) * (1598564546273716088767612390480537836190800993681 : Int) = (385567431777296323606869428209573587246481 : Int) * 1264343523839038014775209 * 1264343523839038014775209 := rfl
  have hBridge15 : (q11EdgeS003G002082F00LogP1 * (q11EdgeS003G002082F00LogY ^ 2)) = N3.frac (385567431777296323606869428209573587246481) (1598564546273716088767612390480537836190800993681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1598564546273716088767612390480537836190800993681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1598564546273716088767612390480537836190800993681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (385567431777296323606869428209573587246481 : Int) * 1598564546273716088767612390480537836190800993681 = (385567431777296323606869428209573587246481 : Int) * 1598564546273716088767612390480537836190800993681 := rfl
  have hBridge19 : (q11EdgeS003G002082F00LogP1 * (q11EdgeS003G002082F00LogY ^ 2)) = q11EdgeS003G002082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082F00LogY ^ 2) 1 q11EdgeS003G002082F00LogP1 q11EdgeS003G002082F00LogP2 q11EdgeS003G002082F00LogP1_exact hBridge19
theorem q11EdgeS003G002082F00LogP3_exact : (q11EdgeS003G002082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G002082F00LogP3 := by
  have hBridge1 : q11EdgeS003G002082F00LogP3 = N3.frac (239414535468942519669783052191556905193789816895261777174664121) (2021134731519863145369755248950341253832309233883950524425967437044454329) := rfl
  have hBridge2 : q11EdgeS003G002082F00LogP2 = N3.frac (385567431777296323606869428209573587246481) (1598564546273716088767612390480537836190800993681) := rfl
  have hBridge3 : q11EdgeS003G002082F00LogY = N3.frac (24918683021) (1124430310797) := rfl
  have hInt4 : (1124430310797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1124430310797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1264343523839038014775209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24918683021 : Int) * (24918683021 : Int) * (1264343523839038014775209 : Int) = (620940763501073686441 : Int) * 1124430310797 * 1124430310797 := rfl
  have hBridge8 : (q11EdgeS003G002082F00LogY * q11EdgeS003G002082F00LogY) = N3.frac (620940763501073686441) (1264343523839038014775209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082F00LogY ^ 2) = (q11EdgeS003G002082F00LogY * q11EdgeS003G002082F00LogY) := pow_two q11EdgeS003G002082F00LogY
  have hBridge10 : (q11EdgeS003G002082F00LogY ^ 2) = N3.frac (620940763501073686441) (1264343523839038014775209) := hBridge9.trans hBridge8
  have hInt11 : (1598564546273716088767612390480537836190800993681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1264343523839038014775209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2021134731519863145369755248950341253832309233883950524425967437044454329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (385567431777296323606869428209573587246481 : Int) * (620940763501073686441 : Int) * (2021134731519863145369755248950341253832309233883950524425967437044454329 : Int) = (239414535468942519669783052191556905193789816895261777174664121 : Int) * 1598564546273716088767612390480537836190800993681 * 1264343523839038014775209 := rfl
  have hBridge15 : (q11EdgeS003G002082F00LogP2 * (q11EdgeS003G002082F00LogY ^ 2)) = N3.frac (239414535468942519669783052191556905193789816895261777174664121) (2021134731519863145369755248950341253832309233883950524425967437044454329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2021134731519863145369755248950341253832309233883950524425967437044454329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2021134731519863145369755248950341253832309233883950524425967437044454329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (239414535468942519669783052191556905193789816895261777174664121 : Int) * 2021134731519863145369755248950341253832309233883950524425967437044454329 = (239414535468942519669783052191556905193789816895261777174664121 : Int) * 2021134731519863145369755248950341253832309233883950524425967437044454329 := rfl
  have hBridge19 : (q11EdgeS003G002082F00LogP2 * (q11EdgeS003G002082F00LogY ^ 2)) = q11EdgeS003G002082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082F00LogY ^ 2) 2 q11EdgeS003G002082F00LogP2 q11EdgeS003G002082F00LogP3 q11EdgeS003G002082F00LogP2_exact hBridge19
theorem q11EdgeS003G002082F00LogP4_exact : (q11EdgeS003G002082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G002082F00LogP4 := by
  have hBridge1 : q11EdgeS003G002082F00LogP4 = N3.frac (148662244447340054841880173467163514825278634345255542055007127437094383655446883361) (2555408608603291786422308498235230841726891615015540700884367185414631704436639847821657001929761) := rfl
  have hBridge2 : q11EdgeS003G002082F00LogP3 = N3.frac (239414535468942519669783052191556905193789816895261777174664121) (2021134731519863145369755248950341253832309233883950524425967437044454329) := rfl
  have hBridge3 : q11EdgeS003G002082F00LogY = N3.frac (24918683021) (1124430310797) := rfl
  have hInt4 : (1124430310797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1124430310797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1264343523839038014775209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24918683021 : Int) * (24918683021 : Int) * (1264343523839038014775209 : Int) = (620940763501073686441 : Int) * 1124430310797 * 1124430310797 := rfl
  have hBridge8 : (q11EdgeS003G002082F00LogY * q11EdgeS003G002082F00LogY) = N3.frac (620940763501073686441) (1264343523839038014775209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082F00LogY ^ 2) = (q11EdgeS003G002082F00LogY * q11EdgeS003G002082F00LogY) := pow_two q11EdgeS003G002082F00LogY
  have hBridge10 : (q11EdgeS003G002082F00LogY ^ 2) = N3.frac (620940763501073686441) (1264343523839038014775209) := hBridge9.trans hBridge8
  have hInt11 : (2021134731519863145369755248950341253832309233883950524425967437044454329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1264343523839038014775209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2555408608603291786422308498235230841726891615015540700884367185414631704436639847821657001929761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (239414535468942519669783052191556905193789816895261777174664121 : Int) * (620940763501073686441 : Int) * (2555408608603291786422308498235230841726891615015540700884367185414631704436639847821657001929761 : Int) = (148662244447340054841880173467163514825278634345255542055007127437094383655446883361 : Int) * 2021134731519863145369755248950341253832309233883950524425967437044454329 * 1264343523839038014775209 := rfl
  have hBridge15 : (q11EdgeS003G002082F00LogP3 * (q11EdgeS003G002082F00LogY ^ 2)) = N3.frac (148662244447340054841880173467163514825278634345255542055007127437094383655446883361) (2555408608603291786422308498235230841726891615015540700884367185414631704436639847821657001929761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2555408608603291786422308498235230841726891615015540700884367185414631704436639847821657001929761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2555408608603291786422308498235230841726891615015540700884367185414631704436639847821657001929761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (148662244447340054841880173467163514825278634345255542055007127437094383655446883361 : Int) * 2555408608603291786422308498235230841726891615015540700884367185414631704436639847821657001929761 = (148662244447340054841880173467163514825278634345255542055007127437094383655446883361 : Int) * 2555408608603291786422308498235230841726891615015540700884367185414631704436639847821657001929761 := rfl
  have hBridge19 : (q11EdgeS003G002082F00LogP3 * (q11EdgeS003G002082F00LogY ^ 2)) = q11EdgeS003G002082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082F00LogY ^ 2) 3 q11EdgeS003G002082F00LogP3 q11EdgeS003G002082F00LogP4 q11EdgeS003G002082F00LogP3_exact hBridge19
theorem q11EdgeS003G002082F00LogP5_exact : (q11EdgeS003G002082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G002082F00LogP5 := by
  have hBridge1 : q11EdgeS003G002082F00LogP5 = N3.frac (92310447570914585833800683243612878216150505735178103039985982496915751237462676008042891457960414208201) (3230914325050099012544130098860606155262495487250422966146183793623499443023847708747062205231660278166322739743622095049) := rfl
  have hBridge2 : q11EdgeS003G002082F00LogP4 = N3.frac (148662244447340054841880173467163514825278634345255542055007127437094383655446883361) (2555408608603291786422308498235230841726891615015540700884367185414631704436639847821657001929761) := rfl
  have hBridge3 : q11EdgeS003G002082F00LogY = N3.frac (24918683021) (1124430310797) := rfl
  have hInt4 : (1124430310797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1124430310797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1264343523839038014775209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24918683021 : Int) * (24918683021 : Int) * (1264343523839038014775209 : Int) = (620940763501073686441 : Int) * 1124430310797 * 1124430310797 := rfl
  have hBridge8 : (q11EdgeS003G002082F00LogY * q11EdgeS003G002082F00LogY) = N3.frac (620940763501073686441) (1264343523839038014775209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082F00LogY ^ 2) = (q11EdgeS003G002082F00LogY * q11EdgeS003G002082F00LogY) := pow_two q11EdgeS003G002082F00LogY
  have hBridge10 : (q11EdgeS003G002082F00LogY ^ 2) = N3.frac (620940763501073686441) (1264343523839038014775209) := hBridge9.trans hBridge8
  have hInt11 : (2555408608603291786422308498235230841726891615015540700884367185414631704436639847821657001929761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1264343523839038014775209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3230914325050099012544130098860606155262495487250422966146183793623499443023847708747062205231660278166322739743622095049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (148662244447340054841880173467163514825278634345255542055007127437094383655446883361 : Int) * (620940763501073686441 : Int) * (3230914325050099012544130098860606155262495487250422966146183793623499443023847708747062205231660278166322739743622095049 : Int) = (92310447570914585833800683243612878216150505735178103039985982496915751237462676008042891457960414208201 : Int) * 2555408608603291786422308498235230841726891615015540700884367185414631704436639847821657001929761 * 1264343523839038014775209 := rfl
  have hBridge15 : (q11EdgeS003G002082F00LogP4 * (q11EdgeS003G002082F00LogY ^ 2)) = N3.frac (92310447570914585833800683243612878216150505735178103039985982496915751237462676008042891457960414208201) (3230914325050099012544130098860606155262495487250422966146183793623499443023847708747062205231660278166322739743622095049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3230914325050099012544130098860606155262495487250422966146183793623499443023847708747062205231660278166322739743622095049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3230914325050099012544130098860606155262495487250422966146183793623499443023847708747062205231660278166322739743622095049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (92310447570914585833800683243612878216150505735178103039985982496915751237462676008042891457960414208201 : Int) * 3230914325050099012544130098860606155262495487250422966146183793623499443023847708747062205231660278166322739743622095049 = (92310447570914585833800683243612878216150505735178103039985982496915751237462676008042891457960414208201 : Int) * 3230914325050099012544130098860606155262495487250422966146183793623499443023847708747062205231660278166322739743622095049 := rfl
  have hBridge19 : (q11EdgeS003G002082F00LogP4 * (q11EdgeS003G002082F00LogY ^ 2)) = q11EdgeS003G002082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082F00LogY ^ 2) 4 q11EdgeS003G002082F00LogP4 q11EdgeS003G002082F00LogP5 q11EdgeS003G002082F00LogP4_exact hBridge19
theorem q11EdgeS003G002082F00LogP6_exact : (q11EdgeS003G002082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G002082F00LogP6 := by
  have hBridge1 : q11EdgeS003G002082F00LogP6 = N3.frac (57319319793809535796846012736889519571064216109306285175353720466886636798803145609610277809126979410721423719713589164702641) (4084985602955869278217686031159907283181017735277052855578816820986636642425373213968653260375405846698102467493252402249457954177345733366840241) := rfl
  have hBridge2 : q11EdgeS003G002082F00LogP5 = N3.frac (92310447570914585833800683243612878216150505735178103039985982496915751237462676008042891457960414208201) (3230914325050099012544130098860606155262495487250422966146183793623499443023847708747062205231660278166322739743622095049) := rfl
  have hBridge3 : q11EdgeS003G002082F00LogY = N3.frac (24918683021) (1124430310797) := rfl
  have hInt4 : (1124430310797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1124430310797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1264343523839038014775209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24918683021 : Int) * (24918683021 : Int) * (1264343523839038014775209 : Int) = (620940763501073686441 : Int) * 1124430310797 * 1124430310797 := rfl
  have hBridge8 : (q11EdgeS003G002082F00LogY * q11EdgeS003G002082F00LogY) = N3.frac (620940763501073686441) (1264343523839038014775209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082F00LogY ^ 2) = (q11EdgeS003G002082F00LogY * q11EdgeS003G002082F00LogY) := pow_two q11EdgeS003G002082F00LogY
  have hBridge10 : (q11EdgeS003G002082F00LogY ^ 2) = N3.frac (620940763501073686441) (1264343523839038014775209) := hBridge9.trans hBridge8
  have hInt11 : (3230914325050099012544130098860606155262495487250422966146183793623499443023847708747062205231660278166322739743622095049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1264343523839038014775209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4084985602955869278217686031159907283181017735277052855578816820986636642425373213968653260375405846698102467493252402249457954177345733366840241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (92310447570914585833800683243612878216150505735178103039985982496915751237462676008042891457960414208201 : Int) * (620940763501073686441 : Int) * (4084985602955869278217686031159907283181017735277052855578816820986636642425373213968653260375405846698102467493252402249457954177345733366840241 : Int) = (57319319793809535796846012736889519571064216109306285175353720466886636798803145609610277809126979410721423719713589164702641 : Int) * 3230914325050099012544130098860606155262495487250422966146183793623499443023847708747062205231660278166322739743622095049 * 1264343523839038014775209 := rfl
  have hBridge15 : (q11EdgeS003G002082F00LogP5 * (q11EdgeS003G002082F00LogY ^ 2)) = N3.frac (57319319793809535796846012736889519571064216109306285175353720466886636798803145609610277809126979410721423719713589164702641) (4084985602955869278217686031159907283181017735277052855578816820986636642425373213968653260375405846698102467493252402249457954177345733366840241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4084985602955869278217686031159907283181017735277052855578816820986636642425373213968653260375405846698102467493252402249457954177345733366840241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4084985602955869278217686031159907283181017735277052855578816820986636642425373213968653260375405846698102467493252402249457954177345733366840241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (57319319793809535796846012736889519571064216109306285175353720466886636798803145609610277809126979410721423719713589164702641 : Int) * 4084985602955869278217686031159907283181017735277052855578816820986636642425373213968653260375405846698102467493252402249457954177345733366840241 = (57319319793809535796846012736889519571064216109306285175353720466886636798803145609610277809126979410721423719713589164702641 : Int) * 4084985602955869278217686031159907283181017735277052855578816820986636642425373213968653260375405846698102467493252402249457954177345733366840241 := rfl
  have hBridge19 : (q11EdgeS003G002082F00LogP5 * (q11EdgeS003G002082F00LogY ^ 2)) = q11EdgeS003G002082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082F00LogY ^ 2) 5 q11EdgeS003G002082F00LogP5 q11EdgeS003G002082F00LogP6 q11EdgeS003G002082F00LogP5_exact hBridge19
def q11EdgeS003G002082F00LogPositive : QI := ⟨((2335111046631 : Rat) / 1099511627776), ((2335111046633 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G002082F00LogPositive_exact : logPos q11EdgeS003G002082F00LogArgument q11EdgeS003G002082F00LogK = q11EdgeS003G002082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G002082F00LogArgument q11EdgeS003G002082F00LogK q11EdgeS003G002082F00LogDown q11EdgeS003G002082F00LogUp q11EdgeS003G002082F00LogY q11EdgeS003G002082F00LogH0 q11EdgeS003G002082F00LogP6 q11EdgeS003G002082F00LogPositive
    q11EdgeS003G002082F00LogDown_exact q11EdgeS003G002082F00LogUp_exact q11EdgeS003G002082F00LogY_exact q11EdgeS003G002082F00LogH0_exact q11EdgeS003G002082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082F00LogDown = N3.frac (574674496909) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G002082F00LogUp = N3.frac (1149348993819) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G002082F00LogY = N3.frac (24918683021) (1124430310797) := rfl
  have hBridge7 : q11EdgeS003G002082F00LogH0 = N3.frac (414701903010998267881354485978952323450517695604035666838425918781804509405277098604931238271851328654936490219926069081636) (414634005048096039943163362687111123258686920863804280655426920181682428521393789289206316338063069031344751600431502197955) := rfl
  have hBridge8 : q11EdgeS003G002082F00LogP6 = N3.frac (57319319793809535796846012736889519571064216109306285175353720466886636798803145609610277809126979410721423719713589164702641) (4084985602955869278217686031159907283181017735277052855578816820986636642425373213968653260375405846698102467493252402249457954177345733366840241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (574674496909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 574674496908 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G002082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1124430310797 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1124430310796 rfl
  have hInt15 : (0 : Int) * 1124430310797 ≤ (24918683021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24918683021 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G002082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1124430310797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (414634005048096039943163362687111123258686920863804280655426920181682428521393789289206316338063069031344751600431502197955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (466227043163235497126396106121611993391841109857006391005160706724609684808664555654087787997463755631902644776927957175756129267820135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24918683021 : Int) * (414701903010998267881354485978952323450517695604035666838425918781804509405277098604931238271851328654936490219926069081636 : Int) * (466227043163235497126396106121611993391841109857006391005160706724609684808664555654087787997463755631902644776927957175756129267820135 : Int) = (10333825269336551314115517672245901825734915435108329910325096692714477032258513244806842833997287085590056686676604293499836056102356 : Int) * 1124430310797 * 414634005048096039943163362687111123258686920863804280655426920181682428521393789289206316338063069031344751600431502197955 := rfl
  have hBridge21 : (q11EdgeS003G002082F00LogY * q11EdgeS003G002082F00LogH0) = N3.frac (10333825269336551314115517672245901825734915435108329910325096692714477032258513244806842833997287085590056686676604293499836056102356) (466227043163235497126396106121611993391841109857006391005160706724609684808664555654087787997463755631902644776927957175756129267820135) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (466227043163235497126396106121611993391841109857006391005160706724609684808664555654087787997463755631902644776927957175756129267820135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (466227043163235497126396106121611993391841109857006391005160706724609684808664555654087787997463755631902644776927957175756129267820135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (10333825269336551314115517672245901825734915435108329910325096692714477032258513244806842833997287085590056686676604293499836056102356 : Int) * (466227043163235497126396106121611993391841109857006391005160706724609684808664555654087787997463755631902644776927957175756129267820135 : Int) = (20667650538673102628231035344491803651469830870216659820650193385428954064517026489613685667994574171180113373353208586999672112204712 : Int) * 1 * 466227043163235497126396106121611993391841109857006391005160706724609684808664555654087787997463755631902644776927957175756129267820135 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G002082F00LogY * q11EdgeS003G002082F00LogH0)) = N3.frac (20667650538673102628231035344491803651469830870216659820650193385428954064517026489613685667994574171180113373353208586999672112204712) (466227043163235497126396106121611993391841109857006391005160706724609684808664555654087787997463755631902644776927957175756129267820135) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1124430310797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (4084985602955869278217686031159907283181017735277052855578816820986636642425373213968653260375405846698102467493252402249457954177345733366840241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4593281631132938534381616766239299972832935662888345613300685353351535352026070958861491567379444961097758293753590388161724869340416647426198065401476382077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24918683021 : Int) * (57319319793809535796846012736889519571064216109306285175353720466886636798803145609610277809126979410721423719713589164702641 : Int) * (4593281631132938534381616766239299972832935662888345613300685353351535352026070958861491567379444961097758293753590388161724869340416647426198065401476382077 : Int) = (1428321960921270900568758442938278611688325084863645208487670761867388229130129737623586324069385540674960526605373677301445272800558461 : Int) * 1124430310797 * 4084985602955869278217686031159907283181017735277052855578816820986636642425373213968653260375405846698102467493252402249457954177345733366840241 := rfl
  have hBridge31 : (q11EdgeS003G002082F00LogY * q11EdgeS003G002082F00LogP6) = N3.frac (1428321960921270900568758442938278611688325084863645208487670761867388229130129737623586324069385540674960526605373677301445272800558461) (4593281631132938534381616766239299972832935662888345613300685353351535352026070958861491567379444961097758293753590388161724869340416647426198065401476382077) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1124430310797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1124430310797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1264343523839038014775209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (24918683021 : Int) * (24918683021 : Int) * (1264343523839038014775209 : Int) = (620940763501073686441 : Int) * 1124430310797 * 1124430310797 := rfl
  have hBridge36 : (q11EdgeS003G002082F00LogY * q11EdgeS003G002082F00LogY) = N3.frac (620940763501073686441) (1264343523839038014775209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G002082F00LogY ^ 2) = (q11EdgeS003G002082F00LogY * q11EdgeS003G002082F00LogY) := pow_two q11EdgeS003G002082F00LogY
  have hBridge38 : (q11EdgeS003G002082F00LogY ^ 2) = N3.frac (620940763501073686441) (1264343523839038014775209) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1264343523839038014775209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1264343523839038014775209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1264343523839038014775209 - (620940763501073686441 : Int) * 1) * (1264343523839038014775209 : Int) = (1263722583075536941088768 : Int) * 1 * 1264343523839038014775209 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G002082F00LogY ^ 2)) = N3.frac (1263722583075536941088768) (1264343523839038014775209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (4593281631132938534381616766239299972832935662888345613300685353351535352026070958861491567379444961097758293753590388161724869340416647426198065401476382077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1264343523839038014775209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4591025791838289489033274129809365931682365599937802771282595972461525082098774158511807147692786043972330909759442862103257817327835205592815021965866696704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1263722583075536941088768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1428321960921270900568758442938278611688325084863645208487670761867388229130129737623586324069385540674960526605373677301445272800558461 : Int) * 1264343523839038014775209 * (4591025791838289489033274129809365931682365599937802771282595972461525082098774158511807147692786043972330909759442862103257817327835205592815021965866696704 : Int) = (1428321960921270900568758442938278611688325084863645208487670761867388229130129737623586324069385540674960526605373677301445272800558461 : Int) * 4593281631132938534381616766239299972832935662888345613300685353351535352026070958861491567379444961097758293753590388161724869340416647426198065401476382077 * (1263722583075536941088768 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G002082F00LogY * q11EdgeS003G002082F00LogP6) / ((1 : Rat) - (q11EdgeS003G002082F00LogY ^ 2))) = N3.frac (1428321960921270900568758442938278611688325084863645208487670761867388229130129737623586324069385540674960526605373677301445272800558461) (4591025791838289489033274129809365931682365599937802771282595972461525082098774158511807147692786043972330909759442862103257817327835205592815021965866696704) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4591025791838289489033274129809365931682365599937802771282595972461525082098774158511807147692786043972330909759442862103257817327835205592815021965866696704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2295512895919144744516637064904682965841182799968901385641297986230762541049387079255903573846393021986165454879721431051628908663917602796407510982933348352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1428321960921270900568758442938278611688325084863645208487670761867388229130129737623586324069385540674960526605373677301445272800558461 : Int) * (2295512895919144744516637064904682965841182799968901385641297986230762541049387079255903573846393021986165454879721431051628908663917602796407510982933348352 : Int) = (1428321960921270900568758442938278611688325084863645208487670761867388229130129737623586324069385540674960526605373677301445272800558461 : Int) * 1 * 4591025791838289489033274129809365931682365599937802771282595972461525082098774158511807147692786043972330909759442862103257817327835205592815021965866696704 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G002082F00LogY * q11EdgeS003G002082F00LogP6) / ((1 : Rat) - (q11EdgeS003G002082F00LogY ^ 2)))) = N3.frac (1428321960921270900568758442938278611688325084863645208487670761867388229130129737623586324069385540674960526605373677301445272800558461) (2295512895919144744516637064904682965841182799968901385641297986230762541049387079255903573846393021986165454879721431051628908663917602796407510982933348352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS003G002082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS003G002082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G002082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G002082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1149348993819 : Int) * 549755813888 - (574674496909 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS003G002082F00LogUp - q11EdgeS003G002082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1149348993818 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (574674496909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1149348993818 : Int) = (1 : Int) * 1099511627776 * (574674496909 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G002082F00LogUp - q11EdgeS003G002082F00LogDown) / q11EdgeS003G002082F00LogDown) = N3.frac (1) (1149348993818) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (466227043163235497126396106121611993391841109857006391005160706724609684808664555654087787997463755631902644776927957175756129267820135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2295512895919144744516637064904682965841182799968901385641297986230762541049387079255903573846393021986165454879721431051628908663917602796407510982933348352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (883772464928870726638905269988302941848855377988027033471899724698843578304014025513522875930861313464673700128692750954877129835608277076616891728429339115520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((20667650538673102628231035344491803651469830870216659820650193385428954064517026489613685667994574171180113373353208586999672112204712 : Int) * 2295512895919144744516637064904682965841182799968901385641297986230762541049387079255903573846393021986165454879721431051628908663917602796407510982933348352 - (1428321960921270900568758442938278611688325084863645208487670761867388229130129737623586324069385540674960526605373677301445272800558461 : Int) * 466227043163235497126396106121611993391841109857006391005160706724609684808664555654087787997463755631902644776927957175756129267820135) * (883772464928870726638905269988302941848855377988027033471899724698843578304014025513522875930861313464673700128692750954877129835608277076616891728429339115520 : Int) = (39177265087251728620182906666302376040360364509590529818162376184218560232361775095033435145307825845186963891141074483617061879623595673170196976455054804739 : Int) * 466227043163235497126396106121611993391841109857006391005160706724609684808664555654087787997463755631902644776927957175756129267820135 * 2295512895919144744516637064904682965841182799968901385641297986230762541049387079255903573846393021986165454879721431051628908663917602796407510982933348352 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G002082F00LogY * q11EdgeS003G002082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G002082F00LogY * q11EdgeS003G002082F00LogP6) / ((1 : Rat) - (q11EdgeS003G002082F00LogY ^ 2))))) = N3.frac (39177265087251728620182906666302376040360364509590529818162376184218560232361775095033435145307825845186963891141074483617061879623595673170196976455054804739) (883772464928870726638905269988302941848855377988027033471899724698843578304014025513522875930861313464673700128692750954877129835608277076616891728429339115520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G002082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (883772464928870726638905269988302941848855377988027033471899724698843578304014025513522875930861313464673700128692750954877129835608277076616891728429339115520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (84283110134970734275713469504194540200124299811175063464345905752071721868897821952202117531858569475619668972844386191833222373543575008069695637553152000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((39177265087251728620182906666302376040360364509590529818162376184218560232361775095033435145307825845186963891141074483617061879623595673170196976455054804739 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 883772464928870726638905269988302941848855377988027033471899724698843578304014025513522875930861313464673700128692750954877129835608277076616891728429339115520) * (84283110134970734275713469504194540200124299811175063464345905752071721868897821952202117531858569475619668972844386191833222373543575008069695637553152000000000000000000000 : Int) = (178998035626710071742016888139490235798485878294292603863427348229780999019989446857170728676227465275290708416569076220376266166231308766094856401295753715479908884065819027 : Int) * 883772464928870726638905269988302941848855377988027033471899724698843578304014025513522875930861313464673700128692750954877129835608277076616891728429339115520 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G002082F00LogY * q11EdgeS003G002082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G002082F00LogY * q11EdgeS003G002082F00LogP6) / ((1 : Rat) - (q11EdgeS003G002082F00LogY ^ 2))))) + ((q11EdgeS003G002082F00LogK : Rat) * L2.lo)) = N3.frac (178998035626710071742016888139490235798485878294292603863427348229780999019989446857170728676227465275290708416569076220376266166231308766094856401295753715479908884065819027) (84283110134970734275713469504194540200124299811175063464345905752071721868897821952202117531858569475619668972844386191833222373543575008069695637553152000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (466227043163235497126396106121611993391841109857006391005160706724609684808664555654087787997463755631902644776927957175756129267820135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2295512895919144744516637064904682965841182799968901385641297986230762541049387079255903573846393021986165454879721431051628908663917602796407510982933348352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (883772464928870726638905269988302941848855377988027033471899724698843578304014025513522875930861313464673700128692750954877129835608277076616891728429339115520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((20667650538673102628231035344491803651469830870216659820650193385428954064517026489613685667994574171180113373353208586999672112204712 : Int) * 2295512895919144744516637064904682965841182799968901385641297986230762541049387079255903573846393021986165454879721431051628908663917602796407510982933348352 + (1428321960921270900568758442938278611688325084863645208487670761867388229130129737623586324069385540674960526605373677301445272800558461 : Int) * 466227043163235497126396106121611993391841109857006391005160706724609684808664555654087787997463755631902644776927957175756129267820135) * (883772464928870726638905269988302941848855377988027033471899724698843578304014025513522875930861313464673700128692750954877129835608277076616891728429339115520 : Int) = (39177265087251728621282714576211754633798308510653004349162386499563567042897281581671324081738025743157125360674501349936781485109733404692309836511484819709 : Int) * 466227043163235497126396106121611993391841109857006391005160706724609684808664555654087787997463755631902644776927957175756129267820135 * 2295512895919144744516637064904682965841182799968901385641297986230762541049387079255903573846393021986165454879721431051628908663917602796407510982933348352 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G002082F00LogY * q11EdgeS003G002082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G002082F00LogY * q11EdgeS003G002082F00LogP6) / ((1 : Rat) - (q11EdgeS003G002082F00LogY ^ 2))))) = N3.frac (39177265087251728621282714576211754633798308510653004349162386499563567042897281581671324081738025743157125360674501349936781485109733404692309836511484819709) (883772464928870726638905269988302941848855377988027033471899724698843578304014025513522875930861313464673700128692750954877129835608277076616891728429339115520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (883772464928870726638905269988302941848855377988027033471899724698843578304014025513522875930861313464673700128692750954877129835608277076616891728429339115520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1149348993818 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (883772464928870726638905269988302941848855377988027033471899724698843578304014025513522875930861313464673700128692750954877129835608277076616891728429339115520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((39177265087251728621282714576211754633798308510653004349162386499563567042897281581671324081738025743157125360674501349936781485109733404692309836511484819709 : Int) * 1149348993818 + (1 : Int) * 883772464928870726638905269988302941848855377988027033471899724698843578304014025513522875930861313464673700128692750954877129835608277076616891728429339115520) * (883772464928870726638905269988302941848855377988027033471899724698843578304014025513522875930861313464673700128692750954877129835608277076616891728429339115520 : Int) = (39177265088020661703995115286498157163385790972254025410307033802922346103098156797524667678781998455411367214646094696588740829014230466814614824045041924349 : Int) * 883772464928870726638905269988302941848855377988027033471899724698843578304014025513522875930861313464673700128692750954877129835608277076616891728429339115520 * 1149348993818 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G002082F00LogY * q11EdgeS003G002082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G002082F00LogY * q11EdgeS003G002082F00LogP6) / ((1 : Rat) - (q11EdgeS003G002082F00LogY ^ 2))))) + ((q11EdgeS003G002082F00LogUp - q11EdgeS003G002082F00LogDown) / q11EdgeS003G002082F00LogDown)) = N3.frac (39177265088020661703995115286498157163385790972254025410307033802922346103098156797524667678781998455411367214646094696588740829014230466814614824045041924349) (883772464928870726638905269988302941848855377988027033471899724698843578304014025513522875930861313464673700128692750954877129835608277076616891728429339115520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G002082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (883772464928870726638905269988302941848855377988027033471899724698843578304014025513522875930861313464673700128692750954877129835608277076616891728429339115520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (84283110134970734275713469504194540200124299811175063464345905752071721868897821952202117531858569475619668972844386191833222373543575008069695637553152000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((39177265088020661703995115286498157163385790972254025410307033802922346103098156797524667678781998455411367214646094696588740829014230466814614824045041924349 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 883772464928870726638905269988302941848855377988027033471899724698843578304014025513522875930861313464673700128692750954877129835608277076616891728429339115520) * (84283110134970734275713469504194540200124299811175063464345905752071721868897821952202117531858569475619668972844386191833222373543575008069695637553152000000000000000000000 : Int) = (178998035626783402915576413249256470511367170854166986303774182770402553105830824199069433516733657929591872276060196001237710644244987607352814740710046237036748891388634733 : Int) * 883772464928870726638905269988302941848855377988027033471899724698843578304014025513522875930861313464673700128692750954877129835608277076616891728429339115520 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G002082F00LogY * q11EdgeS003G002082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G002082F00LogY * q11EdgeS003G002082F00LogP6) / ((1 : Rat) - (q11EdgeS003G002082F00LogY ^ 2))))) + ((q11EdgeS003G002082F00LogUp - q11EdgeS003G002082F00LogDown) / q11EdgeS003G002082F00LogDown)) + ((q11EdgeS003G002082F00LogK : Rat) * L2.hi)) = N3.frac (178998035626783402915576413249256470511367170854166986303774182770402553105830824199069433516733657929591872276060196001237710644244987607352814740710046237036748891388634733) (84283110134970734275713469504194540200124299811175063464345905752071721868897821952202117531858569475619668972844386191833222373543575008069695637553152000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (84283110134970734275713469504194540200124299811175063464345905752071721868897821952202117531858569475619668972844386191833222373543575008069695637553152000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2335111046631 : Int) * 84283110134970734275713469504194540200124299811175063464345905752071721868897821952202117531858569475619668972844386191833222373543575008069695637553152000000000000000000000 ≤ (178998035626710071742016888139490235798485878294292603863427348229780999019989446857170728676227465275290708416569076220376266166231308766094856401295753715479908884065819027 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43076295562863113329003898303217231137649128117933313901816662603733091066660939666163364792728710241637126706081870347317823364732349409312048691083674143372347499402493952 rfl
  have hInt114 : (178998035626710071742016888139490235798485878294292603863427348229780999019989446857170728676227465275290708416569076220376266166231308766094856401295753715479908884065819027 : Int) * 1099511627776 < ((2335111046631 : Int)+1) * 84283110134970734275713469504194540200124299811175063464345905752071721868897821952202117531858569475619668972844386191833222373543575008069695637553152000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41206814572107620946709571200977309062475171693241749562529243148338630802236882286038752739129859233982542266762515844515399008811225598757646946469477856627652500597506047 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G002082F00LogY * q11EdgeS003G002082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G002082F00LogY * q11EdgeS003G002082F00LogP6) / ((1 : Rat) - (q11EdgeS003G002082F00LogY ^ 2))))) + ((q11EdgeS003G002082F00LogK : Rat) * L2.lo))) = N3.frac (2335111046631) 1099511627776 := root129_rdn_cert (2335111046631 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (84283110134970734275713469504194540200124299811175063464345905752071721868897821952202117531858569475619668972844386191833222373543575008069695637553152000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2335111046633 : Int)-1) * 84283110134970734275713469504194540200124299811175063464345905752071721868897821952202117531858569475619668972844386191833222373543575008069695637553152000000000000000000000 < (178998035626783402915576413249256470511367170854166986303774182770402553105830824199069433516733657929591872276060196001237710644244987607352814740710046237036748891388634733 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39421663435050204521908232801608668503885007375257514205216884565937804922652163405095592399796863646401115005196713694951266936816055685045021869915248301681204307121143807 rfl
  have hInt118 : (178998035626783402915576413249256470511367170854166986303774182770402553105830824199069433516733657929591872276060196001237710644244987607352814740710046237036748891388634733 : Int) * 1099511627776 ≤ (2335111046633 : Int) * 84283110134970734275713469504194540200124299811175063464345905752071721868897821952202117531858569475619668972844386191833222373543575008069695637553152000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44861446699920529753805236702585871696239292435917549259129021186133916946245658547106525132061705829218553967647672496881955436727519323024673767637903698318795692878856192 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G002082F00LogY * q11EdgeS003G002082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G002082F00LogY * q11EdgeS003G002082F00LogP6) / ((1 : Rat) - (q11EdgeS003G002082F00LogY ^ 2))))) + ((q11EdgeS003G002082F00LogUp - q11EdgeS003G002082F00LogDown) / q11EdgeS003G002082F00LogDown)) + ((q11EdgeS003G002082F00LogK : Rat) * L2.hi))) = N3.frac (2335111046633) 1099511627776 := root129_rup_cert (2335111046633 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G002082F00LogPositive.lo = N3.frac (2335111046631) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G002082F00LogPositive.hi = N3.frac (2335111046633) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2335111046631 : Int) * 1099511627776 = (2335111046631 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G002082F00LogY * q11EdgeS003G002082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G002082F00LogY * q11EdgeS003G002082F00LogP6) / ((1 : Rat) - (q11EdgeS003G002082F00LogY ^ 2))))) + ((q11EdgeS003G002082F00LogK : Rat) * L2.lo))) = q11EdgeS003G002082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2335111046633 : Int) * 1099511627776 = (2335111046633 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G002082F00LogY * q11EdgeS003G002082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G002082F00LogY * q11EdgeS003G002082F00LogP6) / ((1 : Rat) - (q11EdgeS003G002082F00LogY ^ 2))))) + ((q11EdgeS003G002082F00LogUp - q11EdgeS003G002082F00LogDown) / q11EdgeS003G002082F00LogDown)) + ((q11EdgeS003G002082F00LogK : Rat) * L2.hi))) = q11EdgeS003G002082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G002082F00LogValue : QI := ⟨((2335111046631 : Rat) / 1099511627776), ((2335111046633 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G002082F00LogValue_exact : logI q11EdgeS003G002082F00LogArgument = q11EdgeS003G002082F00LogValue := by
  refine q11LogI082_exact q11EdgeS003G002082F00LogArgument q11EdgeS003G002082F00LogK q11EdgeS003G002082F00LogPositive q11EdgeS003G002082F00LogValue q11EdgeS003G002082F00LogK_exact q11EdgeS003G002082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082F00LogArgument = N3.frac (212794852816357195916699115506320493504126281) (25445971617497494354832848259288682025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25445971617497494354832848259288682025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25445971617497494354832848259288682024999999 rfl
  have hInt7 : (0 : Int) * 25445971617497494354832848259288682025000000 < (212794852816357195916699115506320493504126281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 212794852816357195916699115506320493504126280 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G002082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G002082F00LogPositive.lo = N3.frac (2335111046631) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G002082F00LogPositive.hi = N3.frac (2335111046633) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G002082F00LogValue.lo = N3.frac (2335111046631) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G002082F00LogValue.hi = N3.frac (2335111046633) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2335111046631 : Int) * 1099511627776 = (2335111046631 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G002082F00LogPositive.lo = q11EdgeS003G002082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2335111046633 : Int) * 1099511627776 = (2335111046633 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G002082F00LogPositive.hi = q11EdgeS003G002082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G002082F00AtanMagnitude : Rat := ((14547531128927981850909 : Rat) / 1078976769550000000000)
def q11EdgeS003G002082F00AtanReduced : Rat := ((1078976769550000000000 : Rat) / 14547531128927981850909)
def q11EdgeS003G002082F00AtanRatio : Rat := ((1078976769550000000000 : Rat) / 14547531128927981850909)
def q11EdgeS003G002082F00AtanDown : Rat := ((10193718557 : Rat) / 137438953472)
def q11EdgeS003G002082F00AtanUp : Rat := ((81549748457 : Rat) / 1099511627776)
def q11EdgeS003G002082F00AtanIndex : Nat := 0
theorem q11EdgeS003G002082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G002082F00AtanArgument = q11EdgeS003G002082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS003G002082F00AtanArgument = N3.frac (14547531128927981850909) (1078976769550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1078976769550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1078976769549999999999 rfl
  have hInt5 : (0 : Int) * 1078976769550000000000 ≤ (14547531128927981850909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14547531128927981850909 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G002082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G002082F00AtanMagnitude = N3.frac (14547531128927981850909) (1078976769550000000000) := rfl
  have hInt8 : (1078976769550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1078976769550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14547531128927981850909 : Int) * 1078976769550000000000 = (14547531128927981850909 : Int) * 1078976769550000000000 := rfl
  have hBridge11 : q11EdgeS003G002082F00AtanArgument = q11EdgeS003G002082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G002082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS003G002082F00AtanMagnitude = q11EdgeS003G002082F00AtanReduced := by
  have hBridge1 : q11EdgeS003G002082F00AtanMagnitude = N3.frac (14547531128927981850909) (1078976769550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1078976769550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1078976769549999999999 rfl
  have hInt5 : (1 : Int) * 1078976769550000000000 < (14547531128927981850909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13468554359377981850908 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G002082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1078976769550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14547531128927981850909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14547531128927981850909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1078976769550000000000 * (14547531128927981850909 : Int) = (1078976769550000000000 : Int) * 1 * (14547531128927981850909 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G002082F00AtanMagnitude) = N3.frac (1078976769550000000000) (14547531128927981850909) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G002082F00AtanReduced = N3.frac (1078976769550000000000) (14547531128927981850909) := rfl
  have hInt14 : (14547531128927981850909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (14547531128927981850909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1078976769550000000000 : Int) * 14547531128927981850909 = (1078976769550000000000 : Int) * 14547531128927981850909 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G002082F00AtanMagnitude) = q11EdgeS003G002082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G002082F00AtanIndex_exact : atIdx q11EdgeS003G002082F00AtanReduced = q11EdgeS003G002082F00AtanIndex := by
  have hBridge1 : q11EdgeS003G002082F00AtanReduced = N3.frac (1078976769550000000000) (14547531128927981850909) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (14547531128927981850909 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14547531128927981850908 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1078976769550000000000 : Int) * 8 < (1 : Int) * 14547531128927981850909 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5915716972527981850908 rfl
  have hBridge13 : q11EdgeS003G002082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G002082F00AtanIndex]
theorem q11EdgeS003G002082F00AtanRatio_exact : (q11EdgeS003G002082F00AtanReduced - (q11EdgeS003G002082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS003G002082F00AtanReduced * ((q11EdgeS003G002082F00AtanIndex : Rat) / 4)) = q11EdgeS003G002082F00AtanRatio := by
  have hBridge1 : q11EdgeS003G002082F00AtanReduced = N3.frac (1078976769550000000000) (14547531128927981850909) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G002082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G002082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G002082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G002082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (14547531128927981850909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14547531128927981850909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1078976769550000000000 : Int) * 1 - (0 : Int) * 14547531128927981850909) * (14547531128927981850909 : Int) = (1078976769550000000000 : Int) * 14547531128927981850909 * 1 := rfl
  have hBridge16 : (q11EdgeS003G002082F00AtanReduced - ((q11EdgeS003G002082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (1078976769550000000000) (14547531128927981850909) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (14547531128927981850909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1078976769550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 14547531128927981850909 * 1 := rfl
  have hBridge22 : (q11EdgeS003G002082F00AtanReduced * ((q11EdgeS003G002082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G002082F00AtanReduced * ((q11EdgeS003G002082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (14547531128927981850909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14547531128927981850909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1078976769550000000000 : Int) * 1 * (14547531128927981850909 : Int) = (1078976769550000000000 : Int) * 14547531128927981850909 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G002082F00AtanReduced - ((q11EdgeS003G002082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G002082F00AtanReduced * ((q11EdgeS003G002082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1078976769550000000000) (14547531128927981850909) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G002082F00AtanRatio = N3.frac (1078976769550000000000) (14547531128927981850909) := rfl
  have hInt35 : (14547531128927981850909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (14547531128927981850909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1078976769550000000000 : Int) * 14547531128927981850909 = (1078976769550000000000 : Int) * 14547531128927981850909 := rfl
  have hBridge38 : ((q11EdgeS003G002082F00AtanReduced - ((q11EdgeS003G002082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G002082F00AtanReduced * ((q11EdgeS003G002082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G002082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G002082F00AtanDown_exact : rdn q11EdgeS003G002082F00AtanRatio = q11EdgeS003G002082F00AtanDown := by
  have hBridge1 : q11EdgeS003G002082F00AtanRatio = N3.frac (1078976769550000000000) (14547531128927981850909) := rfl
  have hInt2 : 0 < (14547531128927981850909 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (81549748456 : Int) * 14547531128927981850909 ≤ (1078976769550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 503906139437755053496 rfl
  have hInt4 : (1078976769550000000000 : Int) * 1099511627776 < ((81549748456 : Int)+1) * 14547531128927981850909 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14043624989490226797412 rfl
  have hBridge5 : (rdn q11EdgeS003G002082F00AtanRatio) = N3.frac (81549748456) 1099511627776 := root129_rdn_cert (81549748456 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G002082F00AtanDown = N3.frac (10193718557) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (81549748456 : Int) * 137438953472 = (10193718557 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G002082F00AtanRatio) = q11EdgeS003G002082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G002082F00AtanUp_exact : rup q11EdgeS003G002082F00AtanRatio = q11EdgeS003G002082F00AtanUp := by
  have hBridge1 : q11EdgeS003G002082F00AtanRatio = N3.frac (1078976769550000000000) (14547531128927981850909) := rfl
  have hInt2 : 0 < (14547531128927981850909 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((81549748457 : Int)-1) * 14547531128927981850909 < (1078976769550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 503906139437755053495 rfl
  have hInt4 : (1078976769550000000000 : Int) * 1099511627776 ≤ (81549748457 : Int) * 14547531128927981850909 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14043624989490226797413 rfl
  have hBridge5 : (rup q11EdgeS003G002082F00AtanRatio) = N3.frac (81549748457) 1099511627776 := root129_rup_cert (81549748457 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G002082F00AtanUp = N3.frac (81549748457) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (81549748457 : Int) * 1099511627776 = (81549748457 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G002082F00AtanRatio) = q11EdgeS003G002082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G002082F00AtanH0 : Rat := ((756161363161309586628561932196301328673856632945220583005709133166246445818183849513333691825747144694625562479367 : Rat) / (315 * 2 ^ 370))
def q11EdgeS003G002082F00AtanH1 : Rat := ((13324098246772046016618771627406462593852293598632330569177844351432824221076118480640619057 : Rat) / (315 * 2 ^ 296))
def q11EdgeS003G002082F00AtanH2 : Rat := ((422957801375591979120987635151908789211983499502782074631393704829527 : Rat) / (315 * 2 ^ 222))
def q11EdgeS003G002082F00AtanH3 : Rat := ((3197629268058616607666222745039604430598462125 : Rat) / (63 * 2 ^ 148))
def q11EdgeS003G002082F00AtanH4 : Rat := ((18804447105826404903853 : Rat) / (9 * 2 ^ 74))
def q11EdgeS003G002082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G002082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G002082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G002082F00AtanP1 : Rat := ((103911898019326162249 : Rat) / (1 * 2 ^ 74))
def q11EdgeS003G002082F00AtanP2 : Rat := ((10797682549978840401072577751274672738001 : Rat) / (1 * 2 ^ 148))
def q11EdgeS003G002082F00AtanP3 : Rat := ((1122007687978458930788619910995528034780342527796984393924249 : Rat) / (1 * 2 ^ 222))
def q11EdgeS003G002082F00AtanP4 : Rat := ((116589948450117553235793195865540317528926919067095421817047694744502965989476001 : Rat) / (1 * 2 ^ 296))
def q11EdgeS003G002082F00AtanP5 : Rat := ((12115082833427109540196830434831881447461134228169295016874412556627286405399588210934240021817686249 : Rat) / (1 * 2 ^ 370))
def q11EdgeS003G002082F00AtanP6 : Rat := ((1258901251882766853474646903756485844495775900773403359740529418130235898900610496707945665296939946633248506345950214001 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS003G002082F00AtanH6_exact : hsum (-q11EdgeS003G002082F00AtanDown ^ 2) 6 0 = q11EdgeS003G002082F00AtanH6 := by
  have hBridge1 : q11EdgeS003G002082F00AtanDown = N3.frac (10193718557) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10193718557 : Int) * (10193718557 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (103911898019326162249 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G002082F00AtanDown * q11EdgeS003G002082F00AtanDown) = N3.frac (103911898019326162249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082F00AtanDown ^ 2) = (q11EdgeS003G002082F00AtanDown * q11EdgeS003G002082F00AtanDown) := pow_two q11EdgeS003G002082F00AtanDown
  have hBridge8 : (q11EdgeS003G002082F00AtanDown ^ 2) = N3.frac (103911898019326162249) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082F00AtanDown ^ 2)) = N3.frac (-103911898019326162249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (103911898019326162249) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G002082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G002082F00AtanH5_exact : hsum (-q11EdgeS003G002082F00AtanDown ^ 2) 5 1 = q11EdgeS003G002082F00AtanH5 := by
  have hBridge1 : q11EdgeS003G002082F00AtanDown = N3.frac (10193718557) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10193718557 : Int) * (10193718557 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (103911898019326162249 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G002082F00AtanDown * q11EdgeS003G002082F00AtanDown) = N3.frac (103911898019326162249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082F00AtanDown ^ 2) = (q11EdgeS003G002082F00AtanDown * q11EdgeS003G002082F00AtanDown) := pow_two q11EdgeS003G002082F00AtanDown
  have hBridge8 : (q11EdgeS003G002082F00AtanDown ^ 2) = N3.frac (103911898019326162249) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082F00AtanDown ^ 2)) = N3.frac (-103911898019326162249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (103911898019326162249) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-103911898019326162249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G002082F00AtanDown ^ 2)) * q11EdgeS003G002082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G002082F00AtanDown ^ 2)) * q11EdgeS003G002082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G002082F00AtanDown ^ 2)) * q11EdgeS003G002082F00AtanH6)) = q11EdgeS003G002082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082F00AtanDown ^ 2) 5 0 q11EdgeS003G002082F00AtanH6 q11EdgeS003G002082F00AtanH5 q11EdgeS003G002082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9e09c918c4185e72 : q11EdgeS003G002082F00AtanH4 = N3.frac (18804447105826404903853) (((9 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS003G002082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082F00AtanH4_exact : hsum (-q11EdgeS003G002082F00AtanDown ^ 2) 4 2 = q11EdgeS003G002082F00AtanH4 := by
  have hBridge1 : q11EdgeS003G002082F00AtanDown = N3.frac (10193718557) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10193718557 : Int) * (10193718557 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (103911898019326162249 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G002082F00AtanDown * q11EdgeS003G002082F00AtanDown) = N3.frac (103911898019326162249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082F00AtanDown ^ 2) = (q11EdgeS003G002082F00AtanDown * q11EdgeS003G002082F00AtanDown) := pow_two q11EdgeS003G002082F00AtanDown
  have hBridge8 : (q11EdgeS003G002082F00AtanDown ^ 2) = N3.frac (103911898019326162249) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082F00AtanDown ^ 2)) = N3.frac (-103911898019326162249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (103911898019326162249) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082F00AtanH4 = N3.frac (18804447105826404903853) (((9 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_9e09c918c4185e72
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-103911898019326162249 : Int) * (1 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (-9446536183575105659 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G002082F00AtanDown ^ 2)) * q11EdgeS003G002082F00AtanH5) = N3.frac (-9446536183575105659) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 74 : Nat) : Int) + (-9446536183575105659 : Int) * 9) * (((9 * 2 ^ 74 : Nat) : Int) : Int) = (18804447105826404903853 : Int) * 9 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G002082F00AtanDown ^ 2)) * q11EdgeS003G002082F00AtanH5)) = N3.frac (18804447105826404903853) (((9 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (18804447105826404903853 : Int) * ((9 * 2 ^ 74 : Nat) : Int) = (18804447105826404903853 : Int) * ((9 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G002082F00AtanDown ^ 2)) * q11EdgeS003G002082F00AtanH5)) = q11EdgeS003G002082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082F00AtanDown ^ 2) 4 1 q11EdgeS003G002082F00AtanH5 q11EdgeS003G002082F00AtanH4 q11EdgeS003G002082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c01d22e0f6ab7f12 : q11EdgeS003G002082F00AtanH3 = N3.frac (3197629268058616607666222745039604430598462125) (((63 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS003G002082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082F00AtanH3_exact : hsum (-q11EdgeS003G002082F00AtanDown ^ 2) 3 3 = q11EdgeS003G002082F00AtanH3 := by
  have hBridge1 : q11EdgeS003G002082F00AtanDown = N3.frac (10193718557) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10193718557 : Int) * (10193718557 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (103911898019326162249 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G002082F00AtanDown * q11EdgeS003G002082F00AtanDown) = N3.frac (103911898019326162249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082F00AtanDown ^ 2) = (q11EdgeS003G002082F00AtanDown * q11EdgeS003G002082F00AtanDown) := pow_two q11EdgeS003G002082F00AtanDown
  have hBridge8 : (q11EdgeS003G002082F00AtanDown ^ 2) = N3.frac (103911898019326162249) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082F00AtanDown ^ 2)) = N3.frac (-103911898019326162249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (103911898019326162249) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082F00AtanH3 = N3.frac (3197629268058616607666222745039604430598462125) (((63 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_c01d22e0f6ab7f12
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082F00AtanH4 = N3.frac (18804447105826404903853) (((9 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_9e09c918c4185e72
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-103911898019326162249 : Int) * (18804447105826404903853 : Int) * (((9 * 2 ^ 148 : Nat) : Int) : Int) = (-1954005789970446387845812317394232323245397 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((9 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G002082F00AtanDown ^ 2)) * q11EdgeS003G002082F00AtanH4) = N3.frac (-1954005789970446387845812317394232323245397) (((9 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 148 : Nat) : Int) + (-1954005789970446387845812317394232323245397 : Int) * 7) * (((63 * 2 ^ 148 : Nat) : Int) : Int) = (3197629268058616607666222745039604430598462125 : Int) * 7 * ((9 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G002082F00AtanDown ^ 2)) * q11EdgeS003G002082F00AtanH4)) = N3.frac (3197629268058616607666222745039604430598462125) (((63 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (3197629268058616607666222745039604430598462125 : Int) * ((63 * 2 ^ 148 : Nat) : Int) = (3197629268058616607666222745039604430598462125 : Int) * ((63 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G002082F00AtanDown ^ 2)) * q11EdgeS003G002082F00AtanH4)) = q11EdgeS003G002082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082F00AtanDown ^ 2) 3 2 q11EdgeS003G002082F00AtanH4 q11EdgeS003G002082F00AtanH3 q11EdgeS003G002082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f098cbe2d4546b3f : q11EdgeS003G002082F00AtanH2 = N3.frac (422957801375591979120987635151908789211983499502782074631393704829527) (((315 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS003G002082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082F00AtanH2_exact : hsum (-q11EdgeS003G002082F00AtanDown ^ 2) 2 4 = q11EdgeS003G002082F00AtanH2 := by
  have hBridge1 : q11EdgeS003G002082F00AtanDown = N3.frac (10193718557) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10193718557 : Int) * (10193718557 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (103911898019326162249 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G002082F00AtanDown * q11EdgeS003G002082F00AtanDown) = N3.frac (103911898019326162249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082F00AtanDown ^ 2) = (q11EdgeS003G002082F00AtanDown * q11EdgeS003G002082F00AtanDown) := pow_two q11EdgeS003G002082F00AtanDown
  have hBridge8 : (q11EdgeS003G002082F00AtanDown ^ 2) = N3.frac (103911898019326162249) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082F00AtanDown ^ 2)) = N3.frac (-103911898019326162249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (103911898019326162249) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082F00AtanH2 = N3.frac (422957801375591979120987635151908789211983499502782074631393704829527) (((315 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_f098cbe2d4546b3f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082F00AtanH3 = N3.frac (3197629268058616607666222745039604430598462125) (((63 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_c01d22e0f6ab7f12
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-103911898019326162249 : Int) * (3197629268058616607666222745039604430598462125 : Int) * (((63 * 2 ^ 222 : Nat) : Int) : Int) = (-332271726406119529003570493730078779560305030446388389197631319125 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((63 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G002082F00AtanDown ^ 2)) * q11EdgeS003G002082F00AtanH3) = N3.frac (-332271726406119529003570493730078779560305030446388389197631319125) (((63 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 222 : Nat) : Int) + (-332271726406119529003570493730078779560305030446388389197631319125 : Int) * 5) * (((315 * 2 ^ 222 : Nat) : Int) : Int) = (422957801375591979120987635151908789211983499502782074631393704829527 : Int) * 5 * ((63 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G002082F00AtanDown ^ 2)) * q11EdgeS003G002082F00AtanH3)) = N3.frac (422957801375591979120987635151908789211983499502782074631393704829527) (((315 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (422957801375591979120987635151908789211983499502782074631393704829527 : Int) * ((315 * 2 ^ 222 : Nat) : Int) = (422957801375591979120987635151908789211983499502782074631393704829527 : Int) * ((315 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G002082F00AtanDown ^ 2)) * q11EdgeS003G002082F00AtanH3)) = q11EdgeS003G002082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082F00AtanDown ^ 2) 2 3 q11EdgeS003G002082F00AtanH3 q11EdgeS003G002082F00AtanH2 q11EdgeS003G002082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ece705af50a54437 : q11EdgeS003G002082F00AtanH1 = N3.frac (13324098246772046016618771627406462593852293598632330569177844351432824221076118480640619057) (((315 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS003G002082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082F00AtanH1_exact : hsum (-q11EdgeS003G002082F00AtanDown ^ 2) 1 5 = q11EdgeS003G002082F00AtanH1 := by
  have hBridge1 : q11EdgeS003G002082F00AtanDown = N3.frac (10193718557) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10193718557 : Int) * (10193718557 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (103911898019326162249 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G002082F00AtanDown * q11EdgeS003G002082F00AtanDown) = N3.frac (103911898019326162249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082F00AtanDown ^ 2) = (q11EdgeS003G002082F00AtanDown * q11EdgeS003G002082F00AtanDown) := pow_two q11EdgeS003G002082F00AtanDown
  have hBridge8 : (q11EdgeS003G002082F00AtanDown ^ 2) = N3.frac (103911898019326162249) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082F00AtanDown ^ 2)) = N3.frac (-103911898019326162249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (103911898019326162249) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082F00AtanH1 = N3.frac (13324098246772046016618771627406462593852293598632330569177844351432824221076118480640619057) (((315 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_ece705af50a54437
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082F00AtanH2 = N3.frac (422957801375591979120987635151908789211983499502782074631393704829527) (((315 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_f098cbe2d4546b3f
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-103911898019326162249 : Int) * (422957801375591979120987635151908789211983499502782074631393704829527 : Int) * (((315 * 2 ^ 296 : Nat) : Int) : Int) = (-43950347923018924517903202780081588047967734800376075621827347455303058620778653687926223 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((315 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G002082F00AtanDown ^ 2)) * q11EdgeS003G002082F00AtanH2) = N3.frac (-43950347923018924517903202780081588047967734800376075621827347455303058620778653687926223) (((315 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 296 : Nat) : Int) + (-43950347923018924517903202780081588047967734800376075621827347455303058620778653687926223 : Int) * 3) * (((315 * 2 ^ 296 : Nat) : Int) : Int) = (13324098246772046016618771627406462593852293598632330569177844351432824221076118480640619057 : Int) * 3 * ((315 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G002082F00AtanDown ^ 2)) * q11EdgeS003G002082F00AtanH2)) = N3.frac (13324098246772046016618771627406462593852293598632330569177844351432824221076118480640619057) (((315 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (13324098246772046016618771627406462593852293598632330569177844351432824221076118480640619057 : Int) * ((315 * 2 ^ 296 : Nat) : Int) = (13324098246772046016618771627406462593852293598632330569177844351432824221076118480640619057 : Int) * ((315 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G002082F00AtanDown ^ 2)) * q11EdgeS003G002082F00AtanH2)) = q11EdgeS003G002082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082F00AtanDown ^ 2) 1 4 q11EdgeS003G002082F00AtanH2 q11EdgeS003G002082F00AtanH1 q11EdgeS003G002082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d3ca7eabd7471a29 : q11EdgeS003G002082F00AtanH0 = N3.frac (756161363161309586628561932196301328673856632945220583005709133166246445818183849513333691825747144694625562479367) (((315 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS003G002082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082F00AtanH0_exact : hsum (-q11EdgeS003G002082F00AtanDown ^ 2) 0 6 = q11EdgeS003G002082F00AtanH0 := by
  have hBridge1 : q11EdgeS003G002082F00AtanDown = N3.frac (10193718557) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10193718557 : Int) * (10193718557 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (103911898019326162249 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G002082F00AtanDown * q11EdgeS003G002082F00AtanDown) = N3.frac (103911898019326162249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082F00AtanDown ^ 2) = (q11EdgeS003G002082F00AtanDown * q11EdgeS003G002082F00AtanDown) := pow_two q11EdgeS003G002082F00AtanDown
  have hBridge8 : (q11EdgeS003G002082F00AtanDown ^ 2) = N3.frac (103911898019326162249) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082F00AtanDown ^ 2)) = N3.frac (-103911898019326162249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (103911898019326162249) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082F00AtanH0 = N3.frac (756161363161309586628561932196301328673856632945220583005709133166246445818183849513333691825747144694625562479367) (((315 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_d3ca7eabd7471a29
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082F00AtanH1 = N3.frac (13324098246772046016618771627406462593852293598632330569177844351432824221076118480640619057) (((315 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_ece705af50a54437
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-103911898019326162249 : Int) * (13324098246772046016618771627406462593852293598632330569177844351432824221076118480640619057 : Int) * (((315 * 2 ^ 370 : Nat) : Int) : Int) = (-1384532338218059359468929104067222876443530030647074489634642611182897322784250010317057093243848155355383379193 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((315 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G002082F00AtanDown ^ 2)) * q11EdgeS003G002082F00AtanH1) = N3.frac (-1384532338218059359468929104067222876443530030647074489634642611182897322784250010317057093243848155355383379193) (((315 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 370 : Nat) : Int) + (-1384532338218059359468929104067222876443530030647074489634642611182897322784250010317057093243848155355383379193 : Int) * 1) * (((315 * 2 ^ 370 : Nat) : Int) : Int) = (756161363161309586628561932196301328673856632945220583005709133166246445818183849513333691825747144694625562479367 : Int) * 1 * ((315 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G002082F00AtanDown ^ 2)) * q11EdgeS003G002082F00AtanH1)) = N3.frac (756161363161309586628561932196301328673856632945220583005709133166246445818183849513333691825747144694625562479367) (((315 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (756161363161309586628561932196301328673856632945220583005709133166246445818183849513333691825747144694625562479367 : Int) * ((315 * 2 ^ 370 : Nat) : Int) = (756161363161309586628561932196301328673856632945220583005709133166246445818183849513333691825747144694625562479367 : Int) * ((315 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G002082F00AtanDown ^ 2)) * q11EdgeS003G002082F00AtanH1)) = q11EdgeS003G002082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082F00AtanDown ^ 2) 0 5 q11EdgeS003G002082F00AtanH1 q11EdgeS003G002082F00AtanH0 q11EdgeS003G002082F00AtanH1_exact hBridge33
theorem q11EdgeS003G002082F00AtanP0_exact : (q11EdgeS003G002082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G002082F00AtanP0 := by
  have hBridge1 : q11EdgeS003G002082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G002082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e2b0d43c3b8766a5 : q11EdgeS003G002082F00AtanP1 = N3.frac (103911898019326162249) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS003G002082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082F00AtanP1_exact : (q11EdgeS003G002082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G002082F00AtanP1 := by
  have hBridge1 : q11EdgeS003G002082F00AtanP1 = N3.frac (103911898019326162249) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_e2b0d43c3b8766a5
  have hBridge2 : q11EdgeS003G002082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G002082F00AtanDown = N3.frac (10193718557) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10193718557 : Int) * (10193718557 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (103911898019326162249 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G002082F00AtanDown * q11EdgeS003G002082F00AtanDown) = N3.frac (103911898019326162249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082F00AtanDown ^ 2) = (q11EdgeS003G002082F00AtanDown * q11EdgeS003G002082F00AtanDown) := pow_two q11EdgeS003G002082F00AtanDown
  have hBridge10 : (q11EdgeS003G002082F00AtanDown ^ 2) = N3.frac (103911898019326162249) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (103911898019326162249 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (103911898019326162249 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082F00AtanP0 * (q11EdgeS003G002082F00AtanDown ^ 2)) = N3.frac (103911898019326162249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (103911898019326162249 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (103911898019326162249 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082F00AtanP0 * (q11EdgeS003G002082F00AtanDown ^ 2)) = q11EdgeS003G002082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082F00AtanDown ^ 2) 0 q11EdgeS003G002082F00AtanP0 q11EdgeS003G002082F00AtanP1 q11EdgeS003G002082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f4865d0f92064c62 : q11EdgeS003G002082F00AtanP2 = N3.frac (10797682549978840401072577751274672738001) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS003G002082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082F00AtanP2_exact : (q11EdgeS003G002082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G002082F00AtanP2 := by
  have hBridge1 : q11EdgeS003G002082F00AtanP2 = N3.frac (10797682549978840401072577751274672738001) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_f4865d0f92064c62
  have hBridge2 : q11EdgeS003G002082F00AtanP1 = N3.frac (103911898019326162249) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_e2b0d43c3b8766a5
  have hBridge3 : q11EdgeS003G002082F00AtanDown = N3.frac (10193718557) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10193718557 : Int) * (10193718557 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (103911898019326162249 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G002082F00AtanDown * q11EdgeS003G002082F00AtanDown) = N3.frac (103911898019326162249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082F00AtanDown ^ 2) = (q11EdgeS003G002082F00AtanDown * q11EdgeS003G002082F00AtanDown) := pow_two q11EdgeS003G002082F00AtanDown
  have hBridge10 : (q11EdgeS003G002082F00AtanDown ^ 2) = N3.frac (103911898019326162249) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (103911898019326162249 : Int) * (103911898019326162249 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (10797682549978840401072577751274672738001 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082F00AtanP1 * (q11EdgeS003G002082F00AtanDown ^ 2)) = N3.frac (10797682549978840401072577751274672738001) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10797682549978840401072577751274672738001 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (10797682549978840401072577751274672738001 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082F00AtanP1 * (q11EdgeS003G002082F00AtanDown ^ 2)) = q11EdgeS003G002082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082F00AtanDown ^ 2) 1 q11EdgeS003G002082F00AtanP1 q11EdgeS003G002082F00AtanP2 q11EdgeS003G002082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1a1ddb1152e2d3cc : q11EdgeS003G002082F00AtanP3 = N3.frac (1122007687978458930788619910995528034780342527796984393924249) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS003G002082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082F00AtanP3_exact : (q11EdgeS003G002082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G002082F00AtanP3 := by
  have hBridge1 : q11EdgeS003G002082F00AtanP3 = N3.frac (1122007687978458930788619910995528034780342527796984393924249) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_1a1ddb1152e2d3cc
  have hBridge2 : q11EdgeS003G002082F00AtanP2 = N3.frac (10797682549978840401072577751274672738001) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_f4865d0f92064c62
  have hBridge3 : q11EdgeS003G002082F00AtanDown = N3.frac (10193718557) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10193718557 : Int) * (10193718557 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (103911898019326162249 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G002082F00AtanDown * q11EdgeS003G002082F00AtanDown) = N3.frac (103911898019326162249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082F00AtanDown ^ 2) = (q11EdgeS003G002082F00AtanDown * q11EdgeS003G002082F00AtanDown) := pow_two q11EdgeS003G002082F00AtanDown
  have hBridge10 : (q11EdgeS003G002082F00AtanDown ^ 2) = N3.frac (103911898019326162249) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10797682549978840401072577751274672738001 : Int) * (103911898019326162249 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (1122007687978458930788619910995528034780342527796984393924249 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082F00AtanP2 * (q11EdgeS003G002082F00AtanDown ^ 2)) = N3.frac (1122007687978458930788619910995528034780342527796984393924249) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1122007687978458930788619910995528034780342527796984393924249 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (1122007687978458930788619910995528034780342527796984393924249 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082F00AtanP2 * (q11EdgeS003G002082F00AtanDown ^ 2)) = q11EdgeS003G002082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082F00AtanDown ^ 2) 2 q11EdgeS003G002082F00AtanP2 q11EdgeS003G002082F00AtanP3 q11EdgeS003G002082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_532fac6164ed3c99 : q11EdgeS003G002082F00AtanP4 = N3.frac (116589948450117553235793195865540317528926919067095421817047694744502965989476001) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS003G002082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082F00AtanP4_exact : (q11EdgeS003G002082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G002082F00AtanP4 := by
  have hBridge1 : q11EdgeS003G002082F00AtanP4 = N3.frac (116589948450117553235793195865540317528926919067095421817047694744502965989476001) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_532fac6164ed3c99
  have hBridge2 : q11EdgeS003G002082F00AtanP3 = N3.frac (1122007687978458930788619910995528034780342527796984393924249) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_1a1ddb1152e2d3cc
  have hBridge3 : q11EdgeS003G002082F00AtanDown = N3.frac (10193718557) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10193718557 : Int) * (10193718557 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (103911898019326162249 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G002082F00AtanDown * q11EdgeS003G002082F00AtanDown) = N3.frac (103911898019326162249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082F00AtanDown ^ 2) = (q11EdgeS003G002082F00AtanDown * q11EdgeS003G002082F00AtanDown) := pow_two q11EdgeS003G002082F00AtanDown
  have hBridge10 : (q11EdgeS003G002082F00AtanDown ^ 2) = N3.frac (103911898019326162249) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1122007687978458930788619910995528034780342527796984393924249 : Int) * (103911898019326162249 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (116589948450117553235793195865540317528926919067095421817047694744502965989476001 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082F00AtanP3 * (q11EdgeS003G002082F00AtanDown ^ 2)) = N3.frac (116589948450117553235793195865540317528926919067095421817047694744502965989476001) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (116589948450117553235793195865540317528926919067095421817047694744502965989476001 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (116589948450117553235793195865540317528926919067095421817047694744502965989476001 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082F00AtanP3 * (q11EdgeS003G002082F00AtanDown ^ 2)) = q11EdgeS003G002082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082F00AtanDown ^ 2) 3 q11EdgeS003G002082F00AtanP3 q11EdgeS003G002082F00AtanP4 q11EdgeS003G002082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3dc4b0f9bf323a9c : q11EdgeS003G002082F00AtanP5 = N3.frac (12115082833427109540196830434831881447461134228169295016874412556627286405399588210934240021817686249) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS003G002082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082F00AtanP5_exact : (q11EdgeS003G002082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G002082F00AtanP5 := by
  have hBridge1 : q11EdgeS003G002082F00AtanP5 = N3.frac (12115082833427109540196830434831881447461134228169295016874412556627286405399588210934240021817686249) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_3dc4b0f9bf323a9c
  have hBridge2 : q11EdgeS003G002082F00AtanP4 = N3.frac (116589948450117553235793195865540317528926919067095421817047694744502965989476001) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_532fac6164ed3c99
  have hBridge3 : q11EdgeS003G002082F00AtanDown = N3.frac (10193718557) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10193718557 : Int) * (10193718557 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (103911898019326162249 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G002082F00AtanDown * q11EdgeS003G002082F00AtanDown) = N3.frac (103911898019326162249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082F00AtanDown ^ 2) = (q11EdgeS003G002082F00AtanDown * q11EdgeS003G002082F00AtanDown) := pow_two q11EdgeS003G002082F00AtanDown
  have hBridge10 : (q11EdgeS003G002082F00AtanDown ^ 2) = N3.frac (103911898019326162249) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (116589948450117553235793195865540317528926919067095421817047694744502965989476001 : Int) * (103911898019326162249 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (12115082833427109540196830434831881447461134228169295016874412556627286405399588210934240021817686249 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082F00AtanP4 * (q11EdgeS003G002082F00AtanDown ^ 2)) = N3.frac (12115082833427109540196830434831881447461134228169295016874412556627286405399588210934240021817686249) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12115082833427109540196830434831881447461134228169295016874412556627286405399588210934240021817686249 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (12115082833427109540196830434831881447461134228169295016874412556627286405399588210934240021817686249 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082F00AtanP4 * (q11EdgeS003G002082F00AtanDown ^ 2)) = q11EdgeS003G002082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082F00AtanDown ^ 2) 4 q11EdgeS003G002082F00AtanP4 q11EdgeS003G002082F00AtanP5 q11EdgeS003G002082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0d4d576a54e08233 : q11EdgeS003G002082F00AtanP6 = N3.frac (1258901251882766853474646903756485844495775900773403359740529418130235898900610496707945665296939946633248506345950214001) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS003G002082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082F00AtanP6_exact : (q11EdgeS003G002082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G002082F00AtanP6 := by
  have hBridge1 : q11EdgeS003G002082F00AtanP6 = N3.frac (1258901251882766853474646903756485844495775900773403359740529418130235898900610496707945665296939946633248506345950214001) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_0d4d576a54e08233
  have hBridge2 : q11EdgeS003G002082F00AtanP5 = N3.frac (12115082833427109540196830434831881447461134228169295016874412556627286405399588210934240021817686249) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_3dc4b0f9bf323a9c
  have hBridge3 : q11EdgeS003G002082F00AtanDown = N3.frac (10193718557) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10193718557 : Int) * (10193718557 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (103911898019326162249 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G002082F00AtanDown * q11EdgeS003G002082F00AtanDown) = N3.frac (103911898019326162249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082F00AtanDown ^ 2) = (q11EdgeS003G002082F00AtanDown * q11EdgeS003G002082F00AtanDown) := pow_two q11EdgeS003G002082F00AtanDown
  have hBridge10 : (q11EdgeS003G002082F00AtanDown ^ 2) = N3.frac (103911898019326162249) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12115082833427109540196830434831881447461134228169295016874412556627286405399588210934240021817686249 : Int) * (103911898019326162249 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (1258901251882766853474646903756485844495775900773403359740529418130235898900610496707945665296939946633248506345950214001 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082F00AtanP5 * (q11EdgeS003G002082F00AtanDown ^ 2)) = N3.frac (1258901251882766853474646903756485844495775900773403359740529418130235898900610496707945665296939946633248506345950214001) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1258901251882766853474646903756485844495775900773403359740529418130235898900610496707945665296939946633248506345950214001 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (1258901251882766853474646903756485844495775900773403359740529418130235898900610496707945665296939946633248506345950214001 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082F00AtanP5 * (q11EdgeS003G002082F00AtanDown ^ 2)) = q11EdgeS003G002082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082F00AtanDown ^ 2) 5 q11EdgeS003G002082F00AtanP5 q11EdgeS003G002082F00AtanP6 q11EdgeS003G002082F00AtanP5_exact hBridge19
def q11EdgeS003G002082F00AtanSeries : QI := ⟨((1892823647656025930077625679086496469881942932371319467317980963021192121389338412345446341162389576484109670505501443308644173748340899491135788993 : Rat) / (4095 * 2 ^ 481)), ((1892823647679287175545134771326989959617195214837351504013322702434316405525241567937329697546896624326443144956008965801877211172022604876573665343 : Rat) / (4095 * 2 ^ 481))⟩
def q11EdgeS003G002082F00AtanShifted : QI := ⟨((1892823647656025930077625679086496469881942932371319467317980963021192121389338412345446341162389576484109670505501443308644173748340899491135788993 : Rat) / (4095 * 2 ^ 481)), ((1892823647679287175545134771326989959617195214837351504013322702434316405525241567937329697546896624326443144956008965801877211172022604876573665343 : Rat) / (4095 * 2 ^ 481))⟩
def q11EdgeS003G002082F00AtanPositive : QI := ⟨((729902563477946089611463495020109226599970489989593647492439370344315763564329311812577181923872336164982314091152229192933312291797978409126180444308592392305149 : Rat) / (78105926513671875 * 2 ^ 481)), ((729902563478389762661301459943508834670541029254769699527117769112840979719640622258144166655340087667710967223990621807531165957209036960781119541790641481418243 : Rat) / (78105926513671875 * 2 ^ 481))⟩
def q11EdgeS003G002082F00AtanValue : QI := ⟨((1645708122505 : Rat) / 1099511627776), ((1645708122507 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_d1da85e52f3e0819 : q11EdgeS003G002082F00AtanSeries.lo = N3.frac (1892823647656025930077625679086496469881942932371319467317980963021192121389338412345446341162389576484109670505501443308644173748340899491135788993) (((4095 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G002082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3f58bcc5dd987eb4 : q11EdgeS003G002082F00AtanSeries.hi = N3.frac (1892823647679287175545134771326989959617195214837351504013322702434316405525241567937329697546896624326443144956008965801877211172022604876573665343) (((4095 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G002082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082F00AtanSeries_exact : atser q11EdgeS003G002082F00AtanRatio = q11EdgeS003G002082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G002082F00AtanRatio q11EdgeS003G002082F00AtanDown q11EdgeS003G002082F00AtanUp q11EdgeS003G002082F00AtanH0 q11EdgeS003G002082F00AtanP6 q11EdgeS003G002082F00AtanSeries
    q11EdgeS003G002082F00AtanDown_exact q11EdgeS003G002082F00AtanUp_exact q11EdgeS003G002082F00AtanH0_exact q11EdgeS003G002082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082F00AtanDown = N3.frac (10193718557) (137438953472) := rfl
  have hBridge5 : q11EdgeS003G002082F00AtanUp = N3.frac (81549748457) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G002082F00AtanH0 = N3.frac (756161363161309586628561932196301328673856632945220583005709133166246445818183849513333691825747144694625562479367) (((315 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_d3ca7eabd7471a29
  have hBridge7 : q11EdgeS003G002082F00AtanP6 = N3.frac (1258901251882766853474646903756485844495775900773403359740529418130235898900610496707945665296939946633248506345950214001) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_0d4d576a54e08233
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (10193718557 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10193718557 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G002082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (10193718557 : Int) * (756161363161309586628561932196301328673856632945220583005709133166246445818183849513333691825747144694625562479367 : Int) * (((315 * 2 ^ 407 : Nat) : Int) : Int) = (7708096119743857717637570834453212620866448560011232621443656027701150560772115754821765073297437879263368694412486317513419 : Int) * 137438953472 * ((315 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G002082F00AtanDown * q11EdgeS003G002082F00AtanH0) = N3.frac (7708096119743857717637570834453212620866448560011232621443656027701150560772115754821765073297437879263368694412486317513419) (((315 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (10193718557 : Int) * (1258901251882766853474646903756485844495775900773403359740529418130235898900610496707945665296939946633248506345950214001 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (12832885052747891662769008071845082762144407107827232480233181434598597925410729118920773137685127649309934972331244958260114916557 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G002082F00AtanDown * q11EdgeS003G002082F00AtanP6) = N3.frac (12832885052747891662769008071845082762144407107827232480233181434598597925410729118920773137685127649309934972331244958260114916557) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (12832885052747891662769008071845082762144407107827232480233181434598597925410729118920773137685127649309934972331244958260114916557 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (12832885052747891662769008071845082762144407107827232480233181434598597925410729118920773137685127649309934972331244958260114916557 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G002082F00AtanDown * q11EdgeS003G002082F00AtanP6) / (13 : Rat)) = N3.frac (12832885052747891662769008071845082762144407107827232480233181434598597925410729118920773137685127649309934972331244958260114916557) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((7708096119743857717637570834453212620866448560011232621443656027701150560772115754821765073297437879263368694412486317513419 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (12832885052747891662769008071845082762144407107827232480233181434598597925410729118920773137685127649309934972331244958260114916557 : Int) * ((315 * 2 ^ 407 : Nat) : Int)) * (((4095 * 2 ^ 481 : Nat) : Int) : Int) = (1892823647656025930077625679086496469881942932371319467317980963021192121389338412345446341162389576484109670505501443308644173748340899491135788993 : Int) * ((315 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G002082F00AtanDown * q11EdgeS003G002082F00AtanH0) - ((q11EdgeS003G002082F00AtanDown * q11EdgeS003G002082F00AtanP6) / (13 : Rat))) = N3.frac (1892823647656025930077625679086496469881942932371319467317980963021192121389338412345446341162389576484109670505501443308644173748340899491135788993) (((4095 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((7708096119743857717637570834453212620866448560011232621443656027701150560772115754821765073297437879263368694412486317513419 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (12832885052747891662769008071845082762144407107827232480233181434598597925410729118920773137685127649309934972331244958260114916557 : Int) * ((315 * 2 ^ 407 : Nat) : Int)) * (((4095 * 2 ^ 481 : Nat) : Int) : Int) = (1892823647656034014795208910258244014357028194773459618294458894177654668293642209462139349921734496571186412135920508567676742432664603363533219903 : Int) * ((315 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G002082F00AtanDown * q11EdgeS003G002082F00AtanH0) + ((q11EdgeS003G002082F00AtanDown * q11EdgeS003G002082F00AtanP6) / (13 : Rat))) = N3.frac (1892823647656034014795208910258244014357028194773459618294458894177654668293642209462139349921734496571186412135920508567676742432664603363533219903) (((4095 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((81549748457 : Int) * 137438953472 - (10193718557 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS003G002082F00AtanUp - q11EdgeS003G002082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((1892823647656034014795208910258244014357028194773459618294458894177654668293642209462139349921734496571186412135920508567676742432664603363533219903 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 481 : Nat) : Int)) * (((4095 * 2 ^ 481 : Nat) : Int) : Int) = (1892823647679287175545134771326989959617195214837351504013322702434316405525241567937329697546896624326443144956008965801877211172022604876573665343 : Int) * ((4095 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G002082F00AtanDown * q11EdgeS003G002082F00AtanH0) + ((q11EdgeS003G002082F00AtanDown * q11EdgeS003G002082F00AtanP6) / (13 : Rat))) + (q11EdgeS003G002082F00AtanUp - q11EdgeS003G002082F00AtanDown)) = N3.frac (1892823647679287175545134771326989959617195214837351504013322702434316405525241567937329697546896624326443144956008965801877211172022604876573665343) (((4095 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G002082F00AtanSeries.lo = N3.frac (1892823647656025930077625679086496469881942932371319467317980963021192121389338412345446341162389576484109670505501443308644173748340899491135788993) (((4095 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d1da85e52f3e0819
  have hBridge52 : q11EdgeS003G002082F00AtanSeries.hi = N3.frac (1892823647679287175545134771326989959617195214837351504013322702434316405525241567937329697546896624326443144956008965801877211172022604876573665343) (((4095 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3f58bcc5dd987eb4
  have hInt53 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (1892823647656025930077625679086496469881942932371319467317980963021192121389338412345446341162389576484109670505501443308644173748340899491135788993 : Int) * ((4095 * 2 ^ 481 : Nat) : Int) = (1892823647656025930077625679086496469881942932371319467317980963021192121389338412345446341162389576484109670505501443308644173748340899491135788993 : Int) * ((4095 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G002082F00AtanDown * q11EdgeS003G002082F00AtanH0) - ((q11EdgeS003G002082F00AtanDown * q11EdgeS003G002082F00AtanP6) / (13 : Rat))) = q11EdgeS003G002082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (1892823647679287175545134771326989959617195214837351504013322702434316405525241567937329697546896624326443144956008965801877211172022604876573665343 : Int) * ((4095 * 2 ^ 481 : Nat) : Int) = (1892823647679287175545134771326989959617195214837351504013322702434316405525241567937329697546896624326443144956008965801877211172022604876573665343 : Int) * ((4095 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G002082F00AtanDown * q11EdgeS003G002082F00AtanH0) + ((q11EdgeS003G002082F00AtanDown * q11EdgeS003G002082F00AtanP6) / (13 : Rat))) + (q11EdgeS003G002082F00AtanUp - q11EdgeS003G002082F00AtanDown)) = q11EdgeS003G002082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e3d106d65f1c0b09 : q11EdgeS003G002082F00AtanShifted.lo = N3.frac (1892823647656025930077625679086496469881942932371319467317980963021192121389338412345446341162389576484109670505501443308644173748340899491135788993) (((4095 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G002082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_af040ed1080219ca : q11EdgeS003G002082F00AtanShifted.hi = N3.frac (1892823647679287175545134771326989959617195214837351504013322702434316405525241567937329697546896624326443144956008965801877211172022604876573665343) (((4095 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G002082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082F00AtanShifted_exact : atanS q11EdgeS003G002082F00AtanReduced = q11EdgeS003G002082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G002082F00AtanReduced q11EdgeS003G002082F00AtanRatio q11EdgeS003G002082F00AtanIndex q11EdgeS003G002082F00AtanSeries q11EdgeS003G002082F00AtanShifted
    q11EdgeS003G002082F00AtanIndex_exact q11EdgeS003G002082F00AtanRatio_exact q11EdgeS003G002082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082F00AtanSeries.lo = N3.frac (1892823647656025930077625679086496469881942932371319467317980963021192121389338412345446341162389576484109670505501443308644173748340899491135788993) (((4095 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d1da85e52f3e0819
  have hBridge5 : q11EdgeS003G002082F00AtanSeries.hi = N3.frac (1892823647679287175545134771326989959617195214837351504013322702434316405525241567937329697546896624326443144956008965801877211172022604876573665343) (((4095 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3f58bcc5dd987eb4
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt8 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt9 : ((0 : Int) * ((4095 * 2 ^ 481 : Nat) : Int) + (1892823647656025930077625679086496469881942932371319467317980963021192121389338412345446341162389576484109670505501443308644173748340899491135788993 : Int) * 1) * (((4095 * 2 ^ 481 : Nat) : Int) : Int) = (1892823647656025930077625679086496469881942932371319467317980963021192121389338412345446341162389576484109670505501443308644173748340899491135788993 : Int) * 1 * ((4095 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G002082F00AtanSeries.lo) = N3.frac (1892823647656025930077625679086496469881942932371319467317980963021192121389338412345446341162389576484109670505501443308644173748340899491135788993) (((4095 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt13 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt14 : ((0 : Int) * ((4095 * 2 ^ 481 : Nat) : Int) + (1892823647679287175545134771326989959617195214837351504013322702434316405525241567937329697546896624326443144956008965801877211172022604876573665343 : Int) * 1) * (((4095 * 2 ^ 481 : Nat) : Int) : Int) = (1892823647679287175545134771326989959617195214837351504013322702434316405525241567937329697546896624326443144956008965801877211172022604876573665343 : Int) * 1 * ((4095 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G002082F00AtanSeries.hi) = N3.frac (1892823647679287175545134771326989959617195214837351504013322702434316405525241567937329697546896624326443144956008965801877211172022604876573665343) (((4095 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G002082F00AtanShifted.lo = N3.frac (1892823647656025930077625679086496469881942932371319467317980963021192121389338412345446341162389576484109670505501443308644173748340899491135788993) (((4095 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e3d106d65f1c0b09
  have hBridge17 : q11EdgeS003G002082F00AtanShifted.hi = N3.frac (1892823647679287175545134771326989959617195214837351504013322702434316405525241567937329697546896624326443144956008965801877211172022604876573665343) (((4095 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_af040ed1080219ca
  have hInt18 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt19 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt20 : (1892823647656025930077625679086496469881942932371319467317980963021192121389338412345446341162389576484109670505501443308644173748340899491135788993 : Int) * ((4095 * 2 ^ 481 : Nat) : Int) = (1892823647656025930077625679086496469881942932371319467317980963021192121389338412345446341162389576484109670505501443308644173748340899491135788993 : Int) * ((4095 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G002082F00AtanSeries.lo) = q11EdgeS003G002082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt23 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt24 : (1892823647679287175545134771326989959617195214837351504013322702434316405525241567937329697546896624326443144956008965801877211172022604876573665343 : Int) * ((4095 * 2 ^ 481 : Nat) : Int) = (1892823647679287175545134771326989959617195214837351504013322702434316405525241567937329697546896624326443144956008965801877211172022604876573665343 : Int) * ((4095 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G002082F00AtanSeries.hi) = q11EdgeS003G002082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G002082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_fb7abf6373caecc4 : q11EdgeS003G002082F00AtanPositive.lo = N3.frac (729902563477946089611463495020109226599970489989593647492439370344315763564329311812577181923872336164982314091152229192933312291797978409126180444308592392305149) (((78105926513671875 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G002082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_147e06e357f63bf5 : q11EdgeS003G002082F00AtanPositive.hi = N3.frac (729902563478389762661301459943508834670541029254769699527117769112840979719640622258144166655340087667710967223990621807531165957209036960781119541790641481418243) (((78105926513671875 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G002082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082F00AtanPositive_exact : atanP q11EdgeS003G002082F00AtanMagnitude = q11EdgeS003G002082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G002082F00AtanMagnitude q11EdgeS003G002082F00AtanReduced q11EdgeS003G002082F00AtanShifted q11EdgeS003G002082F00AtanPositive
    q11EdgeS003G002082F00AtanReduced_exact q11EdgeS003G002082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082F00AtanMagnitude = N3.frac (14547531128927981850909) (1078976769550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1078976769550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1078976769549999999999 rfl
  have hInt7 : (1 : Int) * 1078976769550000000000 < (14547531128927981850909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13468554359377981850908 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G002082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G002082F00AtanShifted.lo = N3.frac (1892823647656025930077625679086496469881942932371319467317980963021192121389338412345446341162389576484109670505501443308644173748340899491135788993) (((4095 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e3d106d65f1c0b09
  have hBridge24 : q11EdgeS003G002082F00AtanShifted.hi = N3.frac (1892823647679287175545134771326989959617195214837351504013322702434316405525241567937329697546896624326443144956008965801877211172022604876573665343) (((4095 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_af040ed1080219ca
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : (((78105926513671875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((4095 * 2 ^ 481 : Nat) : Int) - (1892823647679287175545134771326989959617195214837351504013322702434316405525241567937329697546896624326443144956008965801877211172022604876573665343 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 481 : Nat) : Int) : Int) = (729902563477946089611463495020109226599970489989593647492439370344315763564329311812577181923872336164982314091152229192933312291797978409126180444308592392305149 : Int) * 100000000000000000000 * ((4095 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G002082F00AtanShifted.hi) = N3.frac (729902563477946089611463495020109226599970489989593647492439370344315763564329311812577181923872336164982314091152229192933312291797978409126180444308592392305149) (((78105926513671875 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt42 : (((78105926513671875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((4095 * 2 ^ 481 : Nat) : Int) - (1892823647656025930077625679086496469881942932371319467317980963021192121389338412345446341162389576484109670505501443308644173748340899491135788993 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 481 : Nat) : Int) : Int) = (729902563478389762661301459943508834670541029254769699527117769112840979719640622258144166655340087667710967223990621807531165957209036960781119541790641481418243 : Int) * 200000000000000000000 * ((4095 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G002082F00AtanShifted.lo) = N3.frac (729902563478389762661301459943508834670541029254769699527117769112840979719640622258144166655340087667710967223990621807531165957209036960781119541790641481418243) (((78105926513671875 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G002082F00AtanPositive.lo = N3.frac (729902563477946089611463495020109226599970489989593647492439370344315763564329311812577181923872336164982314091152229192933312291797978409126180444308592392305149) (((78105926513671875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_fb7abf6373caecc4
  have hBridge46 : q11EdgeS003G002082F00AtanPositive.hi = N3.frac (729902563478389762661301459943508834670541029254769699527117769112840979719640622258144166655340087667710967223990621807531165957209036960781119541790641481418243) (((78105926513671875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_147e06e357f63bf5
  have hInt47 : (((78105926513671875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (729902563477946089611463495020109226599970489989593647492439370344315763564329311812577181923872336164982314091152229192933312291797978409126180444308592392305149 : Int) * ((78105926513671875 * 2 ^ 481 : Nat) : Int) = (729902563477946089611463495020109226599970489989593647492439370344315763564329311812577181923872336164982314091152229192933312291797978409126180444308592392305149 : Int) * ((78105926513671875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G002082F00AtanShifted.hi) = q11EdgeS003G002082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (729902563478389762661301459943508834670541029254769699527117769112840979719640622258144166655340087667710967223990621807531165957209036960781119541790641481418243 : Int) * ((78105926513671875 * 2 ^ 481 : Nat) : Int) = (729902563478389762661301459943508834670541029254769699527117769112840979719640622258144166655340087667710967223990621807531165957209036960781119541790641481418243 : Int) * ((78105926513671875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G002082F00AtanShifted.lo) = q11EdgeS003G002082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G002082F00AtanValue_exact : atanI q11EdgeS003G002082F00AtanArgument = q11EdgeS003G002082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G002082F00AtanArgument q11EdgeS003G002082F00AtanMagnitude q11EdgeS003G002082F00AtanPositive q11EdgeS003G002082F00AtanValue
    q11EdgeS003G002082F00AtanMagnitude_exact q11EdgeS003G002082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082F00AtanArgument = N3.frac (14547531128927981850909) (1078976769550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1078976769550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1078976769549999999999 rfl
  have hInt7 : (0 : Int) * 1078976769550000000000 ≤ (14547531128927981850909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14547531128927981850909 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G002082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G002082F00AtanPositive.lo = N3.frac (729902563477946089611463495020109226599970489989593647492439370344315763564329311812577181923872336164982314091152229192933312291797978409126180444308592392305149) (((78105926513671875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_fb7abf6373caecc4
  have hBridge10 : q11EdgeS003G002082F00AtanPositive.hi = N3.frac (729902563478389762661301459943508834670541029254769699527117769112840979719640622258144166655340087667710967223990621807531165957209036960781119541790641481418243) (((78105926513671875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_147e06e357f63bf5
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1645708122505 : Int) * ((78105926513671875 * 2 ^ 481 : Nat) : Int) ≤ (729902563477946089611463495020109226599970489989593647492439370344315763564329311812577181923872336164982314091152229192933312291797978409126180444308592392305149 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 106814360888488309960627034445105035917965976645151419185773101838070143105541945495336249583171715290387134717072232351837427599536283001895336126724353896218624 rfl
  have hInt13 : (729902563477946089611463495020109226599970489989593647492439370344315763564329311812577181923872336164982314091152229192933312291797978409126180444308592392305149 : Int) * 1099511627776 < ((1645708122505 : Int)+1) * ((78105926513671875 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 380839764841796883959799931497392828692343982545715312944973653749160435144081933532703815878749962180754347939107581824983688291221679351973463873275646103781375 rfl
  have hBridge14 : (rdn q11EdgeS003G002082F00AtanPositive.lo) = N3.frac (1645708122505) 1099511627776 := root129_rdn_cert (1645708122505 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1645708122507 : Int)-1) * ((78105926513671875 * 2 ^ 481 : Nat) : Int) < (729902563478389762661301459943508834670541029254769699527117769112840979719640622258144166655340087667710967223990621807531165957209036960781119541790641481418243 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 106983912385886302010494289896047479791499901316807717701420596079430940884945291807541888537101549542468674884755121466977367990145386390658673037400417991917567 rfl
  have hInt17 : (729902563478389762661301459943508834670541029254769699527117769112840979719640622258144166655340087667710967223990621807531165957209036960781119541790641481418243 : Int) * 1099511627776 ≤ (1645708122507 : Int) * ((78105926513671875 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 380670213344398891909932676046450384818810057874059014429326159507799637364678587220498176924820127928672807771424692709843747900612575963210126962599582008082432 rfl
  have hBridge18 : (rup q11EdgeS003G002082F00AtanPositive.hi) = N3.frac (1645708122507) 1099511627776 := root129_rup_cert (1645708122507 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G002082F00AtanValue.lo = N3.frac (1645708122505) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G002082F00AtanValue.hi = N3.frac (1645708122507) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1645708122505 : Int) * 1099511627776 = (1645708122505 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G002082F00AtanPositive.lo) = q11EdgeS003G002082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1645708122507 : Int) * 1099511627776 = (1645708122507 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G002082F00AtanPositive.hi) = q11EdgeS003G002082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G002082F00 : EV := ⟨⟨((548241913437 : Rat) / 1099511627776), ((548241913441 : Rat) / 1099511627776)⟩, ⟨((2335111046631 : Rat) / 2199023255552), ((2335111046633 : Rat) / 2199023255552)⟩, ⟨((1645708122505 : Rat) / 1099511627776), ((1645708122507 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G002082F00AtU_exact : edge q11EdgeS003G002082F00U q11EdgeS003G002082Y = q11EdgeS003G002082F00 := by
  refine q11Edge082_exact q11EdgeS003G002082F00U q11EdgeS003G002082Y q11EdgeS003G002082F00LogArgument q11EdgeS003G002082F00AtanArgument q11EdgeS003G002082F00LogValue q11EdgeS003G002082F00AtanValue q11EdgeS003G002082F00
    q11EdgeS003G002082F00LogArgument_exact q11EdgeS003G002082F00AtanArgument_exact q11EdgeS003G002082F00LogValue_exact q11EdgeS003G002082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082F00U = N3.frac (14547531128927981850909) (5044400025523104205000) := rfl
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
  have hInt18 : (0 : Int) * 5044400025523104205000 ≤ (14547531128927981850909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14547531128927981850909 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G002082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1008880005104620841 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008880005104620840 rfl
  have hInt22 : (0 : Int) * 1008880005104620841 ≤ (215795353910000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 215795353910000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G002082F00LogValue.lo = N3.frac (2335111046631) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G002082F00LogValue.hi = N3.frac (2335111046633) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2335111046631 : Int) * (2199023255552 : Int) = (2335111046631 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082F00LogValue.lo) = N3.frac (2335111046631) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2335111046633 : Int) * (2199023255552 : Int) = (2335111046633 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082F00LogValue.hi) = N3.frac (2335111046633) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G002082F00AtanValue.lo = N3.frac (1645708122505) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G002082F00AtanValue.hi = N3.frac (1645708122507) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2335111046631 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (136087791079 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082F00LogValue.lo) - (1 : Rat)) = N3.frac (136087791079) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11092752966432408500672040796160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14547531128927981850909 : Int) * (136087791079 : Int) * (11092752966432408500672040796160000 : Int) = (1979741376988800207363607718240811 : Int) * 5044400025523104205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G002082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082F00LogValue.lo) - (1 : Rat))) = N3.frac (1979741376988800207363607718240811) (11092752966432408500672040796160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1008880005104620841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8666213255025319141150031872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (215795353910000000 : Int) * (1645708122505 : Int) * (8666213255025319141150031872 : Int) = (2774501302566625865191796875 : Int) * 1008880005104620841 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G002082Y * q11EdgeS003G002082F00AtanValue.lo) = N3.frac (2774501302566625865191796875) (8666213255025319141150031872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11092752966432408500672040796160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8666213255025319141150031872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11092752966432408500672040796160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1979741376988800207363607718240811 : Int) * 8666213255025319141150031872 + (2774501302566625865191796875 : Int) * 11092752966432408500672040796160000) * (11092752966432408500672040796160000 : Int) = (5531103044274081314809107718240811 : Int) * 11092752966432408500672040796160000 * 8666213255025319141150031872 := rfl
  have hBridge57 : ((q11EdgeS003G002082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082F00AtanValue.lo)) = N3.frac (5531103044274081314809107718240811) (11092752966432408500672040796160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2335111046633 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (136087791081 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082F00LogValue.hi) - (1 : Rat)) = N3.frac (136087791081) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11092752966432408500672040796160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (14547531128927981850909 : Int) * (136087791081 : Int) * (11092752966432408500672040796160000 : Int) = (1979741377017895269621463681942629 : Int) * 5044400025523104205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G002082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082F00LogValue.hi) - (1 : Rat))) = N3.frac (1979741377017895269621463681942629) (11092752966432408500672040796160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1008880005104620841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8666213255025319141150031872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (215795353910000000 : Int) * (1645708122507 : Int) * (8666213255025319141150031872 : Int) = (2774501302569997667596640625 : Int) * 1008880005104620841 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G002082Y * q11EdgeS003G002082F00AtanValue.hi) = N3.frac (2774501302569997667596640625) (8666213255025319141150031872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11092752966432408500672040796160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8666213255025319141150031872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11092752966432408500672040796160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1979741377017895269621463681942629 : Int) * 8666213255025319141150031872 + (2774501302569997667596640625 : Int) * 11092752966432408500672040796160000) * (11092752966432408500672040796160000 : Int) = (5531103044307492284145163681942629 : Int) * 11092752966432408500672040796160000 * 8666213255025319141150031872 := rfl
  have hBridge77 : ((q11EdgeS003G002082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082F00AtanValue.hi)) = N3.frac (5531103044307492284145163681942629) (11092752966432408500672040796160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11092752966432408500672040796160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (548241913437 : Int) * 11092752966432408500672040796160000 ≤ (5531103044274081314809107718240811 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5722674795884375498595987762446336 rfl
  have hInt80 : (5531103044274081314809107718240811 : Int) * 1099511627776 < ((548241913437 : Int)+1) * 11092752966432408500672040796160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5370078170548033002076053033713663 rfl
  have hBridge81 : (rdn ((q11EdgeS003G002082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082F00AtanValue.lo))) = N3.frac (548241913437) 1099511627776 := root129_rdn_cert (548241913437 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11092752966432408500672040796160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((548241913441 : Int)-1) * 11092752966432408500672040796160000 < (5531103044307492284145163681942629 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9180165176848064614198145244463103 rfl
  have hInt84 : (5531103044307492284145163681942629 : Int) * 1099511627776 ≤ (548241913441 : Int) * 11092752966432408500672040796160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1912587789584343886473895551696896 rfl
  have hBridge85 : (rup ((q11EdgeS003G002082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082F00AtanValue.hi))) = N3.frac (548241913441) 1099511627776 := root129_rup_cert (548241913441 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G002082F00.g.lo = N3.frac (548241913437) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (548241913437 : Int) * 1099511627776 = (548241913437 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G002082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082F00AtanValue.lo))) = q11EdgeS003G002082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G002082F00.g.hi = N3.frac (548241913441) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (548241913441 : Int) * 1099511627776 = (548241913441 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G002082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082F00AtanValue.hi))) = q11EdgeS003G002082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G002082F00.l.lo = N3.frac (2335111046631) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2335111046631 : Int) * 2199023255552 = (2335111046631 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082F00LogValue.lo) = q11EdgeS003G002082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G002082F00.l.hi = N3.frac (2335111046633) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2335111046633 : Int) * 2199023255552 = (2335111046633 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082F00LogValue.hi) = q11EdgeS003G002082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G002082F00.a.lo = N3.frac (1645708122505) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1645708122505 : Int) * 1099511627776 = (1645708122505 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G002082F00AtanValue.lo = q11EdgeS003G002082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G002082F00.a.hi = N3.frac (1645708122507) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1645708122507 : Int) * 1099511627776 = (1645708122507 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G002082F00AtanValue.hi = q11EdgeS003G002082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G002082F00_exact : edge (q11EdgeS003G002082X + frequencyEdge 0) q11EdgeS003G002082Y = q11EdgeS003G002082F00 := by
  rw [q11EdgeS003G002082F00U_exact]
  exact q11EdgeS003G002082F00AtU_exact

end Li2Lean.P0.Q11Data
end
