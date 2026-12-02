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
def q11EdgeS003G002082F04U : Rat := ((34725131231020398670909 : Rat) / 5044400025523104205000)
def q11EdgeS003G002082F04LogArgument : Rat := ((1206998929880816822216708930223732853682886281 : Rat) / 25445971617497494354832848259288682025000000)
def q11EdgeS003G002082F04AtanArgument : Rat := ((34725131231020398670909 : Rat) / 1078976769550000000000)
theorem q11EdgeS003G002082F04U_exact : q11EdgeS003G002082X + frequencyEdge 4 = q11EdgeS003G002082F04U := by
  have hBridge1 : q11EdgeS003G002082X = N3.frac (12025331116166429748409) (5044400025523104205000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12025331116166429748409 : Int) * 2 + (9 : Int) * 5044400025523104205000) * (5044400025523104205000 : Int) = (34725131231020398670909 : Int) * 5044400025523104205000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G002082X + frequencyEdge 4) = N3.frac (34725131231020398670909) (5044400025523104205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G002082F04U = N3.frac (34725131231020398670909) (5044400025523104205000) := rfl
  have hInt9 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34725131231020398670909 : Int) * 5044400025523104205000 = (34725131231020398670909 : Int) * 5044400025523104205000 := rfl
  have hBridge12 : (q11EdgeS003G002082X + frequencyEdge 4) = q11EdgeS003G002082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G002082F04LogArgument_exact : q11EdgeS003G002082F04U ^ 2 + q11EdgeS003G002082Y ^ 2 = q11EdgeS003G002082F04LogArgument := by
  have hBridge1 : q11EdgeS003G002082F04U = N3.frac (34725131231020398670909) (5044400025523104205000) := rfl
  have hInt2 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25445971617497494354832848259288682025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34725131231020398670909 : Int) * (34725131231020398670909 : Int) * (25445971617497494354832848259288682025000000 : Int) = (1205834739011588268409506430223732853682886281 : Int) * 5044400025523104205000 * 5044400025523104205000 := rfl
  have hBridge6 : (q11EdgeS003G002082F04U * q11EdgeS003G002082F04U) = N3.frac (1205834739011588268409506430223732853682886281) (25445971617497494354832848259288682025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082F04U ^ 2) = (q11EdgeS003G002082F04U * q11EdgeS003G002082F04U) := pow_two q11EdgeS003G002082F04U
  have hBridge8 : (q11EdgeS003G002082F04U ^ 2) = N3.frac (1205834739011588268409506430223732853682886281) (25445971617497494354832848259288682025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1205834739011588268409506430223732853682886281 : Int) * 1017838864699899774193313930371547281 + (46567634769142152288100000000000000 : Int) * 25445971617497494354832848259288682025000000) * (25445971617497494354832848259288682025000000 : Int) = (1206998929880816822216708930223732853682886281 : Int) * 25445971617497494354832848259288682025000000 * 1017838864699899774193313930371547281 := rfl
  have hBridge21 : ((q11EdgeS003G002082F04U ^ 2) + (q11EdgeS003G002082Y ^ 2)) = N3.frac (1206998929880816822216708930223732853682886281) (25445971617497494354832848259288682025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G002082F04LogArgument = N3.frac (1206998929880816822216708930223732853682886281) (25445971617497494354832848259288682025000000) := rfl
  have hInt23 : (25445971617497494354832848259288682025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25445971617497494354832848259288682025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1206998929880816822216708930223732853682886281 : Int) * 25445971617497494354832848259288682025000000 = (1206998929880816822216708930223732853682886281 : Int) * 25445971617497494354832848259288682025000000 := rfl
  have hBridge26 : ((q11EdgeS003G002082F04U ^ 2) + (q11EdgeS003G002082Y ^ 2)) = q11EdgeS003G002082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G002082F04AtanArgument_exact : q11EdgeS003G002082F04U / q11EdgeS003G002082Y = q11EdgeS003G002082F04AtanArgument := by
  have hBridge1 : q11EdgeS003G002082F04U = N3.frac (34725131231020398670909) (5044400025523104205000) := rfl
  have hBridge2 : q11EdgeS003G002082Y = N3.frac (215795353910000000) (1008880005104620841) := rfl
  have hInt3 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1008880005104620841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1078976769550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (215795353910000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34725131231020398670909 : Int) * 1008880005104620841 * (1078976769550000000000 : Int) = (34725131231020398670909 : Int) * 5044400025523104205000 * (215795353910000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G002082F04U / q11EdgeS003G002082Y) = N3.frac (34725131231020398670909) (1078976769550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G002082F04AtanArgument = N3.frac (34725131231020398670909) (1078976769550000000000) := rfl
  have hInt10 : (1078976769550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1078976769550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (34725131231020398670909 : Int) * 1078976769550000000000 = (34725131231020398670909 : Int) * 1078976769550000000000 := rfl
  have hBridge13 : (q11EdgeS003G002082F04U / q11EdgeS003G002082Y) = q11EdgeS003G002082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G002082F04LogK : Int := 6
def q11EdgeS003G002082F04LogDown : Rat := ((814906344795 : Rat) / 1099511627776)
def q11EdgeS003G002082F04LogUp : Rat := ((203726586199 : Rat) / 274877906944)
def q11EdgeS003G002082F04LogY : Rat := ((-284605282981 : Rat) / 1914417972571)
theorem q11EdgeS003G002082F04LogK_exact : logRed q11EdgeS003G002082F04LogArgument = q11EdgeS003G002082F04LogK := by
  have hBridge1 : q11EdgeS003G002082F04LogArgument = N3.frac (1206998929880816822216708930223732853682886281) (25445971617497494354832848259288682025000000) := rfl
  have hInt2 : (25445971617497494354832848259288682025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (7071839703588953300647998197526129111960121 : Int) * 1206998929880816822216708930223732853682886281 + (-335444174929877973606526433504374279779718426 : Int) * 25445971617497494354832848259288682025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G002082F04LogArgument.num = (1206998929880816822216708930223732853682886281 : Int) ∧ q11EdgeS003G002082F04LogArgument.den = (25445971617497494354832848259288682025000000 : Nat) := N3.canonical hInt2 (7071839703588953300647998197526129111960121) (-335444174929877973606526433504374279779718426) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1206998929880816822216708930223732853682886281 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1206998929880816822216708930223732853682886281 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1206998929880816822216708930223732853682886281 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25445971617497494354832848259288682025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25445971617497494354832848259288682025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25445971617497494354832848259288682025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25445971617497494354832848259288682025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (814271091759919819354651144297237824800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1206998929880816822216708930223732853682886281 : Int) * 1 * (814271091759919819354651144297237824800000000 : Int) = (1206998929880816822216708930223732853682886281 : Int) * 25445971617497494354832848259288682025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS003G002082F04LogArgument / pow2z (5 : Int)) = N3.frac (1206998929880816822216708930223732853682886281) (814271091759919819354651144297237824800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (814271091759919819354651144297237824800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 814271091759919819354651144297237824799999999 rfl
  have hInt41 : (4 : Int) * 814271091759919819354651144297237824800000000 < (1206998929880816822216708930223732853682886281 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 363912422602771189231522213482247261848658842 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G002082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS003G002082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G002082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1206998929880816822216708930223732853682886281 : Int) - (Nat.log2 25445971617497494354832848259288682025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G002082F04LogArgument (5) he hBridge42
theorem q11EdgeS003G002082F04LogDown_exact : rdn (q11EdgeS003G002082F04LogArgument / pow2z q11EdgeS003G002082F04LogK) = q11EdgeS003G002082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G002082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS003G002082F04LogK]
  have hBridge8 : pow2z q11EdgeS003G002082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082F04LogArgument = N3.frac (1206998929880816822216708930223732853682886281) (25445971617497494354832848259288682025000000) := rfl
  have hInt10 : (25445971617497494354832848259288682025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1628542183519839638709302288594475649600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1206998929880816822216708930223732853682886281 : Int) * 1 * (1628542183519839638709302288594475649600000000 : Int) = (1206998929880816822216708930223732853682886281 : Int) * 25445971617497494354832848259288682025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082F04LogArgument / pow2z q11EdgeS003G002082F04LogK) = N3.frac (1206998929880816822216708930223732853682886281) (1628542183519839638709302288594475649600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1628542183519839638709302288594475649600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (814906344795 : Int) * 1628542183519839638709302288594475649600000000 ≤ (1206998929880816822216708930223732853682886281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 526382526826316932639744174670727504208941056 rfl
  have hInt18 : (1206998929880816822216708930223732853682886281 : Int) * 1099511627776 < ((814906344795 : Int)+1) * 1628542183519839638709302288594475649600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1102159656693522706069558113923748145391058943 rfl
  have hBridge19 : (rdn (q11EdgeS003G002082F04LogArgument / pow2z q11EdgeS003G002082F04LogK)) = N3.frac (814906344795) 1099511627776 := root129_rdn_cert (814906344795 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G002082F04LogDown = N3.frac (814906344795) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (814906344795 : Int) * 1099511627776 = (814906344795 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G002082F04LogArgument / pow2z q11EdgeS003G002082F04LogK)) = q11EdgeS003G002082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G002082F04LogUp_exact : rup (q11EdgeS003G002082F04LogArgument / pow2z q11EdgeS003G002082F04LogK) = q11EdgeS003G002082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G002082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS003G002082F04LogK]
  have hBridge8 : pow2z q11EdgeS003G002082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082F04LogArgument = N3.frac (1206998929880816822216708930223732853682886281) (25445971617497494354832848259288682025000000) := rfl
  have hInt10 : (25445971617497494354832848259288682025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1628542183519839638709302288594475649600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1206998929880816822216708930223732853682886281 : Int) * 1 * (1628542183519839638709302288594475649600000000 : Int) = (1206998929880816822216708930223732853682886281 : Int) * 25445971617497494354832848259288682025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082F04LogArgument / pow2z q11EdgeS003G002082F04LogK) = N3.frac (1206998929880816822216708930223732853682886281) (1628542183519839638709302288594475649600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1628542183519839638709302288594475649600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((814906344796 : Int)-1) * 1628542183519839638709302288594475649600000000 < (1206998929880816822216708930223732853682886281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 526382526826316932639744174670727504208941055 rfl
  have hInt18 : (1206998929880816822216708930223732853682886281 : Int) * 1099511627776 ≤ (814906344796 : Int) * 1628542183519839638709302288594475649600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1102159656693522706069558113923748145391058944 rfl
  have hBridge19 : (rup (q11EdgeS003G002082F04LogArgument / pow2z q11EdgeS003G002082F04LogK)) = N3.frac (814906344796) 1099511627776 := root129_rup_cert (814906344796 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G002082F04LogUp = N3.frac (203726586199) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (814906344796 : Int) * 274877906944 = (203726586199 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G002082F04LogArgument / pow2z q11EdgeS003G002082F04LogK)) = q11EdgeS003G002082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G002082F04LogY_exact : logCoordinate q11EdgeS003G002082F04LogDown = q11EdgeS003G002082F04LogY := by
  have hBridge1 : q11EdgeS003G002082F04LogDown = N3.frac (814906344795) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((814906344795 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-284605282981 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G002082F04LogDown - (1 : Rat)) = N3.frac (-284605282981) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((814906344795 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1914417972571 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G002082F04LogDown + (1 : Rat)) = N3.frac (1914417972571) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1914417972571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1914417972571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-284605282981 : Int) * 1099511627776 * (1914417972571 : Int) = (-284605282981 : Int) * 1099511627776 * (1914417972571 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G002082F04LogDown - (1 : Rat)) / (q11EdgeS003G002082F04LogDown + (1 : Rat))) = N3.frac (-284605282981) (1914417972571) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G002082F04LogDown = ((q11EdgeS003G002082F04LogDown - (1 : Rat)) / (q11EdgeS003G002082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G002082F04LogDown = N3.frac (-284605282981) (1914417972571) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G002082F04LogY = N3.frac (-284605282981) (1914417972571) := rfl
  have hInt23 : (1914417972571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1914417972571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-284605282981 : Int) * 1914417972571 = (-284605282981 : Int) * 1914417972571 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G002082F04LogDown = q11EdgeS003G002082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G002082F04LogH0 : Rat := ((2308348523124577086792583231162640917618572667461186592187458950609058758634048457242721551281291763669640585199409871864463628 : Rat) / 2291241499770699395031657146276015709934933532113596367616461980548815228497595856349067042097134552944056923657456991805486465)
def q11EdgeS003G002082F04LogH1 : Rat := ((211197383489482837647137997646405503051666252687507626653246324978276644135412933853842641677045937283 : Rat) / 625168865444077065033893508982714613714913861722104110170951630301734987442196397168131915067042261865)
def q11EdgeS003G002082F04LogH2 : Rat := ((34663652869999922977372309984597776933030199725574857212823512805925481278048 : Rat) / 170578313268046273194505135215625075869812559507651792327866373976905097061265)
def q11EdgeS003G002082F04LogH3 : Rat := ((1353059471369821062493585864290461734434092657944319 : Rat) / 9308512488606817205428527176306891694042557598264933)
def q11EdgeS003G002082F04LogH4 : Rat := ((41043959414637694986067700 : Rat) / 362834621196582952726654059)
def q11EdgeS003G002082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G002082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G002082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G002082F04LogP1 : Rat := ((81000167100695088246361 : Rat) / 3664996173702858108350041)
def q11EdgeS003G002082F04LogP2 : Rat := ((6561027070340526938209457081516429210229742321 : Rat) / 13432196953256590484023848739259583974087384701681)
def q11EdgeS003G002082F04LogP3 : Rat := ((531444289049766628697667444667697779552027305197291026891828795943881 : Rat) / 49228950438108592552526734549963946859974764648672955938778174307909118921)
def q11EdgeS003G002082F04LogP4 : Rat := ((43047076217741197819428889079311284797378404914715223869300699657056165392727974354058467041 : Rat) / 180423914991075632044413711106122543640667781160780406975743616248696966072783953006675877364225761)
def q11EdgeS003G002082F04LogP5 : Rat := ((3486820366833394524647053679780429645148021304818841977009566021091483843284216571625764858046512832678792606687801 : Rat) / 661252958086781932188068440483698617585839403207387119081230008816396891341297505439846188195421227400882229049771137606201)
def q11EdgeS003G002082F04LogP6 : Rat := ((282433032363611902210794459511674472301527440810259311007304801915482669217493886938055862810756407465221432472994443098524535597701342161 : Rat) / 2423489561237752186616560846002779020915418591921630675090761311123971883274781066232809292625425694294911004007255928753960042018486022706520204241)
theorem q11EdgeS003G002082F04LogH6_exact : hsum (q11EdgeS003G002082F04LogY ^ 2) 6 0 = q11EdgeS003G002082F04LogH6 := by
  have hBridge1 : q11EdgeS003G002082F04LogY = N3.frac (-284605282981) (1914417972571) := rfl
  have hInt2 : (1914417972571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1914417972571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3664996173702858108350041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-284605282981 : Int) * (-284605282981 : Int) * (3664996173702858108350041 : Int) = (81000167100695088246361 : Int) * 1914417972571 * 1914417972571 := rfl
  have hBridge6 : (q11EdgeS003G002082F04LogY * q11EdgeS003G002082F04LogY) = N3.frac (81000167100695088246361) (3664996173702858108350041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082F04LogY ^ 2) = (q11EdgeS003G002082F04LogY * q11EdgeS003G002082F04LogY) := pow_two q11EdgeS003G002082F04LogY
  have hBridge8 : (q11EdgeS003G002082F04LogY ^ 2) = N3.frac (81000167100695088246361) (3664996173702858108350041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G002082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G002082F04LogH5_exact : hsum (q11EdgeS003G002082F04LogY ^ 2) 5 1 = q11EdgeS003G002082F04LogH5 := by
  have hBridge1 : q11EdgeS003G002082F04LogY = N3.frac (-284605282981) (1914417972571) := rfl
  have hInt2 : (1914417972571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1914417972571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3664996173702858108350041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-284605282981 : Int) * (-284605282981 : Int) * (3664996173702858108350041 : Int) = (81000167100695088246361 : Int) * 1914417972571 * 1914417972571 := rfl
  have hBridge6 : (q11EdgeS003G002082F04LogY * q11EdgeS003G002082F04LogY) = N3.frac (81000167100695088246361) (3664996173702858108350041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082F04LogY ^ 2) = (q11EdgeS003G002082F04LogY * q11EdgeS003G002082F04LogY) := pow_two q11EdgeS003G002082F04LogY
  have hBridge8 : (q11EdgeS003G002082F04LogY ^ 2) = N3.frac (81000167100695088246361) (3664996173702858108350041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3664996173702858108350041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (81000167100695088246361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3664996173702858108350041 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G002082F04LogY ^ 2) * q11EdgeS003G002082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G002082F04LogY ^ 2) * q11EdgeS003G002082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G002082F04LogY ^ 2) * q11EdgeS003G002082F04LogH6)) = q11EdgeS003G002082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082F04LogY ^ 2) 5 0 q11EdgeS003G002082F04LogH6 q11EdgeS003G002082F04LogH5 q11EdgeS003G002082F04LogH6_exact hBridge32
theorem q11EdgeS003G002082F04LogH4_exact : hsum (q11EdgeS003G002082F04LogY ^ 2) 4 2 = q11EdgeS003G002082F04LogH4 := by
  have hBridge1 : q11EdgeS003G002082F04LogY = N3.frac (-284605282981) (1914417972571) := rfl
  have hInt2 : (1914417972571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1914417972571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3664996173702858108350041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-284605282981 : Int) * (-284605282981 : Int) * (3664996173702858108350041 : Int) = (81000167100695088246361 : Int) * 1914417972571 * 1914417972571 := rfl
  have hBridge6 : (q11EdgeS003G002082F04LogY * q11EdgeS003G002082F04LogY) = N3.frac (81000167100695088246361) (3664996173702858108350041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082F04LogY ^ 2) = (q11EdgeS003G002082F04LogY * q11EdgeS003G002082F04LogY) := pow_two q11EdgeS003G002082F04LogY
  have hBridge8 : (q11EdgeS003G002082F04LogY ^ 2) = N3.frac (81000167100695088246361) (3664996173702858108350041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082F04LogH4 = N3.frac (41043959414637694986067700) (362834621196582952726654059) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3664996173702858108350041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40314957910731439191850451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (81000167100695088246361 : Int) * (1 : Int) * (40314957910731439191850451 : Int) = (81000167100695088246361 : Int) * 3664996173702858108350041 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G002082F04LogY ^ 2) * q11EdgeS003G002082F04LogH5) = N3.frac (81000167100695088246361) (40314957910731439191850451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40314957910731439191850451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (362834621196582952726654059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40314957910731439191850451 + (81000167100695088246361 : Int) * 9) * (362834621196582952726654059 : Int) = (41043959414637694986067700 : Int) * 9 * 40314957910731439191850451 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G002082F04LogY ^ 2) * q11EdgeS003G002082F04LogH5)) = N3.frac (41043959414637694986067700) (362834621196582952726654059) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (362834621196582952726654059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (362834621196582952726654059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41043959414637694986067700 : Int) * 362834621196582952726654059 = (41043959414637694986067700 : Int) * 362834621196582952726654059 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G002082F04LogY ^ 2) * q11EdgeS003G002082F04LogH5)) = q11EdgeS003G002082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082F04LogY ^ 2) 4 1 q11EdgeS003G002082F04LogH5 q11EdgeS003G002082F04LogH4 q11EdgeS003G002082F04LogH5_exact hBridge32
theorem q11EdgeS003G002082F04LogH3_exact : hsum (q11EdgeS003G002082F04LogY ^ 2) 3 3 = q11EdgeS003G002082F04LogH3 := by
  have hBridge1 : q11EdgeS003G002082F04LogY = N3.frac (-284605282981) (1914417972571) := rfl
  have hInt2 : (1914417972571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1914417972571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3664996173702858108350041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-284605282981 : Int) * (-284605282981 : Int) * (3664996173702858108350041 : Int) = (81000167100695088246361 : Int) * 1914417972571 * 1914417972571 := rfl
  have hBridge6 : (q11EdgeS003G002082F04LogY * q11EdgeS003G002082F04LogY) = N3.frac (81000167100695088246361) (3664996173702858108350041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082F04LogY ^ 2) = (q11EdgeS003G002082F04LogY * q11EdgeS003G002082F04LogY) := pow_two q11EdgeS003G002082F04LogY
  have hBridge8 : (q11EdgeS003G002082F04LogY ^ 2) = N3.frac (81000167100695088246361) (3664996173702858108350041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082F04LogH3 = N3.frac (1353059471369821062493585864290461734434092657944319) (9308512488606817205428527176306891694042557598264933) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082F04LogH4 = N3.frac (41043959414637694986067700) (362834621196582952726654059) := rfl
  have hInt19 : (3664996173702858108350041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (362834621196582952726654059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1329787498372402457918361025186698813434651085466419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (81000167100695088246361 : Int) * (41043959414637694986067700 : Int) * (1329787498372402457918361025186698813434651085466419 : Int) = (3324567571059800653603548443394702999920224639700 : Int) * 3664996173702858108350041 * 362834621196582952726654059 := rfl
  have hBridge23 : ((q11EdgeS003G002082F04LogY ^ 2) * q11EdgeS003G002082F04LogH4) = N3.frac (3324567571059800653603548443394702999920224639700) (1329787498372402457918361025186698813434651085466419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1329787498372402457918361025186698813434651085466419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9308512488606817205428527176306891694042557598264933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1329787498372402457918361025186698813434651085466419 + (3324567571059800653603548443394702999920224639700 : Int) * 7) * (9308512488606817205428527176306891694042557598264933 : Int) = (1353059471369821062493585864290461734434092657944319 : Int) * 7 * 1329787498372402457918361025186698813434651085466419 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G002082F04LogY ^ 2) * q11EdgeS003G002082F04LogH4)) = N3.frac (1353059471369821062493585864290461734434092657944319) (9308512488606817205428527176306891694042557598264933) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9308512488606817205428527176306891694042557598264933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9308512488606817205428527176306891694042557598264933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1353059471369821062493585864290461734434092657944319 : Int) * 9308512488606817205428527176306891694042557598264933 = (1353059471369821062493585864290461734434092657944319 : Int) * 9308512488606817205428527176306891694042557598264933 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G002082F04LogY ^ 2) * q11EdgeS003G002082F04LogH4)) = q11EdgeS003G002082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082F04LogY ^ 2) 3 2 q11EdgeS003G002082F04LogH4 q11EdgeS003G002082F04LogH3 q11EdgeS003G002082F04LogH4_exact hBridge32
theorem q11EdgeS003G002082F04LogH2_exact : hsum (q11EdgeS003G002082F04LogY ^ 2) 2 4 = q11EdgeS003G002082F04LogH2 := by
  have hBridge1 : q11EdgeS003G002082F04LogY = N3.frac (-284605282981) (1914417972571) := rfl
  have hInt2 : (1914417972571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1914417972571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3664996173702858108350041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-284605282981 : Int) * (-284605282981 : Int) * (3664996173702858108350041 : Int) = (81000167100695088246361 : Int) * 1914417972571 * 1914417972571 := rfl
  have hBridge6 : (q11EdgeS003G002082F04LogY * q11EdgeS003G002082F04LogY) = N3.frac (81000167100695088246361) (3664996173702858108350041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082F04LogY ^ 2) = (q11EdgeS003G002082F04LogY * q11EdgeS003G002082F04LogY) := pow_two q11EdgeS003G002082F04LogY
  have hBridge8 : (q11EdgeS003G002082F04LogY ^ 2) = N3.frac (81000167100695088246361) (3664996173702858108350041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082F04LogH2 = N3.frac (34663652869999922977372309984597776933030199725574857212823512805925481278048) (170578313268046273194505135215625075869812559507651792327866373976905097061265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082F04LogH3 = N3.frac (1353059471369821062493585864290461734434092657944319) (9308512488606817205428527176306891694042557598264933) := rfl
  have hInt19 : (3664996173702858108350041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9308512488606817205428527176306891694042557598264933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34115662653609254638901027043125015173962511901530358465573274795381019412253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (81000167100695088246361 : Int) * (1353059471369821062493585864290461734434092657944319 : Int) * (34115662653609254638901027043125015173962511901530358465573274795381019412253 : Int) = (109598043278133667694256588294552351813537564808899749450047602108892373159 : Int) * 3664996173702858108350041 * 9308512488606817205428527176306891694042557598264933 := rfl
  have hBridge23 : ((q11EdgeS003G002082F04LogY ^ 2) * q11EdgeS003G002082F04LogH3) = N3.frac (109598043278133667694256588294552351813537564808899749450047602108892373159) (34115662653609254638901027043125015173962511901530358465573274795381019412253) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34115662653609254638901027043125015173962511901530358465573274795381019412253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (170578313268046273194505135215625075869812559507651792327866373976905097061265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 34115662653609254638901027043125015173962511901530358465573274795381019412253 + (109598043278133667694256588294552351813537564808899749450047602108892373159 : Int) * 5) * (170578313268046273194505135215625075869812559507651792327866373976905097061265 : Int) = (34663652869999922977372309984597776933030199725574857212823512805925481278048 : Int) * 5 * 34115662653609254638901027043125015173962511901530358465573274795381019412253 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G002082F04LogY ^ 2) * q11EdgeS003G002082F04LogH3)) = N3.frac (34663652869999922977372309984597776933030199725574857212823512805925481278048) (170578313268046273194505135215625075869812559507651792327866373976905097061265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (170578313268046273194505135215625075869812559507651792327866373976905097061265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (170578313268046273194505135215625075869812559507651792327866373976905097061265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (34663652869999922977372309984597776933030199725574857212823512805925481278048 : Int) * 170578313268046273194505135215625075869812559507651792327866373976905097061265 = (34663652869999922977372309984597776933030199725574857212823512805925481278048 : Int) * 170578313268046273194505135215625075869812559507651792327866373976905097061265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G002082F04LogY ^ 2) * q11EdgeS003G002082F04LogH3)) = q11EdgeS003G002082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082F04LogY ^ 2) 2 3 q11EdgeS003G002082F04LogH3 q11EdgeS003G002082F04LogH2 q11EdgeS003G002082F04LogH3_exact hBridge32
theorem q11EdgeS003G002082F04LogH1_exact : hsum (q11EdgeS003G002082F04LogY ^ 2) 1 5 = q11EdgeS003G002082F04LogH1 := by
  have hBridge1 : q11EdgeS003G002082F04LogY = N3.frac (-284605282981) (1914417972571) := rfl
  have hInt2 : (1914417972571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1914417972571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3664996173702858108350041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-284605282981 : Int) * (-284605282981 : Int) * (3664996173702858108350041 : Int) = (81000167100695088246361 : Int) * 1914417972571 * 1914417972571 := rfl
  have hBridge6 : (q11EdgeS003G002082F04LogY * q11EdgeS003G002082F04LogY) = N3.frac (81000167100695088246361) (3664996173702858108350041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082F04LogY ^ 2) = (q11EdgeS003G002082F04LogY * q11EdgeS003G002082F04LogY) := pow_two q11EdgeS003G002082F04LogY
  have hBridge8 : (q11EdgeS003G002082F04LogY ^ 2) = N3.frac (81000167100695088246361) (3664996173702858108350041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082F04LogH1 = N3.frac (211197383489482837647137997646405503051666252687507626653246324978276644135412933853842641677045937283) (625168865444077065033893508982714613714913861722104110170951630301734987442196397168131915067042261865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082F04LogH2 = N3.frac (34663652869999922977372309984597776933030199725574857212823512805925481278048) (170578313268046273194505135215625075869812559507651792327866373976905097061265) := rfl
  have hInt19 : (3664996173702858108350041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (170578313268046273194505135215625075869812559507651792327866373976905097061265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (625168865444077065033893508982714613714913861722104110170951630301734987442196397168131915067042261865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (81000167100695088246361 : Int) * (34663652869999922977372309984597776933030199725574857212823512805925481278048 : Int) * (625168865444077065033893508982714613714913861722104110170951630301734987442196397168131915067042261865 : Int) = (2807761674790482635840161318833965146694965446806256596262448211031648321347468131132003321365183328 : Int) * 3664996173702858108350041 * 170578313268046273194505135215625075869812559507651792327866373976905097061265 := rfl
  have hBridge23 : ((q11EdgeS003G002082F04LogY ^ 2) * q11EdgeS003G002082F04LogH2) = N3.frac (2807761674790482635840161318833965146694965446806256596262448211031648321347468131132003321365183328) (625168865444077065033893508982714613714913861722104110170951630301734987442196397168131915067042261865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (625168865444077065033893508982714613714913861722104110170951630301734987442196397168131915067042261865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (625168865444077065033893508982714613714913861722104110170951630301734987442196397168131915067042261865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 625168865444077065033893508982714613714913861722104110170951630301734987442196397168131915067042261865 + (2807761674790482635840161318833965146694965446806256596262448211031648321347468131132003321365183328 : Int) * 3) * (625168865444077065033893508982714613714913861722104110170951630301734987442196397168131915067042261865 : Int) = (211197383489482837647137997646405503051666252687507626653246324978276644135412933853842641677045937283 : Int) * 3 * 625168865444077065033893508982714613714913861722104110170951630301734987442196397168131915067042261865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G002082F04LogY ^ 2) * q11EdgeS003G002082F04LogH2)) = N3.frac (211197383489482837647137997646405503051666252687507626653246324978276644135412933853842641677045937283) (625168865444077065033893508982714613714913861722104110170951630301734987442196397168131915067042261865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (625168865444077065033893508982714613714913861722104110170951630301734987442196397168131915067042261865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (625168865444077065033893508982714613714913861722104110170951630301734987442196397168131915067042261865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (211197383489482837647137997646405503051666252687507626653246324978276644135412933853842641677045937283 : Int) * 625168865444077065033893508982714613714913861722104110170951630301734987442196397168131915067042261865 = (211197383489482837647137997646405503051666252687507626653246324978276644135412933853842641677045937283 : Int) * 625168865444077065033893508982714613714913861722104110170951630301734987442196397168131915067042261865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G002082F04LogY ^ 2) * q11EdgeS003G002082F04LogH2)) = q11EdgeS003G002082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082F04LogY ^ 2) 1 4 q11EdgeS003G002082F04LogH2 q11EdgeS003G002082F04LogH1 q11EdgeS003G002082F04LogH2_exact hBridge32
theorem q11EdgeS003G002082F04LogH0_exact : hsum (q11EdgeS003G002082F04LogY ^ 2) 0 6 = q11EdgeS003G002082F04LogH0 := by
  have hBridge1 : q11EdgeS003G002082F04LogY = N3.frac (-284605282981) (1914417972571) := rfl
  have hInt2 : (1914417972571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1914417972571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3664996173702858108350041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-284605282981 : Int) * (-284605282981 : Int) * (3664996173702858108350041 : Int) = (81000167100695088246361 : Int) * 1914417972571 * 1914417972571 := rfl
  have hBridge6 : (q11EdgeS003G002082F04LogY * q11EdgeS003G002082F04LogY) = N3.frac (81000167100695088246361) (3664996173702858108350041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082F04LogY ^ 2) = (q11EdgeS003G002082F04LogY * q11EdgeS003G002082F04LogY) := pow_two q11EdgeS003G002082F04LogY
  have hBridge8 : (q11EdgeS003G002082F04LogY ^ 2) = N3.frac (81000167100695088246361) (3664996173702858108350041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082F04LogH0 = N3.frac (2308348523124577086792583231162640917618572667461186592187458950609058758634048457242721551281291763669640585199409871864463628) (2291241499770699395031657146276015709934933532113596367616461980548815228497595856349067042097134552944056923657456991805486465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082F04LogH1 = N3.frac (211197383489482837647137997646405503051666252687507626653246324978276644135412933853842641677045937283) (625168865444077065033893508982714613714913861722104110170951630301734987442196397168131915067042261865) := rfl
  have hInt19 : (3664996173702858108350041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (625168865444077065033893508982714613714913861722104110170951630301734987442196397168131915067042261865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2291241499770699395031657146276015709934933532113596367616461980548815228497595856349067042097134552944056923657456991805486465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (81000167100695088246361 : Int) * (211197383489482837647137997646405503051666252687507626653246324978276644135412933853842641677045937283 : Int) * (2291241499770699395031657146276015709934933532113596367616461980548815228497595856349067042097134552944056923657456991805486465 : Int) = (17107023353877691760926084886625207683639135347590224570996970060243530136452600893654509184157210725583661541952880058977163 : Int) * 3664996173702858108350041 * 625168865444077065033893508982714613714913861722104110170951630301734987442196397168131915067042261865 := rfl
  have hBridge23 : ((q11EdgeS003G002082F04LogY ^ 2) * q11EdgeS003G002082F04LogH1) = N3.frac (17107023353877691760926084886625207683639135347590224570996970060243530136452600893654509184157210725583661541952880058977163) (2291241499770699395031657146276015709934933532113596367616461980548815228497595856349067042097134552944056923657456991805486465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2291241499770699395031657146276015709934933532113596367616461980548815228497595856349067042097134552944056923657456991805486465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2291241499770699395031657146276015709934933532113596367616461980548815228497595856349067042097134552944056923657456991805486465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2291241499770699395031657146276015709934933532113596367616461980548815228497595856349067042097134552944056923657456991805486465 + (17107023353877691760926084886625207683639135347590224570996970060243530136452600893654509184157210725583661541952880058977163 : Int) * 1) * (2291241499770699395031657146276015709934933532113596367616461980548815228497595856349067042097134552944056923657456991805486465 : Int) = (2308348523124577086792583231162640917618572667461186592187458950609058758634048457242721551281291763669640585199409871864463628 : Int) * 1 * 2291241499770699395031657146276015709934933532113596367616461980548815228497595856349067042097134552944056923657456991805486465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G002082F04LogY ^ 2) * q11EdgeS003G002082F04LogH1)) = N3.frac (2308348523124577086792583231162640917618572667461186592187458950609058758634048457242721551281291763669640585199409871864463628) (2291241499770699395031657146276015709934933532113596367616461980548815228497595856349067042097134552944056923657456991805486465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2291241499770699395031657146276015709934933532113596367616461980548815228497595856349067042097134552944056923657456991805486465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2291241499770699395031657146276015709934933532113596367616461980548815228497595856349067042097134552944056923657456991805486465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2308348523124577086792583231162640917618572667461186592187458950609058758634048457242721551281291763669640585199409871864463628 : Int) * 2291241499770699395031657146276015709934933532113596367616461980548815228497595856349067042097134552944056923657456991805486465 = (2308348523124577086792583231162640917618572667461186592187458950609058758634048457242721551281291763669640585199409871864463628 : Int) * 2291241499770699395031657146276015709934933532113596367616461980548815228497595856349067042097134552944056923657456991805486465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G002082F04LogY ^ 2) * q11EdgeS003G002082F04LogH1)) = q11EdgeS003G002082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082F04LogY ^ 2) 0 5 q11EdgeS003G002082F04LogH1 q11EdgeS003G002082F04LogH0 q11EdgeS003G002082F04LogH1_exact hBridge32
theorem q11EdgeS003G002082F04LogP0_exact : (q11EdgeS003G002082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G002082F04LogP0 := by
  have hBridge1 : q11EdgeS003G002082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G002082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G002082F04LogP1_exact : (q11EdgeS003G002082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G002082F04LogP1 := by
  have hBridge1 : q11EdgeS003G002082F04LogP1 = N3.frac (81000167100695088246361) (3664996173702858108350041) := rfl
  have hBridge2 : q11EdgeS003G002082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G002082F04LogY = N3.frac (-284605282981) (1914417972571) := rfl
  have hInt4 : (1914417972571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1914417972571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3664996173702858108350041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-284605282981 : Int) * (-284605282981 : Int) * (3664996173702858108350041 : Int) = (81000167100695088246361 : Int) * 1914417972571 * 1914417972571 := rfl
  have hBridge8 : (q11EdgeS003G002082F04LogY * q11EdgeS003G002082F04LogY) = N3.frac (81000167100695088246361) (3664996173702858108350041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082F04LogY ^ 2) = (q11EdgeS003G002082F04LogY * q11EdgeS003G002082F04LogY) := pow_two q11EdgeS003G002082F04LogY
  have hBridge10 : (q11EdgeS003G002082F04LogY ^ 2) = N3.frac (81000167100695088246361) (3664996173702858108350041) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3664996173702858108350041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3664996173702858108350041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (81000167100695088246361 : Int) * (3664996173702858108350041 : Int) = (81000167100695088246361 : Int) * 1 * 3664996173702858108350041 := rfl
  have hBridge15 : (q11EdgeS003G002082F04LogP0 * (q11EdgeS003G002082F04LogY ^ 2)) = N3.frac (81000167100695088246361) (3664996173702858108350041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3664996173702858108350041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3664996173702858108350041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (81000167100695088246361 : Int) * 3664996173702858108350041 = (81000167100695088246361 : Int) * 3664996173702858108350041 := rfl
  have hBridge19 : (q11EdgeS003G002082F04LogP0 * (q11EdgeS003G002082F04LogY ^ 2)) = q11EdgeS003G002082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082F04LogY ^ 2) 0 q11EdgeS003G002082F04LogP0 q11EdgeS003G002082F04LogP1 q11EdgeS003G002082F04LogP0_exact hBridge19
theorem q11EdgeS003G002082F04LogP2_exact : (q11EdgeS003G002082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G002082F04LogP2 := by
  have hBridge1 : q11EdgeS003G002082F04LogP2 = N3.frac (6561027070340526938209457081516429210229742321) (13432196953256590484023848739259583974087384701681) := rfl
  have hBridge2 : q11EdgeS003G002082F04LogP1 = N3.frac (81000167100695088246361) (3664996173702858108350041) := rfl
  have hBridge3 : q11EdgeS003G002082F04LogY = N3.frac (-284605282981) (1914417972571) := rfl
  have hInt4 : (1914417972571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1914417972571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3664996173702858108350041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-284605282981 : Int) * (-284605282981 : Int) * (3664996173702858108350041 : Int) = (81000167100695088246361 : Int) * 1914417972571 * 1914417972571 := rfl
  have hBridge8 : (q11EdgeS003G002082F04LogY * q11EdgeS003G002082F04LogY) = N3.frac (81000167100695088246361) (3664996173702858108350041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082F04LogY ^ 2) = (q11EdgeS003G002082F04LogY * q11EdgeS003G002082F04LogY) := pow_two q11EdgeS003G002082F04LogY
  have hBridge10 : (q11EdgeS003G002082F04LogY ^ 2) = N3.frac (81000167100695088246361) (3664996173702858108350041) := hBridge9.trans hBridge8
  have hInt11 : (3664996173702858108350041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3664996173702858108350041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13432196953256590484023848739259583974087384701681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (81000167100695088246361 : Int) * (81000167100695088246361 : Int) * (13432196953256590484023848739259583974087384701681 : Int) = (6561027070340526938209457081516429210229742321 : Int) * 3664996173702858108350041 * 3664996173702858108350041 := rfl
  have hBridge15 : (q11EdgeS003G002082F04LogP1 * (q11EdgeS003G002082F04LogY ^ 2)) = N3.frac (6561027070340526938209457081516429210229742321) (13432196953256590484023848739259583974087384701681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13432196953256590484023848739259583974087384701681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13432196953256590484023848739259583974087384701681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6561027070340526938209457081516429210229742321 : Int) * 13432196953256590484023848739259583974087384701681 = (6561027070340526938209457081516429210229742321 : Int) * 13432196953256590484023848739259583974087384701681 := rfl
  have hBridge19 : (q11EdgeS003G002082F04LogP1 * (q11EdgeS003G002082F04LogY ^ 2)) = q11EdgeS003G002082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082F04LogY ^ 2) 1 q11EdgeS003G002082F04LogP1 q11EdgeS003G002082F04LogP2 q11EdgeS003G002082F04LogP1_exact hBridge19
theorem q11EdgeS003G002082F04LogP3_exact : (q11EdgeS003G002082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G002082F04LogP3 := by
  have hBridge1 : q11EdgeS003G002082F04LogP3 = N3.frac (531444289049766628697667444667697779552027305197291026891828795943881) (49228950438108592552526734549963946859974764648672955938778174307909118921) := rfl
  have hBridge2 : q11EdgeS003G002082F04LogP2 = N3.frac (6561027070340526938209457081516429210229742321) (13432196953256590484023848739259583974087384701681) := rfl
  have hBridge3 : q11EdgeS003G002082F04LogY = N3.frac (-284605282981) (1914417972571) := rfl
  have hInt4 : (1914417972571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1914417972571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3664996173702858108350041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-284605282981 : Int) * (-284605282981 : Int) * (3664996173702858108350041 : Int) = (81000167100695088246361 : Int) * 1914417972571 * 1914417972571 := rfl
  have hBridge8 : (q11EdgeS003G002082F04LogY * q11EdgeS003G002082F04LogY) = N3.frac (81000167100695088246361) (3664996173702858108350041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082F04LogY ^ 2) = (q11EdgeS003G002082F04LogY * q11EdgeS003G002082F04LogY) := pow_two q11EdgeS003G002082F04LogY
  have hBridge10 : (q11EdgeS003G002082F04LogY ^ 2) = N3.frac (81000167100695088246361) (3664996173702858108350041) := hBridge9.trans hBridge8
  have hInt11 : (13432196953256590484023848739259583974087384701681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3664996173702858108350041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (49228950438108592552526734549963946859974764648672955938778174307909118921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6561027070340526938209457081516429210229742321 : Int) * (81000167100695088246361 : Int) * (49228950438108592552526734549963946859974764648672955938778174307909118921 : Int) = (531444289049766628697667444667697779552027305197291026891828795943881 : Int) * 13432196953256590484023848739259583974087384701681 * 3664996173702858108350041 := rfl
  have hBridge15 : (q11EdgeS003G002082F04LogP2 * (q11EdgeS003G002082F04LogY ^ 2)) = N3.frac (531444289049766628697667444667697779552027305197291026891828795943881) (49228950438108592552526734549963946859974764648672955938778174307909118921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49228950438108592552526734549963946859974764648672955938778174307909118921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (49228950438108592552526734549963946859974764648672955938778174307909118921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (531444289049766628697667444667697779552027305197291026891828795943881 : Int) * 49228950438108592552526734549963946859974764648672955938778174307909118921 = (531444289049766628697667444667697779552027305197291026891828795943881 : Int) * 49228950438108592552526734549963946859974764648672955938778174307909118921 := rfl
  have hBridge19 : (q11EdgeS003G002082F04LogP2 * (q11EdgeS003G002082F04LogY ^ 2)) = q11EdgeS003G002082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082F04LogY ^ 2) 2 q11EdgeS003G002082F04LogP2 q11EdgeS003G002082F04LogP3 q11EdgeS003G002082F04LogP2_exact hBridge19
theorem q11EdgeS003G002082F04LogP4_exact : (q11EdgeS003G002082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G002082F04LogP4 := by
  have hBridge1 : q11EdgeS003G002082F04LogP4 = N3.frac (43047076217741197819428889079311284797378404914715223869300699657056165392727974354058467041) (180423914991075632044413711106122543640667781160780406975743616248696966072783953006675877364225761) := rfl
  have hBridge2 : q11EdgeS003G002082F04LogP3 = N3.frac (531444289049766628697667444667697779552027305197291026891828795943881) (49228950438108592552526734549963946859974764648672955938778174307909118921) := rfl
  have hBridge3 : q11EdgeS003G002082F04LogY = N3.frac (-284605282981) (1914417972571) := rfl
  have hInt4 : (1914417972571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1914417972571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3664996173702858108350041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-284605282981 : Int) * (-284605282981 : Int) * (3664996173702858108350041 : Int) = (81000167100695088246361 : Int) * 1914417972571 * 1914417972571 := rfl
  have hBridge8 : (q11EdgeS003G002082F04LogY * q11EdgeS003G002082F04LogY) = N3.frac (81000167100695088246361) (3664996173702858108350041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082F04LogY ^ 2) = (q11EdgeS003G002082F04LogY * q11EdgeS003G002082F04LogY) := pow_two q11EdgeS003G002082F04LogY
  have hBridge10 : (q11EdgeS003G002082F04LogY ^ 2) = N3.frac (81000167100695088246361) (3664996173702858108350041) := hBridge9.trans hBridge8
  have hInt11 : (49228950438108592552526734549963946859974764648672955938778174307909118921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3664996173702858108350041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (180423914991075632044413711106122543640667781160780406975743616248696966072783953006675877364225761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (531444289049766628697667444667697779552027305197291026891828795943881 : Int) * (81000167100695088246361 : Int) * (180423914991075632044413711106122543640667781160780406975743616248696966072783953006675877364225761 : Int) = (43047076217741197819428889079311284797378404914715223869300699657056165392727974354058467041 : Int) * 49228950438108592552526734549963946859974764648672955938778174307909118921 * 3664996173702858108350041 := rfl
  have hBridge15 : (q11EdgeS003G002082F04LogP3 * (q11EdgeS003G002082F04LogY ^ 2)) = N3.frac (43047076217741197819428889079311284797378404914715223869300699657056165392727974354058467041) (180423914991075632044413711106122543640667781160780406975743616248696966072783953006675877364225761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (180423914991075632044413711106122543640667781160780406975743616248696966072783953006675877364225761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (180423914991075632044413711106122543640667781160780406975743616248696966072783953006675877364225761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (43047076217741197819428889079311284797378404914715223869300699657056165392727974354058467041 : Int) * 180423914991075632044413711106122543640667781160780406975743616248696966072783953006675877364225761 = (43047076217741197819428889079311284797378404914715223869300699657056165392727974354058467041 : Int) * 180423914991075632044413711106122543640667781160780406975743616248696966072783953006675877364225761 := rfl
  have hBridge19 : (q11EdgeS003G002082F04LogP3 * (q11EdgeS003G002082F04LogY ^ 2)) = q11EdgeS003G002082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082F04LogY ^ 2) 3 q11EdgeS003G002082F04LogP3 q11EdgeS003G002082F04LogP4 q11EdgeS003G002082F04LogP3_exact hBridge19
theorem q11EdgeS003G002082F04LogP5_exact : (q11EdgeS003G002082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G002082F04LogP5 := by
  have hBridge1 : q11EdgeS003G002082F04LogP5 = N3.frac (3486820366833394524647053679780429645148021304818841977009566021091483843284216571625764858046512832678792606687801) (661252958086781932188068440483698617585839403207387119081230008816396891341297505439846188195421227400882229049771137606201) := rfl
  have hBridge2 : q11EdgeS003G002082F04LogP4 = N3.frac (43047076217741197819428889079311284797378404914715223869300699657056165392727974354058467041) (180423914991075632044413711106122543640667781160780406975743616248696966072783953006675877364225761) := rfl
  have hBridge3 : q11EdgeS003G002082F04LogY = N3.frac (-284605282981) (1914417972571) := rfl
  have hInt4 : (1914417972571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1914417972571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3664996173702858108350041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-284605282981 : Int) * (-284605282981 : Int) * (3664996173702858108350041 : Int) = (81000167100695088246361 : Int) * 1914417972571 * 1914417972571 := rfl
  have hBridge8 : (q11EdgeS003G002082F04LogY * q11EdgeS003G002082F04LogY) = N3.frac (81000167100695088246361) (3664996173702858108350041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082F04LogY ^ 2) = (q11EdgeS003G002082F04LogY * q11EdgeS003G002082F04LogY) := pow_two q11EdgeS003G002082F04LogY
  have hBridge10 : (q11EdgeS003G002082F04LogY ^ 2) = N3.frac (81000167100695088246361) (3664996173702858108350041) := hBridge9.trans hBridge8
  have hInt11 : (180423914991075632044413711106122543640667781160780406975743616248696966072783953006675877364225761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3664996173702858108350041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (661252958086781932188068440483698617585839403207387119081230008816396891341297505439846188195421227400882229049771137606201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (43047076217741197819428889079311284797378404914715223869300699657056165392727974354058467041 : Int) * (81000167100695088246361 : Int) * (661252958086781932188068440483698617585839403207387119081230008816396891341297505439846188195421227400882229049771137606201 : Int) = (3486820366833394524647053679780429645148021304818841977009566021091483843284216571625764858046512832678792606687801 : Int) * 180423914991075632044413711106122543640667781160780406975743616248696966072783953006675877364225761 * 3664996173702858108350041 := rfl
  have hBridge15 : (q11EdgeS003G002082F04LogP4 * (q11EdgeS003G002082F04LogY ^ 2)) = N3.frac (3486820366833394524647053679780429645148021304818841977009566021091483843284216571625764858046512832678792606687801) (661252958086781932188068440483698617585839403207387119081230008816396891341297505439846188195421227400882229049771137606201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (661252958086781932188068440483698617585839403207387119081230008816396891341297505439846188195421227400882229049771137606201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (661252958086781932188068440483698617585839403207387119081230008816396891341297505439846188195421227400882229049771137606201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3486820366833394524647053679780429645148021304818841977009566021091483843284216571625764858046512832678792606687801 : Int) * 661252958086781932188068440483698617585839403207387119081230008816396891341297505439846188195421227400882229049771137606201 = (3486820366833394524647053679780429645148021304818841977009566021091483843284216571625764858046512832678792606687801 : Int) * 661252958086781932188068440483698617585839403207387119081230008816396891341297505439846188195421227400882229049771137606201 := rfl
  have hBridge19 : (q11EdgeS003G002082F04LogP4 * (q11EdgeS003G002082F04LogY ^ 2)) = q11EdgeS003G002082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082F04LogY ^ 2) 4 q11EdgeS003G002082F04LogP4 q11EdgeS003G002082F04LogP5 q11EdgeS003G002082F04LogP4_exact hBridge19
theorem q11EdgeS003G002082F04LogP6_exact : (q11EdgeS003G002082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G002082F04LogP6 := by
  have hBridge1 : q11EdgeS003G002082F04LogP6 = N3.frac (282433032363611902210794459511674472301527440810259311007304801915482669217493886938055862810756407465221432472994443098524535597701342161) (2423489561237752186616560846002779020915418591921630675090761311123971883274781066232809292625425694294911004007255928753960042018486022706520204241) := rfl
  have hBridge2 : q11EdgeS003G002082F04LogP5 = N3.frac (3486820366833394524647053679780429645148021304818841977009566021091483843284216571625764858046512832678792606687801) (661252958086781932188068440483698617585839403207387119081230008816396891341297505439846188195421227400882229049771137606201) := rfl
  have hBridge3 : q11EdgeS003G002082F04LogY = N3.frac (-284605282981) (1914417972571) := rfl
  have hInt4 : (1914417972571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1914417972571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3664996173702858108350041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-284605282981 : Int) * (-284605282981 : Int) * (3664996173702858108350041 : Int) = (81000167100695088246361 : Int) * 1914417972571 * 1914417972571 := rfl
  have hBridge8 : (q11EdgeS003G002082F04LogY * q11EdgeS003G002082F04LogY) = N3.frac (81000167100695088246361) (3664996173702858108350041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082F04LogY ^ 2) = (q11EdgeS003G002082F04LogY * q11EdgeS003G002082F04LogY) := pow_two q11EdgeS003G002082F04LogY
  have hBridge10 : (q11EdgeS003G002082F04LogY ^ 2) = N3.frac (81000167100695088246361) (3664996173702858108350041) := hBridge9.trans hBridge8
  have hInt11 : (661252958086781932188068440483698617585839403207387119081230008816396891341297505439846188195421227400882229049771137606201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3664996173702858108350041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2423489561237752186616560846002779020915418591921630675090761311123971883274781066232809292625425694294911004007255928753960042018486022706520204241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3486820366833394524647053679780429645148021304818841977009566021091483843284216571625764858046512832678792606687801 : Int) * (81000167100695088246361 : Int) * (2423489561237752186616560846002779020915418591921630675090761311123971883274781066232809292625425694294911004007255928753960042018486022706520204241 : Int) = (282433032363611902210794459511674472301527440810259311007304801915482669217493886938055862810756407465221432472994443098524535597701342161 : Int) * 661252958086781932188068440483698617585839403207387119081230008816396891341297505439846188195421227400882229049771137606201 * 3664996173702858108350041 := rfl
  have hBridge15 : (q11EdgeS003G002082F04LogP5 * (q11EdgeS003G002082F04LogY ^ 2)) = N3.frac (282433032363611902210794459511674472301527440810259311007304801915482669217493886938055862810756407465221432472994443098524535597701342161) (2423489561237752186616560846002779020915418591921630675090761311123971883274781066232809292625425694294911004007255928753960042018486022706520204241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2423489561237752186616560846002779020915418591921630675090761311123971883274781066232809292625425694294911004007255928753960042018486022706520204241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2423489561237752186616560846002779020915418591921630675090761311123971883274781066232809292625425694294911004007255928753960042018486022706520204241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (282433032363611902210794459511674472301527440810259311007304801915482669217493886938055862810756407465221432472994443098524535597701342161 : Int) * 2423489561237752186616560846002779020915418591921630675090761311123971883274781066232809292625425694294911004007255928753960042018486022706520204241 = (282433032363611902210794459511674472301527440810259311007304801915482669217493886938055862810756407465221432472994443098524535597701342161 : Int) * 2423489561237752186616560846002779020915418591921630675090761311123971883274781066232809292625425694294911004007255928753960042018486022706520204241 := rfl
  have hBridge19 : (q11EdgeS003G002082F04LogP5 * (q11EdgeS003G002082F04LogY ^ 2)) = q11EdgeS003G002082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082F04LogY ^ 2) 5 q11EdgeS003G002082F04LogP5 q11EdgeS003G002082F04LogP6 q11EdgeS003G002082F04LogP5_exact hBridge19
def q11EdgeS003G002082F04LogPositive : QI := ⟨((2121691793601 : Rat) / 549755813888), ((4243383587283 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G002082F04LogPositive_exact : logPos q11EdgeS003G002082F04LogArgument q11EdgeS003G002082F04LogK = q11EdgeS003G002082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G002082F04LogArgument q11EdgeS003G002082F04LogK q11EdgeS003G002082F04LogDown q11EdgeS003G002082F04LogUp q11EdgeS003G002082F04LogY q11EdgeS003G002082F04LogH0 q11EdgeS003G002082F04LogP6 q11EdgeS003G002082F04LogPositive
    q11EdgeS003G002082F04LogDown_exact q11EdgeS003G002082F04LogUp_exact q11EdgeS003G002082F04LogY_exact q11EdgeS003G002082F04LogH0_exact q11EdgeS003G002082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082F04LogDown = N3.frac (814906344795) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G002082F04LogUp = N3.frac (203726586199) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G002082F04LogY = N3.frac (-284605282981) (1914417972571) := rfl
  have hBridge7 : q11EdgeS003G002082F04LogH0 = N3.frac (2308348523124577086792583231162640917618572667461186592187458950609058758634048457242721551281291763669640585199409871864463628) (2291241499770699395031657146276015709934933532113596367616461980548815228497595856349067042097134552944056923657456991805486465) := rfl
  have hBridge8 : q11EdgeS003G002082F04LogP6 = N3.frac (282433032363611902210794459511674472301527440810259311007304801915482669217493886938055862810756407465221432472994443098524535597701342161) (2423489561237752186616560846002779020915418591921630675090761311123971883274781066232809292625425694294911004007255928753960042018486022706520204241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (814906344795 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 814906344794 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G002082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1914417972571 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1914417972570 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-284605282981 : Int) * 1 < (0 : Int) * 1914417972571 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 284605282980 rfl
  have hBridge16 : q11EdgeS003G002082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G002082F04LogY) = N3.frac (284605282981) (1914417972571) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-284605282981) (1914417972571))
  have hInt18 : (1914417972571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2291241499770699395031657146276015709934933532113596367616461980548815228497595856349067042097134552944056923657456991805486465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4386393906661559697227201304336113578177380674876555078555737144526366087636457561659511484798952238895751914971924140337887959119681751515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-284605282981 : Int) * (2308348523124577086792583231162640917618572667461186592187458950609058758634048457242721551281291763669640585199409871864463628 : Int) * (4386393906661559697227201304336113578177380674876555078555737144526366087636457561659511484798952238895751914971924140337887959119681751515 : Int) = (-656968184642643684102551748157038755994123382644103020903554798437412470303099938195231246104999345530422633749240486896190620924721915068 : Int) * 1914417972571 * 2291241499770699395031657146276015709934933532113596367616461980548815228497595856349067042097134552944056923657456991805486465 := rfl
  have hBridge22 : (q11EdgeS003G002082F04LogY * q11EdgeS003G002082F04LogH0) = N3.frac (-656968184642643684102551748157038755994123382644103020903554798437412470303099938195231246104999345530422633749240486896190620924721915068) (4386393906661559697227201304336113578177380674876555078555737144526366087636457561659511484798952238895751914971924140337887959119681751515) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4386393906661559697227201304336113578177380674876555078555737144526366087636457561659511484798952238895751914971924140337887959119681751515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4386393906661559697227201304336113578177380674876555078555737144526366087636457561659511484798952238895751914971924140337887959119681751515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-656968184642643684102551748157038755994123382644103020903554798437412470303099938195231246104999345530422633749240486896190620924721915068 : Int) * (4386393906661559697227201304336113578177380674876555078555737144526366087636457561659511484798952238895751914971924140337887959119681751515 : Int) = (-1313936369285287368205103496314077511988246765288206041807109596874824940606199876390462492209998691060845267498480973792381241849443830136 : Int) * 1 * 4386393906661559697227201304336113578177380674876555078555737144526366087636457561659511484798952238895751914971924140337887959119681751515 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G002082F04LogY * q11EdgeS003G002082F04LogH0)) = N3.frac (-1313936369285287368205103496314077511988246765288206041807109596874824940606199876390462492209998691060845267498480973792381241849443830136) (4386393906661559697227201304336113578177380674876555078555737144526366087636457561659511484798952238895751914971924140337887959119681751515) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1914417972571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2423489561237752186616560846002779020915418591921630675090761311123971883274781066232809292625425694294911004007255928753960042018486022706520204241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4639571972371759890407798454977300762652628065220407795927497300654840002015715032911312434669656119397873565654448951698275805928575982092717879545504055873611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (284605282981 : Int) * (282433032363611902210794459511674472301527440810259311007304801915482669217493886938055862810756407465221432472994443098524535597701342161 : Int) * (4639571972371759890407798454977300762652628065220407795927497300654840002015715032911312434669656119397873565654448951698275805928575982092717879545504055873611 : Int) = (80381933099027696715962856662147060262530063650340579137224071307276095917846065527643008453241441397298286704802766118496077917355398458854911061941 : Int) * 1914417972571 * 2423489561237752186616560846002779020915418591921630675090761311123971883274781066232809292625425694294911004007255928753960042018486022706520204241 := rfl
  have hBridge32 : ((-q11EdgeS003G002082F04LogY) * q11EdgeS003G002082F04LogP6) = N3.frac (80381933099027696715962856662147060262530063650340579137224071307276095917846065527643008453241441397298286704802766118496077917355398458854911061941) (4639571972371759890407798454977300762652628065220407795927497300654840002015715032911312434669656119397873565654448951698275805928575982092717879545504055873611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1914417972571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1914417972571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3664996173702858108350041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-284605282981 : Int) * (-284605282981 : Int) * (3664996173702858108350041 : Int) = (81000167100695088246361 : Int) * 1914417972571 * 1914417972571 := rfl
  have hBridge37 : (q11EdgeS003G002082F04LogY * q11EdgeS003G002082F04LogY) = N3.frac (81000167100695088246361) (3664996173702858108350041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G002082F04LogY ^ 2) = (q11EdgeS003G002082F04LogY * q11EdgeS003G002082F04LogY) := pow_two q11EdgeS003G002082F04LogY
  have hBridge39 : (q11EdgeS003G002082F04LogY ^ 2) = N3.frac (81000167100695088246361) (3664996173702858108350041) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3664996173702858108350041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3664996173702858108350041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3664996173702858108350041 - (81000167100695088246361 : Int) * 1) * (3664996173702858108350041 : Int) = (3583996006602163020103680 : Int) * 1 * 3664996173702858108350041 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G002082F04LogY ^ 2)) = N3.frac (3583996006602163020103680) (3664996173702858108350041) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4639571972371759890407798454977300762652628065220407795927497300654840002015715032911312434669656119397873565654448951698275805928575982092717879545504055873611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3664996173702858108350041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4537032682499016147414881089389295589819795260268693749853250659751515719365582043600991479603881704066727860715558593802297994245739163687221003642912144097280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3583996006602163020103680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (80381933099027696715962856662147060262530063650340579137224071307276095917846065527643008453241441397298286704802766118496077917355398458854911061941 : Int) * 3664996173702858108350041 * (4537032682499016147414881089389295589819795260268693749853250659751515719365582043600991479603881704066727860715558593802297994245739163687221003642912144097280 : Int) = (80381933099027696715962856662147060262530063650340579137224071307276095917846065527643008453241441397298286704802766118496077917355398458854911061941 : Int) * 4639571972371759890407798454977300762652628065220407795927497300654840002015715032911312434669656119397873565654448951698275805928575982092717879545504055873611 * (3583996006602163020103680 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G002082F04LogY) * q11EdgeS003G002082F04LogP6) / ((1 : Rat) - (q11EdgeS003G002082F04LogY ^ 2))) = N3.frac (80381933099027696715962856662147060262530063650340579137224071307276095917846065527643008453241441397298286704802766118496077917355398458854911061941) (4537032682499016147414881089389295589819795260268693749853250659751515719365582043600991479603881704066727860715558593802297994245739163687221003642912144097280) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4537032682499016147414881089389295589819795260268693749853250659751515719365582043600991479603881704066727860715558593802297994245739163687221003642912144097280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2268516341249508073707440544694647794909897630134346874926625329875757859682791021800495739801940852033363930357779296901148997122869581843610501821456072048640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (80381933099027696715962856662147060262530063650340579137224071307276095917846065527643008453241441397298286704802766118496077917355398458854911061941 : Int) * (2268516341249508073707440544694647794909897630134346874926625329875757859682791021800495739801940852033363930357779296901148997122869581843610501821456072048640 : Int) = (80381933099027696715962856662147060262530063650340579137224071307276095917846065527643008453241441397298286704802766118496077917355398458854911061941 : Int) * 1 * 4537032682499016147414881089389295589819795260268693749853250659751515719365582043600991479603881704066727860715558593802297994245739163687221003642912144097280 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G002082F04LogY) * q11EdgeS003G002082F04LogP6) / ((1 : Rat) - (q11EdgeS003G002082F04LogY ^ 2)))) = N3.frac (80381933099027696715962856662147060262530063650340579137224071307276095917846065527643008453241441397298286704802766118496077917355398458854911061941) (2268516341249508073707440544694647794909897630134346874926625329875757859682791021800495739801940852033363930357779296901148997122869581843610501821456072048640) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS003G002082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS003G002082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G002082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G002082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((203726586199 : Int) * 1099511627776 - (814906344795 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G002082F04LogUp - q11EdgeS003G002082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (814906344795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (814906344795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (814906344795 : Int) = (1 : Int) * 1099511627776 * (814906344795 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G002082F04LogUp - q11EdgeS003G002082F04LogDown) / q11EdgeS003G002082F04LogDown) = N3.frac (1) (814906344795) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (4386393906661559697227201304336113578177380674876555078555737144526366087636457561659511484798952238895751914971924140337887959119681751515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2268516341249508073707440544694647794909897630134346874926625329875757859682791021800495739801940852033363930357779296901148997122869581843610501821456072048640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (524027274828636365026418765824463640624186352561034128108050451201300065586724726035914515894248336819707067912647017584165418335382873405874025920756352643235840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1313936369285287368205103496314077511988246765288206041807109596874824940606199876390462492209998691060845267498480973792381241849443830136 : Int) * 2268516341249508073707440544694647794909897630134346874926625329875757859682791021800495739801940852033363930357779296901148997122869581843610501821456072048640 - (80381933099027696715962856662147060262530063650340579137224071307276095917846065527643008453241441397298286704802766118496077917355398458854911061941 : Int) * 4386393906661559697227201304336113578177380674876555078555737144526366087636457561659511484798952238895751914971924140337887959119681751515) * (524027274828636365026418765824463640624186352561034128108050451201300065586724726035914515894248336819707067912647017584165418335382873405874025920756352643235840 : Int) = (-156971423366828723031283235460721593876584052232848522232424292538883401932697306391417210027098862243277432259313760077398326638150273648074830578862521356258387 : Int) * 4386393906661559697227201304336113578177380674876555078555737144526366087636457561659511484798952238895751914971924140337887959119681751515 * 2268516341249508073707440544694647794909897630134346874926625329875757859682791021800495739801940852033363930357779296901148997122869581843610501821456072048640 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G002082F04LogY * q11EdgeS003G002082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G002082F04LogY) * q11EdgeS003G002082F04LogP6) / ((1 : Rat) - (q11EdgeS003G002082F04LogY ^ 2))))) = N3.frac (-156971423366828723031283235460721593876584052232848522232424292538883401932697306391417210027098862243277432259313760077398326638150273648074830578862521356258387) (524027274828636365026418765824463640624186352561034128108050451201300065586724726035914515894248336819707067912647017584165418335382873405874025920756352643235840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G002082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (524027274828636365026418765824463640624186352561034128108050451201300065586724726035914515894248336819707067912647017584165418335382873405874025920756352643235840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (49975135310042988302842976171919216215532908683875477610402150268678671415970299342719508733200868303271014014496518858353177865541732159221079437327990784000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-156971423366828723031283235460721593876584052232848522232424292538883401932697306391417210027098862243277432259313760077398326638150273648074830578862521356258387 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 524027274828636365026418765824463640624186352561034128108050451201300065586724726035914515894248336819707067912647017584165418335382873405874025920756352643235840) * (49975135310042988302842976171919216215532908683875477610402150268678671415970299342719508733200868303271014014496518858353177865541732159221079437327990784000000000000000000000 : Int) = (192870783342080749724483683883905388874484306177559746708931023806984317310159013443251511064394938642134017897214497249578810418129138368463504524702122389920882191324000305693 : Int) * 524027274828636365026418765824463640624186352561034128108050451201300065586724726035914515894248336819707067912647017584165418335382873405874025920756352643235840 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G002082F04LogY * q11EdgeS003G002082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G002082F04LogY) * q11EdgeS003G002082F04LogP6) / ((1 : Rat) - (q11EdgeS003G002082F04LogY ^ 2))))) + ((q11EdgeS003G002082F04LogK : Rat) * L2.lo)) = N3.frac (192870783342080749724483683883905388874484306177559746708931023806984317310159013443251511064394938642134017897214497249578810418129138368463504524702122389920882191324000305693) (49975135310042988302842976171919216215532908683875477610402150268678671415970299342719508733200868303271014014496518858353177865541732159221079437327990784000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (4386393906661559697227201304336113578177380674876555078555737144526366087636457561659511484798952238895751914971924140337887959119681751515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2268516341249508073707440544694647794909897630134346874926625329875757859682791021800495739801940852033363930357779296901148997122869581843610501821456072048640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (104805454965727273005283753164892728124837270512206825621610090240260013117344945207182903178849667363941413582529403516833083667076574681174805184151270528647168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1313936369285287368205103496314077511988246765288206041807109596874824940606199876390462492209998691060845267498480973792381241849443830136 : Int) * 2268516341249508073707440544694647794909897630134346874926625329875757859682791021800495739801940852033363930357779296901148997122869581843610501821456072048640 + (80381933099027696715962856662147060262530063650340579137224071307276095917846065527643008453241441397298286704802766118496077917355398458854911061941 : Int) * 4386393906661559697227201304336113578177380674876555078555737144526366087636457561659511484798952238895751914971924140337887959119681751515) * (104805454965727273005283753164892728124837270512206825621610090240260013117344945207182903178849667363941413582529403516833083667076574681174805184151270528647168 : Int) = (-31394284665938453987906487915589350819734422078311926565193388995497176197747150015474465550665558467575977266752390323955889738281017130051327298174310489128329 : Int) * 4386393906661559697227201304336113578177380674876555078555737144526366087636457561659511484798952238895751914971924140337887959119681751515 * 2268516341249508073707440544694647794909897630134346874926625329875757859682791021800495739801940852033363930357779296901148997122869581843610501821456072048640 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G002082F04LogY * q11EdgeS003G002082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G002082F04LogY) * q11EdgeS003G002082F04LogP6) / ((1 : Rat) - (q11EdgeS003G002082F04LogY ^ 2))))) = N3.frac (-31394284665938453987906487915589350819734422078311926565193388995497176197747150015474465550665558467575977266752390323955889738281017130051327298174310489128329) (104805454965727273005283753164892728124837270512206825621610090240260013117344945207182903178849667363941413582529403516833083667076574681174805184151270528647168) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (104805454965727273005283753164892728124837270512206825621610090240260013117344945207182903178849667363941413582529403516833083667076574681174805184151270528647168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (814906344795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (524027274828636365026418765824463640624186352561034128108050451201300065586724726035914515894248336819707067912647017584165418335382873405874025920756352643235840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-31394284665938453987906487915589350819734422078311926565193388995497176197747150015474465550665558467575977266752390323955889738281017130051327298174310489128329 : Int) * 814906344795 + (1 : Int) * 104805454965727273005283753164892728124837270512206825621610090240260013117344945207182903178849667363941413582529403516833083667076574681174805184151270528647168) * (524027274828636365026418765824463640624186352561034128108050451201300065586724726035914515894248336819707067912647017584165418335382873405874025920756352643235840 : Int) = (-156971423329049217792281749002930050389360719643911175805020608110514929242212847284630028270375446556476651312923611911939148763820858896579624247323907058430893 : Int) * 104805454965727273005283753164892728124837270512206825621610090240260013117344945207182903178849667363941413582529403516833083667076574681174805184151270528647168 * 814906344795 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G002082F04LogY * q11EdgeS003G002082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G002082F04LogY) * q11EdgeS003G002082F04LogP6) / ((1 : Rat) - (q11EdgeS003G002082F04LogY ^ 2))))) + ((q11EdgeS003G002082F04LogUp - q11EdgeS003G002082F04LogDown) / q11EdgeS003G002082F04LogDown)) = N3.frac (-156971423329049217792281749002930050389360719643911175805020608110514929242212847284630028270375446556476651312923611911939148763820858896579624247323907058430893) (524027274828636365026418765824463640624186352561034128108050451201300065586724726035914515894248336819707067912647017584165418335382873405874025920756352643235840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G002082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (524027274828636365026418765824463640624186352561034128108050451201300065586724726035914515894248336819707067912647017584165418335382873405874025920756352643235840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (49975135310042988302842976171919216215532908683875477610402150268678671415970299342719508733200868303271014014496518858353177865541732159221079437327990784000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-156971423329049217792281749002930050389360719643911175805020608110514929242212847284630028270375446556476651312923611911939148763820858896579624247323907058430893 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 524027274828636365026418765824463640624186352561034128108050451201300065586724726035914515894248336819707067912647017584165418335382873405874025920756352643235840) * (49975135310042988302842976171919216215532908683875477610402150268678671415970299342719508733200868303271014014496518858353177865541732159221079437327990784000000000000000000000 : Int) = (192870783345683684108080643008161843502225342133359243194750726198011260274630140172644037896045077882686564211621429907428829899960240439939506153725761261901810436441620594147 : Int) * 524027274828636365026418765824463640624186352561034128108050451201300065586724726035914515894248336819707067912647017584165418335382873405874025920756352643235840 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G002082F04LogY * q11EdgeS003G002082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G002082F04LogY) * q11EdgeS003G002082F04LogP6) / ((1 : Rat) - (q11EdgeS003G002082F04LogY ^ 2))))) + ((q11EdgeS003G002082F04LogUp - q11EdgeS003G002082F04LogDown) / q11EdgeS003G002082F04LogDown)) + ((q11EdgeS003G002082F04LogK : Rat) * L2.hi)) = N3.frac (192870783345683684108080643008161843502225342133359243194750726198011260274630140172644037896045077882686564211621429907428829899960240439939506153725761261901810436441620594147) (49975135310042988302842976171919216215532908683875477610402150268678671415970299342719508733200868303271014014496518858353177865541732159221079437327990784000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (49975135310042988302842976171919216215532908683875477610402150268678671415970299342719508733200868303271014014496518858353177865541732159221079437327990784000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4243383587202 : Int) * 49975135310042988302842976171919216215532908683875477610402150268678671415970299342719508733200868303271014014496518858353177865541732159221079437327990784000000000000000000000 ≤ (192870783342080749724483683883905388874484306177559746708931023806984317310159013443251511064394938642134017897214497249578810418129138368463504524702122389920882191324000305693 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47880407055964625017458363738239194790068789521697466003586345629521195988883762187486046593082477287175504009723159916055071257415639061322515610768207668581440728432029728768 rfl
  have hInt115 : (192870783342080749724483683883905388874484306177559746708931023806984317310159013443251511064394938642134017897214497249578810418129138368463504524702122389920882191324000305693 : Int) * 1099511627776 < ((4243383587202 : Int)+1) * 49975135310042988302842976171919216215532908683875477610402150268678671415970299342719508733200868303271014014496518858353177865541732159221079437327990784000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2094728254078363285384612433680021425464119162178011606815804639157475427086537155233462140118391016095510004773358942298106608126093097898563826559783115418559271567970271231 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G002082F04LogY * q11EdgeS003G002082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G002082F04LogY) * q11EdgeS003G002082F04LogP6) / ((1 : Rat) - (q11EdgeS003G002082F04LogY ^ 2))))) + ((q11EdgeS003G002082F04LogK : Rat) * L2.lo))) = N3.frac (4243383587202) 1099511627776 := root129_rdn_cert (4243383587202 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (49975135310042988302842976171919216215532908683875477610402150268678671415970299342719508733200868303271014014496518858353177865541732159221079437327990784000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4243383587283 : Int)-1) * 49975135310042988302842976171919216215532908683875477610402150268678671415970299342719508733200868303271014014496518858353177865541732159221079437327990784000000000000000000000 < (192870783345683684108080643008161843502225342133359243194750726198011260274630140172644037896045077882686564211621429907428829899960240439939506153725761261901810436441620594147 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11337831131337281424970143406936467101084463416471934781327639273986967898420055087325860453995640840690389541890636189227937726661116371445022339067837365311248665972228227071 rfl
  have hInt119 : (192870783345683684108080643008161843502225342133359243194750726198011260274630140172644037896045077882686564211621429907428829899960240439939506153725761261901810436441620594147 : Int) * 1099511627776 ≤ (4243383587283 : Int) * 49975135310042988302842976171919216215532908683875477610402150268678671415970299342719508733200868303271014014496518858353177865541732159221079437327990784000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38637304178705706877872832764982749114448445267403542829074510994691703517550244255393648279205227462580624472605882669125240138880615787776057098260153418688751334027771772928 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G002082F04LogY * q11EdgeS003G002082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G002082F04LogY) * q11EdgeS003G002082F04LogP6) / ((1 : Rat) - (q11EdgeS003G002082F04LogY ^ 2))))) + ((q11EdgeS003G002082F04LogUp - q11EdgeS003G002082F04LogDown) / q11EdgeS003G002082F04LogDown)) + ((q11EdgeS003G002082F04LogK : Rat) * L2.hi))) = N3.frac (4243383587283) 1099511627776 := root129_rup_cert (4243383587283 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G002082F04LogPositive.lo = N3.frac (2121691793601) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G002082F04LogPositive.hi = N3.frac (4243383587283) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4243383587202 : Int) * 549755813888 = (2121691793601 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G002082F04LogY * q11EdgeS003G002082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G002082F04LogY) * q11EdgeS003G002082F04LogP6) / ((1 : Rat) - (q11EdgeS003G002082F04LogY ^ 2))))) + ((q11EdgeS003G002082F04LogK : Rat) * L2.lo))) = q11EdgeS003G002082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4243383587283 : Int) * 1099511627776 = (4243383587283 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G002082F04LogY * q11EdgeS003G002082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G002082F04LogY) * q11EdgeS003G002082F04LogP6) / ((1 : Rat) - (q11EdgeS003G002082F04LogY ^ 2))))) + ((q11EdgeS003G002082F04LogUp - q11EdgeS003G002082F04LogDown) / q11EdgeS003G002082F04LogDown)) + ((q11EdgeS003G002082F04LogK : Rat) * L2.hi))) = q11EdgeS003G002082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G002082F04LogValue : QI := ⟨((2121691793601 : Rat) / 549755813888), ((4243383587283 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G002082F04LogValue_exact : logI q11EdgeS003G002082F04LogArgument = q11EdgeS003G002082F04LogValue := by
  refine q11LogI082_exact q11EdgeS003G002082F04LogArgument q11EdgeS003G002082F04LogK q11EdgeS003G002082F04LogPositive q11EdgeS003G002082F04LogValue q11EdgeS003G002082F04LogK_exact q11EdgeS003G002082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082F04LogArgument = N3.frac (1206998929880816822216708930223732853682886281) (25445971617497494354832848259288682025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25445971617497494354832848259288682025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25445971617497494354832848259288682024999999 rfl
  have hInt7 : (0 : Int) * 25445971617497494354832848259288682025000000 < (1206998929880816822216708930223732853682886281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1206998929880816822216708930223732853682886280 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G002082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G002082F04LogPositive.lo = N3.frac (2121691793601) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G002082F04LogPositive.hi = N3.frac (4243383587283) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G002082F04LogValue.lo = N3.frac (2121691793601) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G002082F04LogValue.hi = N3.frac (4243383587283) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2121691793601 : Int) * 549755813888 = (2121691793601 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G002082F04LogPositive.lo = q11EdgeS003G002082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4243383587283 : Int) * 1099511627776 = (4243383587283 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G002082F04LogPositive.hi = q11EdgeS003G002082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G002082F04AtanMagnitude : Rat := ((34725131231020398670909 : Rat) / 1078976769550000000000)
def q11EdgeS003G002082F04AtanReduced : Rat := ((1078976769550000000000 : Rat) / 34725131231020398670909)
def q11EdgeS003G002082F04AtanRatio : Rat := ((1078976769550000000000 : Rat) / 34725131231020398670909)
def q11EdgeS003G002082F04AtanDown : Rat := ((8540986471 : Rat) / 274877906944)
def q11EdgeS003G002082F04AtanUp : Rat := ((34163945885 : Rat) / 1099511627776)
def q11EdgeS003G002082F04AtanIndex : Nat := 0
theorem q11EdgeS003G002082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G002082F04AtanArgument = q11EdgeS003G002082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS003G002082F04AtanArgument = N3.frac (34725131231020398670909) (1078976769550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1078976769550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1078976769549999999999 rfl
  have hInt5 : (0 : Int) * 1078976769550000000000 ≤ (34725131231020398670909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34725131231020398670909 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G002082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G002082F04AtanMagnitude = N3.frac (34725131231020398670909) (1078976769550000000000) := rfl
  have hInt8 : (1078976769550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1078976769550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34725131231020398670909 : Int) * 1078976769550000000000 = (34725131231020398670909 : Int) * 1078976769550000000000 := rfl
  have hBridge11 : q11EdgeS003G002082F04AtanArgument = q11EdgeS003G002082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G002082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS003G002082F04AtanMagnitude = q11EdgeS003G002082F04AtanReduced := by
  have hBridge1 : q11EdgeS003G002082F04AtanMagnitude = N3.frac (34725131231020398670909) (1078976769550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1078976769550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1078976769549999999999 rfl
  have hInt5 : (1 : Int) * 1078976769550000000000 < (34725131231020398670909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33646154461470398670908 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G002082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1078976769550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34725131231020398670909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34725131231020398670909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1078976769550000000000 * (34725131231020398670909 : Int) = (1078976769550000000000 : Int) * 1 * (34725131231020398670909 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G002082F04AtanMagnitude) = N3.frac (1078976769550000000000) (34725131231020398670909) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G002082F04AtanReduced = N3.frac (1078976769550000000000) (34725131231020398670909) := rfl
  have hInt14 : (34725131231020398670909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34725131231020398670909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1078976769550000000000 : Int) * 34725131231020398670909 = (1078976769550000000000 : Int) * 34725131231020398670909 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G002082F04AtanMagnitude) = q11EdgeS003G002082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G002082F04AtanIndex_exact : atIdx q11EdgeS003G002082F04AtanReduced = q11EdgeS003G002082F04AtanIndex := by
  have hBridge1 : q11EdgeS003G002082F04AtanReduced = N3.frac (1078976769550000000000) (34725131231020398670909) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (34725131231020398670909 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34725131231020398670908 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1078976769550000000000 : Int) * 8 < (1 : Int) * 34725131231020398670909 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26093317074620398670908 rfl
  have hBridge13 : q11EdgeS003G002082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G002082F04AtanIndex]
theorem q11EdgeS003G002082F04AtanRatio_exact : (q11EdgeS003G002082F04AtanReduced - (q11EdgeS003G002082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS003G002082F04AtanReduced * ((q11EdgeS003G002082F04AtanIndex : Rat) / 4)) = q11EdgeS003G002082F04AtanRatio := by
  have hBridge1 : q11EdgeS003G002082F04AtanReduced = N3.frac (1078976769550000000000) (34725131231020398670909) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G002082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G002082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G002082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G002082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (34725131231020398670909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34725131231020398670909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1078976769550000000000 : Int) * 1 - (0 : Int) * 34725131231020398670909) * (34725131231020398670909 : Int) = (1078976769550000000000 : Int) * 34725131231020398670909 * 1 := rfl
  have hBridge16 : (q11EdgeS003G002082F04AtanReduced - ((q11EdgeS003G002082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (1078976769550000000000) (34725131231020398670909) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (34725131231020398670909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1078976769550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 34725131231020398670909 * 1 := rfl
  have hBridge22 : (q11EdgeS003G002082F04AtanReduced * ((q11EdgeS003G002082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G002082F04AtanReduced * ((q11EdgeS003G002082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (34725131231020398670909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34725131231020398670909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1078976769550000000000 : Int) * 1 * (34725131231020398670909 : Int) = (1078976769550000000000 : Int) * 34725131231020398670909 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G002082F04AtanReduced - ((q11EdgeS003G002082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G002082F04AtanReduced * ((q11EdgeS003G002082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1078976769550000000000) (34725131231020398670909) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G002082F04AtanRatio = N3.frac (1078976769550000000000) (34725131231020398670909) := rfl
  have hInt35 : (34725131231020398670909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (34725131231020398670909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1078976769550000000000 : Int) * 34725131231020398670909 = (1078976769550000000000 : Int) * 34725131231020398670909 := rfl
  have hBridge38 : ((q11EdgeS003G002082F04AtanReduced - ((q11EdgeS003G002082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G002082F04AtanReduced * ((q11EdgeS003G002082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G002082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G002082F04AtanDown_exact : rdn q11EdgeS003G002082F04AtanRatio = q11EdgeS003G002082F04AtanDown := by
  have hBridge1 : q11EdgeS003G002082F04AtanRatio = N3.frac (1078976769550000000000) (34725131231020398670909) := rfl
  have hInt2 : 0 < (34725131231020398670909 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (34163945884 : Int) * 34725131231020398670909 ≤ (1078976769550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29031328727759398911444 rfl
  have hInt4 : (1078976769550000000000 : Int) * 1099511627776 < ((34163945884 : Int)+1) * 34725131231020398670909 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5693802503260999759464 rfl
  have hBridge5 : (rdn q11EdgeS003G002082F04AtanRatio) = N3.frac (34163945884) 1099511627776 := root129_rdn_cert (34163945884 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G002082F04AtanDown = N3.frac (8540986471) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34163945884 : Int) * 274877906944 = (8540986471 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G002082F04AtanRatio) = q11EdgeS003G002082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G002082F04AtanUp_exact : rup q11EdgeS003G002082F04AtanRatio = q11EdgeS003G002082F04AtanUp := by
  have hBridge1 : q11EdgeS003G002082F04AtanRatio = N3.frac (1078976769550000000000) (34725131231020398670909) := rfl
  have hInt2 : 0 < (34725131231020398670909 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((34163945885 : Int)-1) * 34725131231020398670909 < (1078976769550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29031328727759398911443 rfl
  have hInt4 : (1078976769550000000000 : Int) * 1099511627776 ≤ (34163945885 : Int) * 34725131231020398670909 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5693802503260999759465 rfl
  have hBridge5 : (rup q11EdgeS003G002082F04AtanRatio) = N3.frac (34163945885) 1099511627776 := root129_rup_cert (34163945885 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G002082F04AtanUp = N3.frac (34163945885) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34163945885 : Int) * 1099511627776 = (34163945885 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G002082F04AtanRatio) = q11EdgeS003G002082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G002082F04AtanH0 : Rat := ((8530252454129893950419232724445889171730039321978559988802434203647677113615551454672158760945691538725348568295934133 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS003G002082F04AtanH1 : Rat := ((37622633251704425822855717530659783920386977986502863194941424694433576600299316004441461692027 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS003G002082F04AtanH2 : Rat := ((298725894620178140545616752338608231500264649502040145744780026597371733 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS003G002082F04AtanH3 : Rat := ((564766010728767271743292578754986895895708533855 : Rat) / (693 * 2 ^ 152))
def q11EdgeS003G002082F04AtanH4 : Rat := ((830479964935977312305927 : Rat) / (99 * 2 ^ 76))
def q11EdgeS003G002082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G002082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G002082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G002082F04AtanP1 : Rat := ((72948449897805033841 : Rat) / (1 * 2 ^ 76))
def q11EdgeS003G002082F04AtanP2 : Rat := ((5321476342492571252240804008239155213281 : Rat) / (1 * 2 ^ 152))
def q11EdgeS003G002082F04AtanP3 : Rat := ((388193450352674114628578266323188383577316340249999777642321 : Rat) / (1 * 2 ^ 228))
def q11EdgeS003G002082F04AtanP4 : Rat := ((28318110463708113495340132472340948858789555964244341527465514476535480598784961 : Rat) / (1 * 2 ^ 304))
def q11EdgeS003G002082F04AtanP5 : Rat := ((2065762262362319791383670430341924048572506711645931794230654613109248058717366748904819854086865201 : Rat) / (1 * 2 ^ 380))
def q11EdgeS003G002082F04AtanP6 : Rat := ((150694154896714062691105562727086189947087182286352077540388825610245426921824049283588066034943066471489942937410267041 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS003G002082F04AtanH6_exact : hsum (-q11EdgeS003G002082F04AtanDown ^ 2) 6 0 = q11EdgeS003G002082F04AtanH6 := by
  have hBridge1 : q11EdgeS003G002082F04AtanDown = N3.frac (8540986471) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8540986471 : Int) * (8540986471 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (72948449897805033841 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G002082F04AtanDown * q11EdgeS003G002082F04AtanDown) = N3.frac (72948449897805033841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082F04AtanDown ^ 2) = (q11EdgeS003G002082F04AtanDown * q11EdgeS003G002082F04AtanDown) := pow_two q11EdgeS003G002082F04AtanDown
  have hBridge8 : (q11EdgeS003G002082F04AtanDown ^ 2) = N3.frac (72948449897805033841) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082F04AtanDown ^ 2)) = N3.frac (-72948449897805033841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (72948449897805033841) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G002082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G002082F04AtanH5_exact : hsum (-q11EdgeS003G002082F04AtanDown ^ 2) 5 1 = q11EdgeS003G002082F04AtanH5 := by
  have hBridge1 : q11EdgeS003G002082F04AtanDown = N3.frac (8540986471) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8540986471 : Int) * (8540986471 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (72948449897805033841 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G002082F04AtanDown * q11EdgeS003G002082F04AtanDown) = N3.frac (72948449897805033841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082F04AtanDown ^ 2) = (q11EdgeS003G002082F04AtanDown * q11EdgeS003G002082F04AtanDown) := pow_two q11EdgeS003G002082F04AtanDown
  have hBridge8 : (q11EdgeS003G002082F04AtanDown ^ 2) = N3.frac (72948449897805033841) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082F04AtanDown ^ 2)) = N3.frac (-72948449897805033841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (72948449897805033841) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-72948449897805033841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G002082F04AtanDown ^ 2)) * q11EdgeS003G002082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G002082F04AtanDown ^ 2)) * q11EdgeS003G002082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G002082F04AtanDown ^ 2)) * q11EdgeS003G002082F04AtanH6)) = q11EdgeS003G002082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082F04AtanDown ^ 2) 5 0 q11EdgeS003G002082F04AtanH6 q11EdgeS003G002082F04AtanH5 q11EdgeS003G002082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e169a63b90bd259d : q11EdgeS003G002082F04AtanH4 = N3.frac (830479964935977312305927) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G002082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082F04AtanH4_exact : hsum (-q11EdgeS003G002082F04AtanDown ^ 2) 4 2 = q11EdgeS003G002082F04AtanH4 := by
  have hBridge1 : q11EdgeS003G002082F04AtanDown = N3.frac (8540986471) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8540986471 : Int) * (8540986471 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (72948449897805033841 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G002082F04AtanDown * q11EdgeS003G002082F04AtanDown) = N3.frac (72948449897805033841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082F04AtanDown ^ 2) = (q11EdgeS003G002082F04AtanDown * q11EdgeS003G002082F04AtanDown) := pow_two q11EdgeS003G002082F04AtanDown
  have hBridge8 : (q11EdgeS003G002082F04AtanDown ^ 2) = N3.frac (72948449897805033841) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082F04AtanDown ^ 2)) = N3.frac (-72948449897805033841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (72948449897805033841) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082F04AtanH4 = N3.frac (830479964935977312305927) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e169a63b90bd259d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-72948449897805033841 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-72948449897805033841 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G002082F04AtanDown ^ 2)) * q11EdgeS003G002082F04AtanH5) = N3.frac (-72948449897805033841) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-72948449897805033841 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830479964935977312305927 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G002082F04AtanDown ^ 2)) * q11EdgeS003G002082F04AtanH5)) = N3.frac (830479964935977312305927) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830479964935977312305927 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830479964935977312305927 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G002082F04AtanDown ^ 2)) * q11EdgeS003G002082F04AtanH5)) = q11EdgeS003G002082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082F04AtanDown ^ 2) 4 1 q11EdgeS003G002082F04AtanH5 q11EdgeS003G002082F04AtanH4 q11EdgeS003G002082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_76e365d089235f12 : q11EdgeS003G002082F04AtanH3 = N3.frac (564766010728767271743292578754986895895708533855) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G002082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082F04AtanH3_exact : hsum (-q11EdgeS003G002082F04AtanDown ^ 2) 3 3 = q11EdgeS003G002082F04AtanH3 := by
  have hBridge1 : q11EdgeS003G002082F04AtanDown = N3.frac (8540986471) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8540986471 : Int) * (8540986471 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (72948449897805033841 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G002082F04AtanDown * q11EdgeS003G002082F04AtanDown) = N3.frac (72948449897805033841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082F04AtanDown ^ 2) = (q11EdgeS003G002082F04AtanDown * q11EdgeS003G002082F04AtanDown) := pow_two q11EdgeS003G002082F04AtanDown
  have hBridge8 : (q11EdgeS003G002082F04AtanDown ^ 2) = N3.frac (72948449897805033841) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082F04AtanDown ^ 2)) = N3.frac (-72948449897805033841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (72948449897805033841) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082F04AtanH3 = N3.frac (564766010728767271743292578754986895895708533855) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_76e365d089235f12
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082F04AtanH4 = N3.frac (830479964935977312305927) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e169a63b90bd259d
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-72948449897805033841 : Int) * (830479964935977312305927 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-60582226113263022255523592430454015979875607 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G002082F04AtanDown ^ 2)) * q11EdgeS003G002082F04AtanH4) = N3.frac (-60582226113263022255523592430454015979875607) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-60582226113263022255523592430454015979875607 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (564766010728767271743292578754986895895708533855 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G002082F04AtanDown ^ 2)) * q11EdgeS003G002082F04AtanH4)) = N3.frac (564766010728767271743292578754986895895708533855) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (564766010728767271743292578754986895895708533855 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (564766010728767271743292578754986895895708533855 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G002082F04AtanDown ^ 2)) * q11EdgeS003G002082F04AtanH4)) = q11EdgeS003G002082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082F04AtanDown ^ 2) 3 2 q11EdgeS003G002082F04AtanH4 q11EdgeS003G002082F04AtanH3 q11EdgeS003G002082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_924f44fffcf1a0cf : q11EdgeS003G002082F04AtanH2 = N3.frac (298725894620178140545616752338608231500264649502040145744780026597371733) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G002082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082F04AtanH2_exact : hsum (-q11EdgeS003G002082F04AtanDown ^ 2) 2 4 = q11EdgeS003G002082F04AtanH2 := by
  have hBridge1 : q11EdgeS003G002082F04AtanDown = N3.frac (8540986471) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8540986471 : Int) * (8540986471 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (72948449897805033841 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G002082F04AtanDown * q11EdgeS003G002082F04AtanDown) = N3.frac (72948449897805033841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082F04AtanDown ^ 2) = (q11EdgeS003G002082F04AtanDown * q11EdgeS003G002082F04AtanDown) := pow_two q11EdgeS003G002082F04AtanDown
  have hBridge8 : (q11EdgeS003G002082F04AtanDown ^ 2) = N3.frac (72948449897805033841) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082F04AtanDown ^ 2)) = N3.frac (-72948449897805033841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (72948449897805033841) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082F04AtanH2 = N3.frac (298725894620178140545616752338608231500264649502040145744780026597371733) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_924f44fffcf1a0cf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082F04AtanH3 = N3.frac (564766010728767271743292578754986895895708533855) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_76e365d089235f12
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-72948449897805033841 : Int) * (564766010728767271743292578754986895895708533855 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-41198805037630699530222189253086681804801571017944385139360769187055 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G002082F04AtanDown ^ 2)) * q11EdgeS003G002082F04AtanH3) = N3.frac (-41198805037630699530222189253086681804801571017944385139360769187055) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-41198805037630699530222189253086681804801571017944385139360769187055 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298725894620178140545616752338608231500264649502040145744780026597371733 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G002082F04AtanDown ^ 2)) * q11EdgeS003G002082F04AtanH3)) = N3.frac (298725894620178140545616752338608231500264649502040145744780026597371733) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298725894620178140545616752338608231500264649502040145744780026597371733 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298725894620178140545616752338608231500264649502040145744780026597371733 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G002082F04AtanDown ^ 2)) * q11EdgeS003G002082F04AtanH3)) = q11EdgeS003G002082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082F04AtanDown ^ 2) 2 3 q11EdgeS003G002082F04AtanH3 q11EdgeS003G002082F04AtanH2 q11EdgeS003G002082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c9256d31eab02776 : q11EdgeS003G002082F04AtanH1 = N3.frac (37622633251704425822855717530659783920386977986502863194941424694433576600299316004441461692027) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G002082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082F04AtanH1_exact : hsum (-q11EdgeS003G002082F04AtanDown ^ 2) 1 5 = q11EdgeS003G002082F04AtanH1 := by
  have hBridge1 : q11EdgeS003G002082F04AtanDown = N3.frac (8540986471) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8540986471 : Int) * (8540986471 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (72948449897805033841 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G002082F04AtanDown * q11EdgeS003G002082F04AtanDown) = N3.frac (72948449897805033841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082F04AtanDown ^ 2) = (q11EdgeS003G002082F04AtanDown * q11EdgeS003G002082F04AtanDown) := pow_two q11EdgeS003G002082F04AtanDown
  have hBridge8 : (q11EdgeS003G002082F04AtanDown ^ 2) = N3.frac (72948449897805033841) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082F04AtanDown ^ 2)) = N3.frac (-72948449897805033841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (72948449897805033841) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082F04AtanH1 = N3.frac (37622633251704425822855717530659783920386977986502863194941424694433576600299316004441461692027) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_c9256d31eab02776
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082F04AtanH2 = N3.frac (298725894620178140545616752338608231500264649502040145744780026597371733) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_924f44fffcf1a0cf
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-72948449897805033841 : Int) * (298725894620178140545616752338608231500264649502040145744780026597371733 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-21791590956877051385158791145524495844157928443638716814450809635389819327146325827721816453 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G002082F04AtanDown ^ 2)) * q11EdgeS003G002082F04AtanH2) = N3.frac (-21791590956877051385158791145524495844157928443638716814450809635389819327146325827721816453) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-21791590956877051385158791145524495844157928443638716814450809635389819327146325827721816453 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37622633251704425822855717530659783920386977986502863194941424694433576600299316004441461692027 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G002082F04AtanDown ^ 2)) * q11EdgeS003G002082F04AtanH2)) = N3.frac (37622633251704425822855717530659783920386977986502863194941424694433576600299316004441461692027) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37622633251704425822855717530659783920386977986502863194941424694433576600299316004441461692027 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37622633251704425822855717530659783920386977986502863194941424694433576600299316004441461692027 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G002082F04AtanDown ^ 2)) * q11EdgeS003G002082F04AtanH2)) = q11EdgeS003G002082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082F04AtanDown ^ 2) 1 4 q11EdgeS003G002082F04AtanH2 q11EdgeS003G002082F04AtanH1 q11EdgeS003G002082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f99a6a1c907dac4e : q11EdgeS003G002082F04AtanH0 = N3.frac (8530252454129893950419232724445889171730039321978559988802434203647677113615551454672158760945691538725348568295934133) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G002082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082F04AtanH0_exact : hsum (-q11EdgeS003G002082F04AtanDown ^ 2) 0 6 = q11EdgeS003G002082F04AtanH0 := by
  have hBridge1 : q11EdgeS003G002082F04AtanDown = N3.frac (8540986471) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8540986471 : Int) * (8540986471 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (72948449897805033841 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G002082F04AtanDown * q11EdgeS003G002082F04AtanDown) = N3.frac (72948449897805033841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082F04AtanDown ^ 2) = (q11EdgeS003G002082F04AtanDown * q11EdgeS003G002082F04AtanDown) := pow_two q11EdgeS003G002082F04AtanDown
  have hBridge8 : (q11EdgeS003G002082F04AtanDown ^ 2) = N3.frac (72948449897805033841) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082F04AtanDown ^ 2)) = N3.frac (-72948449897805033841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (72948449897805033841) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082F04AtanH0 = N3.frac (8530252454129893950419232724445889171730039321978559988802434203647677113615551454672158760945691538725348568295934133) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_f99a6a1c907dac4e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082F04AtanH1 = N3.frac (37622633251704425822855717530659783920386977986502863194941424694433576600299316004441461692027) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_c9256d31eab02776
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-72948449897805033841 : Int) * (37622633251704425822855717530659783920386977986502863194941424694433576600299316004441461692027 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-2744512776785453989946897241462192932541713781613305225118086709287007524313218362243274877823004736836805854885707 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G002082F04AtanDown ^ 2)) * q11EdgeS003G002082F04AtanH1) = N3.frac (-2744512776785453989946897241462192932541713781613305225118086709287007524313218362243274877823004736836805854885707) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-2744512776785453989946897241462192932541713781613305225118086709287007524313218362243274877823004736836805854885707 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8530252454129893950419232724445889171730039321978559988802434203647677113615551454672158760945691538725348568295934133 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G002082F04AtanDown ^ 2)) * q11EdgeS003G002082F04AtanH1)) = N3.frac (8530252454129893950419232724445889171730039321978559988802434203647677113615551454672158760945691538725348568295934133) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8530252454129893950419232724445889171730039321978559988802434203647677113615551454672158760945691538725348568295934133 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8530252454129893950419232724445889171730039321978559988802434203647677113615551454672158760945691538725348568295934133 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G002082F04AtanDown ^ 2)) * q11EdgeS003G002082F04AtanH1)) = q11EdgeS003G002082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082F04AtanDown ^ 2) 0 5 q11EdgeS003G002082F04AtanH1 q11EdgeS003G002082F04AtanH0 q11EdgeS003G002082F04AtanH1_exact hBridge33
theorem q11EdgeS003G002082F04AtanP0_exact : (q11EdgeS003G002082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G002082F04AtanP0 := by
  have hBridge1 : q11EdgeS003G002082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G002082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_68bd93b3b5758ad9 : q11EdgeS003G002082F04AtanP1 = N3.frac (72948449897805033841) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G002082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082F04AtanP1_exact : (q11EdgeS003G002082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G002082F04AtanP1 := by
  have hBridge1 : q11EdgeS003G002082F04AtanP1 = N3.frac (72948449897805033841) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_68bd93b3b5758ad9
  have hBridge2 : q11EdgeS003G002082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G002082F04AtanDown = N3.frac (8540986471) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8540986471 : Int) * (8540986471 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (72948449897805033841 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G002082F04AtanDown * q11EdgeS003G002082F04AtanDown) = N3.frac (72948449897805033841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082F04AtanDown ^ 2) = (q11EdgeS003G002082F04AtanDown * q11EdgeS003G002082F04AtanDown) := pow_two q11EdgeS003G002082F04AtanDown
  have hBridge10 : (q11EdgeS003G002082F04AtanDown ^ 2) = N3.frac (72948449897805033841) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (72948449897805033841 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (72948449897805033841 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082F04AtanP0 * (q11EdgeS003G002082F04AtanDown ^ 2)) = N3.frac (72948449897805033841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (72948449897805033841 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (72948449897805033841 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082F04AtanP0 * (q11EdgeS003G002082F04AtanDown ^ 2)) = q11EdgeS003G002082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082F04AtanDown ^ 2) 0 q11EdgeS003G002082F04AtanP0 q11EdgeS003G002082F04AtanP1 q11EdgeS003G002082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8263a7c06b6f6609 : q11EdgeS003G002082F04AtanP2 = N3.frac (5321476342492571252240804008239155213281) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G002082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082F04AtanP2_exact : (q11EdgeS003G002082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G002082F04AtanP2 := by
  have hBridge1 : q11EdgeS003G002082F04AtanP2 = N3.frac (5321476342492571252240804008239155213281) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_8263a7c06b6f6609
  have hBridge2 : q11EdgeS003G002082F04AtanP1 = N3.frac (72948449897805033841) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_68bd93b3b5758ad9
  have hBridge3 : q11EdgeS003G002082F04AtanDown = N3.frac (8540986471) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8540986471 : Int) * (8540986471 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (72948449897805033841 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G002082F04AtanDown * q11EdgeS003G002082F04AtanDown) = N3.frac (72948449897805033841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082F04AtanDown ^ 2) = (q11EdgeS003G002082F04AtanDown * q11EdgeS003G002082F04AtanDown) := pow_two q11EdgeS003G002082F04AtanDown
  have hBridge10 : (q11EdgeS003G002082F04AtanDown ^ 2) = N3.frac (72948449897805033841) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (72948449897805033841 : Int) * (72948449897805033841 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (5321476342492571252240804008239155213281 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082F04AtanP1 * (q11EdgeS003G002082F04AtanDown ^ 2)) = N3.frac (5321476342492571252240804008239155213281) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5321476342492571252240804008239155213281 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (5321476342492571252240804008239155213281 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082F04AtanP1 * (q11EdgeS003G002082F04AtanDown ^ 2)) = q11EdgeS003G002082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082F04AtanDown ^ 2) 1 q11EdgeS003G002082F04AtanP1 q11EdgeS003G002082F04AtanP2 q11EdgeS003G002082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_214a994ace9180cd : q11EdgeS003G002082F04AtanP3 = N3.frac (388193450352674114628578266323188383577316340249999777642321) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G002082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082F04AtanP3_exact : (q11EdgeS003G002082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G002082F04AtanP3 := by
  have hBridge1 : q11EdgeS003G002082F04AtanP3 = N3.frac (388193450352674114628578266323188383577316340249999777642321) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_214a994ace9180cd
  have hBridge2 : q11EdgeS003G002082F04AtanP2 = N3.frac (5321476342492571252240804008239155213281) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_8263a7c06b6f6609
  have hBridge3 : q11EdgeS003G002082F04AtanDown = N3.frac (8540986471) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8540986471 : Int) * (8540986471 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (72948449897805033841 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G002082F04AtanDown * q11EdgeS003G002082F04AtanDown) = N3.frac (72948449897805033841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082F04AtanDown ^ 2) = (q11EdgeS003G002082F04AtanDown * q11EdgeS003G002082F04AtanDown) := pow_two q11EdgeS003G002082F04AtanDown
  have hBridge10 : (q11EdgeS003G002082F04AtanDown ^ 2) = N3.frac (72948449897805033841) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5321476342492571252240804008239155213281 : Int) * (72948449897805033841 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (388193450352674114628578266323188383577316340249999777642321 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082F04AtanP2 * (q11EdgeS003G002082F04AtanDown ^ 2)) = N3.frac (388193450352674114628578266323188383577316340249999777642321) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (388193450352674114628578266323188383577316340249999777642321 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (388193450352674114628578266323188383577316340249999777642321 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082F04AtanP2 * (q11EdgeS003G002082F04AtanDown ^ 2)) = q11EdgeS003G002082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082F04AtanDown ^ 2) 2 q11EdgeS003G002082F04AtanP2 q11EdgeS003G002082F04AtanP3 q11EdgeS003G002082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e095d1d185c6a935 : q11EdgeS003G002082F04AtanP4 = N3.frac (28318110463708113495340132472340948858789555964244341527465514476535480598784961) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G002082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082F04AtanP4_exact : (q11EdgeS003G002082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G002082F04AtanP4 := by
  have hBridge1 : q11EdgeS003G002082F04AtanP4 = N3.frac (28318110463708113495340132472340948858789555964244341527465514476535480598784961) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_e095d1d185c6a935
  have hBridge2 : q11EdgeS003G002082F04AtanP3 = N3.frac (388193450352674114628578266323188383577316340249999777642321) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_214a994ace9180cd
  have hBridge3 : q11EdgeS003G002082F04AtanDown = N3.frac (8540986471) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8540986471 : Int) * (8540986471 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (72948449897805033841 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G002082F04AtanDown * q11EdgeS003G002082F04AtanDown) = N3.frac (72948449897805033841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082F04AtanDown ^ 2) = (q11EdgeS003G002082F04AtanDown * q11EdgeS003G002082F04AtanDown) := pow_two q11EdgeS003G002082F04AtanDown
  have hBridge10 : (q11EdgeS003G002082F04AtanDown ^ 2) = N3.frac (72948449897805033841) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (388193450352674114628578266323188383577316340249999777642321 : Int) * (72948449897805033841 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (28318110463708113495340132472340948858789555964244341527465514476535480598784961 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082F04AtanP3 * (q11EdgeS003G002082F04AtanDown ^ 2)) = N3.frac (28318110463708113495340132472340948858789555964244341527465514476535480598784961) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28318110463708113495340132472340948858789555964244341527465514476535480598784961 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (28318110463708113495340132472340948858789555964244341527465514476535480598784961 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082F04AtanP3 * (q11EdgeS003G002082F04AtanDown ^ 2)) = q11EdgeS003G002082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082F04AtanDown ^ 2) 3 q11EdgeS003G002082F04AtanP3 q11EdgeS003G002082F04AtanP4 q11EdgeS003G002082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0c8640373531ead2 : q11EdgeS003G002082F04AtanP5 = N3.frac (2065762262362319791383670430341924048572506711645931794230654613109248058717366748904819854086865201) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G002082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082F04AtanP5_exact : (q11EdgeS003G002082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G002082F04AtanP5 := by
  have hBridge1 : q11EdgeS003G002082F04AtanP5 = N3.frac (2065762262362319791383670430341924048572506711645931794230654613109248058717366748904819854086865201) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_0c8640373531ead2
  have hBridge2 : q11EdgeS003G002082F04AtanP4 = N3.frac (28318110463708113495340132472340948858789555964244341527465514476535480598784961) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_e095d1d185c6a935
  have hBridge3 : q11EdgeS003G002082F04AtanDown = N3.frac (8540986471) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8540986471 : Int) * (8540986471 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (72948449897805033841 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G002082F04AtanDown * q11EdgeS003G002082F04AtanDown) = N3.frac (72948449897805033841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082F04AtanDown ^ 2) = (q11EdgeS003G002082F04AtanDown * q11EdgeS003G002082F04AtanDown) := pow_two q11EdgeS003G002082F04AtanDown
  have hBridge10 : (q11EdgeS003G002082F04AtanDown ^ 2) = N3.frac (72948449897805033841) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (28318110463708113495340132472340948858789555964244341527465514476535480598784961 : Int) * (72948449897805033841 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (2065762262362319791383670430341924048572506711645931794230654613109248058717366748904819854086865201 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082F04AtanP4 * (q11EdgeS003G002082F04AtanDown ^ 2)) = N3.frac (2065762262362319791383670430341924048572506711645931794230654613109248058717366748904819854086865201) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2065762262362319791383670430341924048572506711645931794230654613109248058717366748904819854086865201 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (2065762262362319791383670430341924048572506711645931794230654613109248058717366748904819854086865201 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082F04AtanP4 * (q11EdgeS003G002082F04AtanDown ^ 2)) = q11EdgeS003G002082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082F04AtanDown ^ 2) 4 q11EdgeS003G002082F04AtanP4 q11EdgeS003G002082F04AtanP5 q11EdgeS003G002082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_dd4ce890172320f1 : q11EdgeS003G002082F04AtanP6 = N3.frac (150694154896714062691105562727086189947087182286352077540388825610245426921824049283588066034943066471489942937410267041) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS003G002082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082F04AtanP6_exact : (q11EdgeS003G002082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G002082F04AtanP6 := by
  have hBridge1 : q11EdgeS003G002082F04AtanP6 = N3.frac (150694154896714062691105562727086189947087182286352077540388825610245426921824049283588066034943066471489942937410267041) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_dd4ce890172320f1
  have hBridge2 : q11EdgeS003G002082F04AtanP5 = N3.frac (2065762262362319791383670430341924048572506711645931794230654613109248058717366748904819854086865201) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_0c8640373531ead2
  have hBridge3 : q11EdgeS003G002082F04AtanDown = N3.frac (8540986471) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8540986471 : Int) * (8540986471 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (72948449897805033841 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G002082F04AtanDown * q11EdgeS003G002082F04AtanDown) = N3.frac (72948449897805033841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082F04AtanDown ^ 2) = (q11EdgeS003G002082F04AtanDown * q11EdgeS003G002082F04AtanDown) := pow_two q11EdgeS003G002082F04AtanDown
  have hBridge10 : (q11EdgeS003G002082F04AtanDown ^ 2) = N3.frac (72948449897805033841) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2065762262362319791383670430341924048572506711645931794230654613109248058717366748904819854086865201 : Int) * (72948449897805033841 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (150694154896714062691105562727086189947087182286352077540388825610245426921824049283588066034943066471489942937410267041 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082F04AtanP5 * (q11EdgeS003G002082F04AtanDown ^ 2)) = N3.frac (150694154896714062691105562727086189947087182286352077540388825610245426921824049283588066034943066471489942937410267041) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (150694154896714062691105562727086189947087182286352077540388825610245426921824049283588066034943066471489942937410267041 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (150694154896714062691105562727086189947087182286352077540388825610245426921824049283588066034943066471489942937410267041 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082F04AtanP5 * (q11EdgeS003G002082F04AtanDown ^ 2)) = q11EdgeS003G002082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082F04AtanDown ^ 2) 5 q11EdgeS003G002082F04AtanP5 q11EdgeS003G002082F04AtanP6 q11EdgeS003G002082F04AtanP5_exact hBridge19
def q11EdgeS003G002082F04AtanSeries : QI := ⟨((71563725479865794761448434954706124686693517102780852744514488628237244648112768040777950664236157248622401671801630946334332989215971994644693329102209 : Rat) / (45045 * 2 ^ 494)), ((71563725481961183591865195943278038863752924365342531494584568378134687633078012566917926926014171275348887376072060178461173345455013044663383890606719 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS003G002082F04AtanShifted : QI := ⟨((71563725479865794761448434954706124686693517102780852744514488628237244648112768040777950664236157248622401671801630946334332989215971994644693329102209 : Rat) / (45045 * 2 ^ 494)), ((71563725481961183591865195943278038863752924365342531494584568378134687633078012566917926926014171275348887376072060178461173345455013044663383890606719 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS003G002082F04AtanPositive : QI := ⟨((67661300705003575548485014956678208733205241256933612693317058947839007238546020901740584419290413425339591344568109241926901656534731423620158776875531502197637914813 : Rat) / (859165191650390625 * 2 ^ 494)), ((67661300705043541918913792324428618294602532295647051042999890208047341451519481441335595360035598956816947179891862966814995794510879654707559437551842660631324385091 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS003G002082F04AtanValue : QI := ⟨((1692955868623 : Rat) / 1099511627776), ((1692955868625 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_d53db47f58768371 : q11EdgeS003G002082F04AtanSeries.lo = N3.frac (71563725479865794761448434954706124686693517102780852744514488628237244648112768040777950664236157248622401671801630946334332989215971994644693329102209) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G002082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9adeaecb60669be8 : q11EdgeS003G002082F04AtanSeries.hi = N3.frac (71563725481961183591865195943278038863752924365342531494584568378134687633078012566917926926014171275348887376072060178461173345455013044663383890606719) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G002082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082F04AtanSeries_exact : atser q11EdgeS003G002082F04AtanRatio = q11EdgeS003G002082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G002082F04AtanRatio q11EdgeS003G002082F04AtanDown q11EdgeS003G002082F04AtanUp q11EdgeS003G002082F04AtanH0 q11EdgeS003G002082F04AtanP6 q11EdgeS003G002082F04AtanSeries
    q11EdgeS003G002082F04AtanDown_exact q11EdgeS003G002082F04AtanUp_exact q11EdgeS003G002082F04AtanH0_exact q11EdgeS003G002082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082F04AtanDown = N3.frac (8540986471) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G002082F04AtanUp = N3.frac (34163945885) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G002082F04AtanH0 = N3.frac (8530252454129893950419232724445889171730039321978559988802434203647677113615551454672158760945691538725348568295934133) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_f99a6a1c907dac4e
  have hBridge7 : q11EdgeS003G002082F04AtanP6 = N3.frac (150694154896714062691105562727086189947087182286352077540388825610245426921824049283588066034943066471489942937410267041) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_dd4ce890172320f1
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (8540986471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8540986471 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G002082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (8540986471 : Int) * (8530252454129893950419232724445889171730039321978559988802434203647677113615551454672158760945691538725348568295934133 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (72856770804937972307195411477692810387311661513316893816423502025222469077966754869559277717601274597992374706574792954260114643 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G002082F04AtanDown * q11EdgeS003G002082F04AtanH0) = N3.frac (72856770804937972307195411477692810387311661513316893816423502025222469077966754869559277717601274597992374706574792954260114643) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (8540986471 : Int) * (150694154896714062691105562727086189947087182286352077540388825610245426921824049283588066034943066471489942937410267041 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (1287076738231613211800178463284885013589007829765243942215203915616684510328918379573562914341503343988249309840983090573678202311 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G002082F04AtanDown * q11EdgeS003G002082F04AtanP6) = N3.frac (1287076738231613211800178463284885013589007829765243942215203915616684510328918379573562914341503343988249309840983090573678202311) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1287076738231613211800178463284885013589007829765243942215203915616684510328918379573562914341503343988249309840983090573678202311 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (1287076738231613211800178463284885013589007829765243942215203915616684510328918379573562914341503343988249309840983090573678202311 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G002082F04AtanDown * q11EdgeS003G002082F04AtanP6) / (13 : Rat)) = N3.frac (1287076738231613211800178463284885013589007829765243942215203915616684510328918379573562914341503343988249309840983090573678202311) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((72856770804937972307195411477692810387311661513316893816423502025222469077966754869559277717601274597992374706574792954260114643 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (1287076738231613211800178463284885013589007829765243942215203915616684510328918379573562914341503343988249309840983090573678202311 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (71563725479865794761448434954706124686693517102780852744514488628237244648112768040777950664236157248622401671801630946334332989215971994644693329102209 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G002082F04AtanDown * q11EdgeS003G002082F04AtanH0) - ((q11EdgeS003G002082F04AtanDown * q11EdgeS003G002082F04AtanP6) / (13 : Rat))) = N3.frac (71563725479865794761448434954706124686693517102780852744514488628237244648112768040777950664236157248622401671801630946334332989215971994644693329102209) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((72856770804937972307195411477692810387311661513316893816423502025222469077966754869559277717601274597992374706574792954260114643 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (1287076738231613211800178463284885013589007829765243942215203915616684510328918379573562914341503343988249309840983090573678202311 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (71563725479865794770367876750651204244468753853345105888686312888510385167664131176001574320815561619067192668188249120172900706413984812320283271117439 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G002082F04AtanDown * q11EdgeS003G002082F04AtanH0) + ((q11EdgeS003G002082F04AtanDown * q11EdgeS003G002082F04AtanP6) / (13 : Rat))) = N3.frac (71563725479865794770367876750651204244468753853345105888686312888510385167664131176001574320815561619067192668188249120172900706413984812320283271117439) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((34163945885 : Int) * 274877906944 - (8540986471 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS003G002082F04AtanUp - q11EdgeS003G002082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((71563725479865794770367876750651204244468753853345105888686312888510385167664131176001574320815561619067192668188249120172900706413984812320283271117439 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (71563725481961183591865195943278038863752924365342531494584568378134687633078012566917926926014171275348887376072060178461173345455013044663383890606719 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G002082F04AtanDown * q11EdgeS003G002082F04AtanH0) + ((q11EdgeS003G002082F04AtanDown * q11EdgeS003G002082F04AtanP6) / (13 : Rat))) + (q11EdgeS003G002082F04AtanUp - q11EdgeS003G002082F04AtanDown)) = N3.frac (71563725481961183591865195943278038863752924365342531494584568378134687633078012566917926926014171275348887376072060178461173345455013044663383890606719) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G002082F04AtanSeries.lo = N3.frac (71563725479865794761448434954706124686693517102780852744514488628237244648112768040777950664236157248622401671801630946334332989215971994644693329102209) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d53db47f58768371
  have hBridge52 : q11EdgeS003G002082F04AtanSeries.hi = N3.frac (71563725481961183591865195943278038863752924365342531494584568378134687633078012566917926926014171275348887376072060178461173345455013044663383890606719) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9adeaecb60669be8
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (71563725479865794761448434954706124686693517102780852744514488628237244648112768040777950664236157248622401671801630946334332989215971994644693329102209 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (71563725479865794761448434954706124686693517102780852744514488628237244648112768040777950664236157248622401671801630946334332989215971994644693329102209 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G002082F04AtanDown * q11EdgeS003G002082F04AtanH0) - ((q11EdgeS003G002082F04AtanDown * q11EdgeS003G002082F04AtanP6) / (13 : Rat))) = q11EdgeS003G002082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (71563725481961183591865195943278038863752924365342531494584568378134687633078012566917926926014171275348887376072060178461173345455013044663383890606719 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (71563725481961183591865195943278038863752924365342531494584568378134687633078012566917926926014171275348887376072060178461173345455013044663383890606719 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G002082F04AtanDown * q11EdgeS003G002082F04AtanH0) + ((q11EdgeS003G002082F04AtanDown * q11EdgeS003G002082F04AtanP6) / (13 : Rat))) + (q11EdgeS003G002082F04AtanUp - q11EdgeS003G002082F04AtanDown)) = q11EdgeS003G002082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_673a583479915867 : q11EdgeS003G002082F04AtanShifted.lo = N3.frac (71563725479865794761448434954706124686693517102780852744514488628237244648112768040777950664236157248622401671801630946334332989215971994644693329102209) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G002082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ca9a2ecf23a27a5c : q11EdgeS003G002082F04AtanShifted.hi = N3.frac (71563725481961183591865195943278038863752924365342531494584568378134687633078012566917926926014171275348887376072060178461173345455013044663383890606719) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G002082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082F04AtanShifted_exact : atanS q11EdgeS003G002082F04AtanReduced = q11EdgeS003G002082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G002082F04AtanReduced q11EdgeS003G002082F04AtanRatio q11EdgeS003G002082F04AtanIndex q11EdgeS003G002082F04AtanSeries q11EdgeS003G002082F04AtanShifted
    q11EdgeS003G002082F04AtanIndex_exact q11EdgeS003G002082F04AtanRatio_exact q11EdgeS003G002082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082F04AtanSeries.lo = N3.frac (71563725479865794761448434954706124686693517102780852744514488628237244648112768040777950664236157248622401671801630946334332989215971994644693329102209) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d53db47f58768371
  have hBridge5 : q11EdgeS003G002082F04AtanSeries.hi = N3.frac (71563725481961183591865195943278038863752924365342531494584568378134687633078012566917926926014171275348887376072060178461173345455013044663383890606719) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9adeaecb60669be8
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (71563725479865794761448434954706124686693517102780852744514488628237244648112768040777950664236157248622401671801630946334332989215971994644693329102209 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (71563725479865794761448434954706124686693517102780852744514488628237244648112768040777950664236157248622401671801630946334332989215971994644693329102209 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G002082F04AtanSeries.lo) = N3.frac (71563725479865794761448434954706124686693517102780852744514488628237244648112768040777950664236157248622401671801630946334332989215971994644693329102209) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (71563725481961183591865195943278038863752924365342531494584568378134687633078012566917926926014171275348887376072060178461173345455013044663383890606719 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (71563725481961183591865195943278038863752924365342531494584568378134687633078012566917926926014171275348887376072060178461173345455013044663383890606719 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G002082F04AtanSeries.hi) = N3.frac (71563725481961183591865195943278038863752924365342531494584568378134687633078012566917926926014171275348887376072060178461173345455013044663383890606719) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G002082F04AtanShifted.lo = N3.frac (71563725479865794761448434954706124686693517102780852744514488628237244648112768040777950664236157248622401671801630946334332989215971994644693329102209) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_673a583479915867
  have hBridge17 : q11EdgeS003G002082F04AtanShifted.hi = N3.frac (71563725481961183591865195943278038863752924365342531494584568378134687633078012566917926926014171275348887376072060178461173345455013044663383890606719) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ca9a2ecf23a27a5c
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (71563725479865794761448434954706124686693517102780852744514488628237244648112768040777950664236157248622401671801630946334332989215971994644693329102209 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (71563725479865794761448434954706124686693517102780852744514488628237244648112768040777950664236157248622401671801630946334332989215971994644693329102209 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G002082F04AtanSeries.lo) = q11EdgeS003G002082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (71563725481961183591865195943278038863752924365342531494584568378134687633078012566917926926014171275348887376072060178461173345455013044663383890606719 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (71563725481961183591865195943278038863752924365342531494584568378134687633078012566917926926014171275348887376072060178461173345455013044663383890606719 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G002082F04AtanSeries.hi) = q11EdgeS003G002082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G002082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a7843b51861ce724 : q11EdgeS003G002082F04AtanPositive.lo = N3.frac (67661300705003575548485014956678208733205241256933612693317058947839007238546020901740584419290413425339591344568109241926901656534731423620158776875531502197637914813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G002082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d4882ec5e7e9f4f1 : q11EdgeS003G002082F04AtanPositive.hi = N3.frac (67661300705043541918913792324428618294602532295647051042999890208047341451519481441335595360035598956816947179891862966814995794510879654707559437551842660631324385091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G002082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082F04AtanPositive_exact : atanP q11EdgeS003G002082F04AtanMagnitude = q11EdgeS003G002082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G002082F04AtanMagnitude q11EdgeS003G002082F04AtanReduced q11EdgeS003G002082F04AtanShifted q11EdgeS003G002082F04AtanPositive
    q11EdgeS003G002082F04AtanReduced_exact q11EdgeS003G002082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082F04AtanMagnitude = N3.frac (34725131231020398670909) (1078976769550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1078976769550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1078976769549999999999 rfl
  have hInt7 : (1 : Int) * 1078976769550000000000 < (34725131231020398670909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33646154461470398670908 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G002082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G002082F04AtanShifted.lo = N3.frac (71563725479865794761448434954706124686693517102780852744514488628237244648112768040777950664236157248622401671801630946334332989215971994644693329102209) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_673a583479915867
  have hBridge24 : q11EdgeS003G002082F04AtanShifted.hi = N3.frac (71563725481961183591865195943278038863752924365342531494584568378134687633078012566917926926014171275348887376072060178461173345455013044663383890606719) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ca9a2ecf23a27a5c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (71563725481961183591865195943278038863752924365342531494584568378134687633078012566917926926014171275348887376072060178461173345455013044663383890606719 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (67661300705003575548485014956678208733205241256933612693317058947839007238546020901740584419290413425339591344568109241926901656534731423620158776875531502197637914813 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G002082F04AtanShifted.hi) = N3.frac (67661300705003575548485014956678208733205241256933612693317058947839007238546020901740584419290413425339591344568109241926901656534731423620158776875531502197637914813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (71563725479865794761448434954706124686693517102780852744514488628237244648112768040777950664236157248622401671801630946334332989215971994644693329102209 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (67661300705043541918913792324428618294602532295647051042999890208047341451519481441335595360035598956816947179891862966814995794510879654707559437551842660631324385091 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G002082F04AtanShifted.lo) = N3.frac (67661300705043541918913792324428618294602532295647051042999890208047341451519481441335595360035598956816947179891862966814995794510879654707559437551842660631324385091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G002082F04AtanPositive.lo = N3.frac (67661300705003575548485014956678208733205241256933612693317058947839007238546020901740584419290413425339591344568109241926901656534731423620158776875531502197637914813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a7843b51861ce724
  have hBridge46 : q11EdgeS003G002082F04AtanPositive.hi = N3.frac (67661300705043541918913792324428618294602532295647051042999890208047341451519481441335595360035598956816947179891862966814995794510879654707559437551842660631324385091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d4882ec5e7e9f4f1
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (67661300705003575548485014956678208733205241256933612693317058947839007238546020901740584419290413425339591344568109241926901656534731423620158776875531502197637914813 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (67661300705003575548485014956678208733205241256933612693317058947839007238546020901740584419290413425339591344568109241926901656534731423620158776875531502197637914813 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G002082F04AtanShifted.hi) = q11EdgeS003G002082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (67661300705043541918913792324428618294602532295647051042999890208047341451519481441335595360035598956816947179891862966814995794510879654707559437551842660631324385091 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (67661300705043541918913792324428618294602532295647051042999890208047341451519481441335595360035598956816947179891862966814995794510879654707559437551842660631324385091 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G002082F04AtanShifted.lo) = q11EdgeS003G002082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G002082F04AtanValue_exact : atanI q11EdgeS003G002082F04AtanArgument = q11EdgeS003G002082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G002082F04AtanArgument q11EdgeS003G002082F04AtanMagnitude q11EdgeS003G002082F04AtanPositive q11EdgeS003G002082F04AtanValue
    q11EdgeS003G002082F04AtanMagnitude_exact q11EdgeS003G002082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082F04AtanArgument = N3.frac (34725131231020398670909) (1078976769550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1078976769550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1078976769549999999999 rfl
  have hInt7 : (0 : Int) * 1078976769550000000000 ≤ (34725131231020398670909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34725131231020398670909 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G002082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G002082F04AtanPositive.lo = N3.frac (67661300705003575548485014956678208733205241256933612693317058947839007238546020901740584419290413425339591344568109241926901656534731423620158776875531502197637914813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a7843b51861ce724
  have hBridge10 : q11EdgeS003G002082F04AtanPositive.hi = N3.frac (67661300705043541918913792324428618294602532295647051042999890208047341451519481441335595360035598956816947179891862966814995794510879654707559437551842660631324385091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d4882ec5e7e9f4f1
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1692955868623 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (67661300705003575548485014956678208733205241256933612693317058947839007238546020901740584419290413425339591344568109241926901656534731423620158776875531502197637914813 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 32991399053031734960247525475911329397453327236433725866089011690182520009456223671839250647713481323855146620050971005245561957424152060948403137691384978296052645888 rfl
  have hInt13 : (67661300705003575548485014956678208733205241256933612693317058947839007238546020901740584419290413425339591344568109241926901656534731423620158776875531502197637914813 : Int) * 1099511627776 < ((1692955868623 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10952089524775724434309989279099038178310923806173657099676839949294001857773883315135495731191204876424354665062704409856142437723829442683422167908615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS003G002082F04AtanPositive.lo) = N3.frac (1692955868623) 1099511627776 := root129_rdn_cert (1692955868623 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1692955868625 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (67661300705043541918913792324428618294602532295647051042999890208047341451519481441335595360035598956816947179891862966814995794510879654707559437551842660631324385091 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 32991399481667870254451394863510644834319508859419235132326127438587453120039895952132530418599995704768303345188964678622137387847077502225292684586226466087675887615 rfl
  have hInt17 : (67661300705043541918913792324428618294602532295647051042999890208047341451519481441335595360035598956816947179891862966814995794510879654707559437551842660631324385091 : Int) * 1099511627776 ≤ (1692955868625 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10952089096139589140106119891499722741444742183188147833439724200889068747190211034842215960304690495511197939924710736479567007300904001406532621013773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS003G002082F04AtanPositive.hi) = N3.frac (1692955868625) 1099511627776 := root129_rup_cert (1692955868625 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G002082F04AtanValue.lo = N3.frac (1692955868623) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G002082F04AtanValue.hi = N3.frac (1692955868625) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1692955868623 : Int) * 1099511627776 = (1692955868623 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G002082F04AtanPositive.lo) = q11EdgeS003G002082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1692955868625 : Int) * 1099511627776 = (1692955868625 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G002082F04AtanPositive.hi) = q11EdgeS003G002082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G002082F04 : EV := ⟨⟨((3699349800303 : Rat) / 549755813888), ((3699349800443 : Rat) / 549755813888)⟩, ⟨((2121691793601 : Rat) / 1099511627776), ((4243383587283 : Rat) / 2199023255552)⟩, ⟨((1692955868623 : Rat) / 1099511627776), ((1692955868625 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G002082F04AtU_exact : edge q11EdgeS003G002082F04U q11EdgeS003G002082Y = q11EdgeS003G002082F04 := by
  refine q11Edge082_exact q11EdgeS003G002082F04U q11EdgeS003G002082Y q11EdgeS003G002082F04LogArgument q11EdgeS003G002082F04AtanArgument q11EdgeS003G002082F04LogValue q11EdgeS003G002082F04AtanValue q11EdgeS003G002082F04
    q11EdgeS003G002082F04LogArgument_exact q11EdgeS003G002082F04AtanArgument_exact q11EdgeS003G002082F04LogValue_exact q11EdgeS003G002082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082F04U = N3.frac (34725131231020398670909) (5044400025523104205000) := rfl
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
  have hInt18 : (0 : Int) * 5044400025523104205000 ≤ (34725131231020398670909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34725131231020398670909 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G002082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1008880005104620841 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008880005104620840 rfl
  have hInt22 : (0 : Int) * 1008880005104620841 ≤ (215795353910000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 215795353910000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G002082F04LogValue.lo = N3.frac (2121691793601) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G002082F04LogValue.hi = N3.frac (4243383587283) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2121691793601 : Int) * (1099511627776 : Int) = (2121691793601 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082F04LogValue.lo) = N3.frac (2121691793601) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4243383587283 : Int) * (2199023255552 : Int) = (4243383587283 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082F04LogValue.hi) = N3.frac (4243383587283) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G002082F04AtanValue.lo = N3.frac (1692955868623) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G002082F04AtanValue.hi = N3.frac (1692955868625) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2121691793601 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1022180165825 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082F04LogValue.lo) - (1 : Rat)) = N3.frac (1022180165825) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (221855059328648170013440815923200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34725131231020398670909 : Int) * (1022180165825 : Int) * (221855059328648170013440815923200 : Int) = (1419813616000772699895494848939397 : Int) * 5044400025523104205000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G002082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082F04LogValue.lo) - (1 : Rat))) = N3.frac (1419813616000772699895494848939397) (221855059328648170013440815923200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1008880005104620841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8666213255025319141150031872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (215795353910000000 : Int) * (1692955868623 : Int) * (8666213255025319141150031872 : Int) = (2854156334558685541921328125 : Int) * 1008880005104620841 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G002082Y * q11EdgeS003G002082F04AtanValue.lo) = N3.frac (2854156334558685541921328125) (8666213255025319141150031872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (221855059328648170013440815923200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8666213255025319141150031872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (221855059328648170013440815923200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1419813616000772699895494848939397 : Int) * 8666213255025319141150031872 + (2854156334558685541921328125 : Int) * 221855059328648170013440815923200) * (221855059328648170013440815923200 : Int) = (1492880018165475049768680848939397 : Int) * 221855059328648170013440815923200 * 8666213255025319141150031872 := rfl
  have hBridge57 : ((q11EdgeS003G002082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082F04AtanValue.lo)) = N3.frac (1492880018165475049768680848939397) (221855059328648170013440815923200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4243383587283 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2044360331731 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082F04LogValue.hi) - (1 : Rat)) = N3.frac (2044360331731) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11092752966432408500672040796160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (34725131231020398670909 : Int) * (2044360331731 : Int) * (11092752966432408500672040796160000 : Int) = (70990680802851370624487394739313479 : Int) * 5044400025523104205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G002082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082F04LogValue.hi) - (1 : Rat))) = N3.frac (70990680802851370624487394739313479) (11092752966432408500672040796160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1008880005104620841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8666213255025319141150031872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (215795353910000000 : Int) * (1692955868625 : Int) * (8666213255025319141150031872 : Int) = (2854156334562057344326171875 : Int) * 1008880005104620841 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G002082Y * q11EdgeS003G002082F04AtanValue.hi) = N3.frac (2854156334562057344326171875) (8666213255025319141150031872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11092752966432408500672040796160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8666213255025319141150031872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11092752966432408500672040796160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((70990680802851370624487394739313479 : Int) * 8666213255025319141150031872 + (2854156334562057344326171875 : Int) * 11092752966432408500672040796160000) * (11092752966432408500672040796160000 : Int) = (74644000911090804025224894739313479 : Int) * 11092752966432408500672040796160000 * 8666213255025319141150031872 := rfl
  have hBridge77 : ((q11EdgeS003G002082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082F04AtanValue.hi)) = N3.frac (74644000911090804025224894739313479) (11092752966432408500672040796160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (221855059328648170013440815923200 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7398699600606 : Int) * 221855059328648170013440815923200 ≤ (1492880018165475049768680848939397 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 96271323139542058795353476431872 rfl
  have hInt80 : (1492880018165475049768680848939397 : Int) * 1099511627776 < ((7398699600606 : Int)+1) * 221855059328648170013440815923200 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125583736189106111218087339491327 rfl
  have hBridge81 : (rdn ((q11EdgeS003G002082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082F04AtanValue.lo))) = N3.frac (7398699600606) 1099511627776 := root129_rdn_cert (7398699600606 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11092752966432408500672040796160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7398699600886 : Int)-1) * 11092752966432408500672040796160000 < (74644000911090804025224894739313479 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7316409268127486473392835425992703 rfl
  have hInt84 : (74644000911090804025224894739313479 : Int) * 1099511627776 ≤ (7398699600886 : Int) * 11092752966432408500672040796160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3776343698304922027279205370167296 rfl
  have hBridge85 : (rup ((q11EdgeS003G002082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082F04AtanValue.hi))) = N3.frac (7398699600886) 1099511627776 := root129_rup_cert (7398699600886 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G002082F04.g.lo = N3.frac (3699349800303) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7398699600606 : Int) * 549755813888 = (3699349800303 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G002082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082F04AtanValue.lo))) = q11EdgeS003G002082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G002082F04.g.hi = N3.frac (3699349800443) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7398699600886 : Int) * 549755813888 = (3699349800443 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G002082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082F04AtanValue.hi))) = q11EdgeS003G002082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G002082F04.l.lo = N3.frac (2121691793601) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2121691793601 : Int) * 1099511627776 = (2121691793601 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082F04LogValue.lo) = q11EdgeS003G002082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G002082F04.l.hi = N3.frac (4243383587283) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4243383587283 : Int) * 2199023255552 = (4243383587283 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082F04LogValue.hi) = q11EdgeS003G002082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G002082F04.a.lo = N3.frac (1692955868623) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1692955868623 : Int) * 1099511627776 = (1692955868623 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G002082F04AtanValue.lo = q11EdgeS003G002082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G002082F04.a.hi = N3.frac (1692955868625) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1692955868625 : Int) * 1099511627776 = (1692955868625 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G002082F04AtanValue.hi = q11EdgeS003G002082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G002082F04_exact : edge (q11EdgeS003G002082X + frequencyEdge 4) q11EdgeS003G002082Y = q11EdgeS003G002082F04 := by
  rw [q11EdgeS003G002082F04U_exact]
  exact q11EdgeS003G002082F04AtU_exact

end Li2Lean.P0.Q11Data
end
