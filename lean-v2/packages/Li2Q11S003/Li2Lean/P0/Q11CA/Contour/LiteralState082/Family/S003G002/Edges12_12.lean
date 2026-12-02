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
def q11EdgeS003G002082F03U : Rat := ((29680731205497294465909 : Rat) / 5044400025523104205000)
def q11EdgeS003G002082F03LogArgument : Rat := ((882109995762209432577207931766513717563196281 : Rat) / 25445971617497494354832848259288682025000000)
def q11EdgeS003G002082F03AtanArgument : Rat := ((29680731205497294465909 : Rat) / 1078976769550000000000)
theorem q11EdgeS003G002082F03U_exact : q11EdgeS003G002082X + frequencyEdge 3 = q11EdgeS003G002082F03U := by
  have hBridge1 : q11EdgeS003G002082X = N3.frac (12025331116166429748409) (5044400025523104205000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12025331116166429748409 : Int) * 2 + (7 : Int) * 5044400025523104205000) * (5044400025523104205000 : Int) = (29680731205497294465909 : Int) * 5044400025523104205000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G002082X + frequencyEdge 3) = N3.frac (29680731205497294465909) (5044400025523104205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G002082F03U = N3.frac (29680731205497294465909) (5044400025523104205000) := rfl
  have hInt9 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29680731205497294465909 : Int) * 5044400025523104205000 = (29680731205497294465909 : Int) * 5044400025523104205000 := rfl
  have hBridge12 : (q11EdgeS003G002082X + frequencyEdge 3) = q11EdgeS003G002082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G002082F03LogArgument_exact : q11EdgeS003G002082F03U ^ 2 + q11EdgeS003G002082Y ^ 2 = q11EdgeS003G002082F03LogArgument := by
  have hBridge1 : q11EdgeS003G002082F03U = N3.frac (29680731205497294465909) (5044400025523104205000) := rfl
  have hInt2 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25445971617497494354832848259288682025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29680731205497294465909 : Int) * (29680731205497294465909 : Int) * (25445971617497494354832848259288682025000000 : Int) = (880945804892980878770005431766513717563196281 : Int) * 5044400025523104205000 * 5044400025523104205000 := rfl
  have hBridge6 : (q11EdgeS003G002082F03U * q11EdgeS003G002082F03U) = N3.frac (880945804892980878770005431766513717563196281) (25445971617497494354832848259288682025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082F03U ^ 2) = (q11EdgeS003G002082F03U * q11EdgeS003G002082F03U) := pow_two q11EdgeS003G002082F03U
  have hBridge8 : (q11EdgeS003G002082F03U ^ 2) = N3.frac (880945804892980878770005431766513717563196281) (25445971617497494354832848259288682025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((880945804892980878770005431766513717563196281 : Int) * 1017838864699899774193313930371547281 + (46567634769142152288100000000000000 : Int) * 25445971617497494354832848259288682025000000) * (25445971617497494354832848259288682025000000 : Int) = (882109995762209432577207931766513717563196281 : Int) * 25445971617497494354832848259288682025000000 * 1017838864699899774193313930371547281 := rfl
  have hBridge21 : ((q11EdgeS003G002082F03U ^ 2) + (q11EdgeS003G002082Y ^ 2)) = N3.frac (882109995762209432577207931766513717563196281) (25445971617497494354832848259288682025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G002082F03LogArgument = N3.frac (882109995762209432577207931766513717563196281) (25445971617497494354832848259288682025000000) := rfl
  have hInt23 : (25445971617497494354832848259288682025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25445971617497494354832848259288682025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (882109995762209432577207931766513717563196281 : Int) * 25445971617497494354832848259288682025000000 = (882109995762209432577207931766513717563196281 : Int) * 25445971617497494354832848259288682025000000 := rfl
  have hBridge26 : ((q11EdgeS003G002082F03U ^ 2) + (q11EdgeS003G002082Y ^ 2)) = q11EdgeS003G002082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G002082F03AtanArgument_exact : q11EdgeS003G002082F03U / q11EdgeS003G002082Y = q11EdgeS003G002082F03AtanArgument := by
  have hBridge1 : q11EdgeS003G002082F03U = N3.frac (29680731205497294465909) (5044400025523104205000) := rfl
  have hBridge2 : q11EdgeS003G002082Y = N3.frac (215795353910000000) (1008880005104620841) := rfl
  have hInt3 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1008880005104620841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1078976769550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (215795353910000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29680731205497294465909 : Int) * 1008880005104620841 * (1078976769550000000000 : Int) = (29680731205497294465909 : Int) * 5044400025523104205000 * (215795353910000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G002082F03U / q11EdgeS003G002082Y) = N3.frac (29680731205497294465909) (1078976769550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G002082F03AtanArgument = N3.frac (29680731205497294465909) (1078976769550000000000) := rfl
  have hInt10 : (1078976769550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1078976769550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (29680731205497294465909 : Int) * 1078976769550000000000 = (29680731205497294465909 : Int) * 1078976769550000000000 := rfl
  have hBridge13 : (q11EdgeS003G002082F03U / q11EdgeS003G002082Y) = q11EdgeS003G002082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G002082F03LogK : Int := 5
def q11EdgeS003G002082F03LogDown : Rat := ((595557307101 : Rat) / 549755813888)
def q11EdgeS003G002082F03LogUp : Rat := ((1191114614203 : Rat) / 1099511627776)
def q11EdgeS003G002082F03LogY : Rat := ((45801493213 : Rat) / 1145313120989)
theorem q11EdgeS003G002082F03LogK_exact : logRed q11EdgeS003G002082F03LogArgument = q11EdgeS003G002082F03LogK := by
  have hBridge1 : q11EdgeS003G002082F03LogArgument = N3.frac (882109995762209432577207931766513717563196281) (25445971617497494354832848259288682025000000) := rfl
  have hInt2 : (25445971617497494354832848259288682025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (9002390782131057656250367196589289993250121 : Int) * 882109995762209432577207931766513717563196281 + (-312076858924688002523646147293524434386492810 : Int) * 25445971617497494354832848259288682025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G002082F03LogArgument.num = (882109995762209432577207931766513717563196281 : Int) ∧ q11EdgeS003G002082F03LogArgument.den = (25445971617497494354832848259288682025000000 : Nat) := N3.canonical hInt2 (9002390782131057656250367196589289993250121) (-312076858924688002523646147293524434386492810) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 882109995762209432577207931766513717563196281 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (882109995762209432577207931766513717563196281 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 882109995762209432577207931766513717563196281 = 149 := N3.log2 hInt5 hInt6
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
  have hInt21 : (882109995762209432577207931766513717563196281 : Int) * 1 * (814271091759919819354651144297237824800000000 : Int) = (882109995762209432577207931766513717563196281 : Int) * 25445971617497494354832848259288682025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS003G002082F03LogArgument / pow2z (5 : Int)) = N3.frac (882109995762209432577207931766513717563196281) (814271091759919819354651144297237824800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (814271091759919819354651144297237824800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 814271091759919819354651144297237824799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (882109995762209432577207931766513717563196281 : Int) * 3 ≤ (4 : Int) * 814271091759919819354651144297237824800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 610754379753050979686980781889410146510411157 rfl
  have hBridge42 : (q11EdgeS003G002082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (814271091759919819354651144297237824800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 814271091759919819354651144297237824799999999 rfl
  have hInt45 : (2 : Int) * 814271091759919819354651144297237824800000000 ≤ (882109995762209432577207931766513717563196281 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1017787803766788659022321506705065503089588843 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G002082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS003G002082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G002082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 882109995762209432577207931766513717563196281 : Int) - (Nat.log2 25445971617497494354832848259288682025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G002082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS003G002082F03LogDown_exact : rdn (q11EdgeS003G002082F03LogArgument / pow2z q11EdgeS003G002082F03LogK) = q11EdgeS003G002082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G002082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G002082F03LogK]
  have hBridge8 : pow2z q11EdgeS003G002082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082F03LogArgument = N3.frac (882109995762209432577207931766513717563196281) (25445971617497494354832848259288682025000000) := rfl
  have hInt10 : (25445971617497494354832848259288682025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (814271091759919819354651144297237824800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (882109995762209432577207931766513717563196281 : Int) * 1 * (814271091759919819354651144297237824800000000 : Int) = (882109995762209432577207931766513717563196281 : Int) * 25445971617497494354832848259288682025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082F03LogArgument / pow2z q11EdgeS003G002082F03LogK) = N3.frac (882109995762209432577207931766513717563196281) (814271091759919819354651144297237824800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (814271091759919819354651144297237824800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1191114614202 : Int) * 814271091759919819354651144297237824800000000 ≤ (882109995762209432577207931766513717563196281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 529118202118385499915572665649395262099501056 rfl
  have hInt18 : (882109995762209432577207931766513717563196281 : Int) * 1099511627776 < ((1191114614202 : Int)+1) * 814271091759919819354651144297237824800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 285152889641534319439078478647842562700498943 rfl
  have hBridge19 : (rdn (q11EdgeS003G002082F03LogArgument / pow2z q11EdgeS003G002082F03LogK)) = N3.frac (1191114614202) 1099511627776 := root129_rdn_cert (1191114614202 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G002082F03LogDown = N3.frac (595557307101) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1191114614202 : Int) * 549755813888 = (595557307101 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G002082F03LogArgument / pow2z q11EdgeS003G002082F03LogK)) = q11EdgeS003G002082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G002082F03LogUp_exact : rup (q11EdgeS003G002082F03LogArgument / pow2z q11EdgeS003G002082F03LogK) = q11EdgeS003G002082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G002082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G002082F03LogK]
  have hBridge8 : pow2z q11EdgeS003G002082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082F03LogArgument = N3.frac (882109995762209432577207931766513717563196281) (25445971617497494354832848259288682025000000) := rfl
  have hInt10 : (25445971617497494354832848259288682025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (814271091759919819354651144297237824800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (882109995762209432577207931766513717563196281 : Int) * 1 * (814271091759919819354651144297237824800000000 : Int) = (882109995762209432577207931766513717563196281 : Int) * 25445971617497494354832848259288682025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082F03LogArgument / pow2z q11EdgeS003G002082F03LogK) = N3.frac (882109995762209432577207931766513717563196281) (814271091759919819354651144297237824800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (814271091759919819354651144297237824800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1191114614203 : Int)-1) * 814271091759919819354651144297237824800000000 < (882109995762209432577207931766513717563196281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 529118202118385499915572665649395262099501055 rfl
  have hInt18 : (882109995762209432577207931766513717563196281 : Int) * 1099511627776 ≤ (1191114614203 : Int) * 814271091759919819354651144297237824800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 285152889641534319439078478647842562700498944 rfl
  have hBridge19 : (rup (q11EdgeS003G002082F03LogArgument / pow2z q11EdgeS003G002082F03LogK)) = N3.frac (1191114614203) 1099511627776 := root129_rup_cert (1191114614203 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G002082F03LogUp = N3.frac (1191114614203) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1191114614203 : Int) * 1099511627776 = (1191114614203 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G002082F03LogArgument / pow2z q11EdgeS003G002082F03LogK)) = q11EdgeS003G002082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G002082F03LogY_exact : logCoordinate q11EdgeS003G002082F03LogDown = q11EdgeS003G002082F03LogY := by
  have hBridge1 : q11EdgeS003G002082F03LogDown = N3.frac (595557307101) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((595557307101 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (45801493213 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G002082F03LogDown - (1 : Rat)) = N3.frac (45801493213) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((595557307101 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1145313120989 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G002082F03LogDown + (1 : Rat)) = N3.frac (1145313120989) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1145313120989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1145313120989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (45801493213 : Int) * 549755813888 * (1145313120989 : Int) = (45801493213 : Int) * 549755813888 * (1145313120989 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G002082F03LogDown - (1 : Rat)) / (q11EdgeS003G002082F03LogDown + (1 : Rat))) = N3.frac (45801493213) (1145313120989) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G002082F03LogDown = ((q11EdgeS003G002082F03LogDown - (1 : Rat)) / (q11EdgeS003G002082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G002082F03LogDown = N3.frac (45801493213) (1145313120989) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G002082F03LogY = N3.frac (45801493213) (1145313120989) := rfl
  have hInt23 : (1145313120989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1145313120989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (45801493213 : Int) * 1145313120989 = (45801493213 : Int) * 1145313120989 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G002082F03LogDown = q11EdgeS003G002082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G002082F03LogH0 : Rat := ((1923442611319744857094893097096586211026817757110313857822883158898991691713252047792546226813413215466218945850649656864084 : Rat) / 1922416831606921585766558484342709817048151184380650399370766852570389337622438393332473586722432978051301184998978925727495)
def q11EdgeS003G002082F03LogH1 : Rat := ((488984205726112894107014805286821839530373499273965355914073416199804386022417921571192814320897381 : Rat) / 1465544763331783475079581898345491038024667022436652316735619258567040385535078607870586932031286095)
def q11EdgeS003G002082F03LogH2 : Rat := ((223705696369416781485496597632947169093819306325185648580585914228597525664 : Rat) / 1117250649295386710046262382849245869122921953150841376550826124195294052695)
def q11EdgeS003G002082F03LogH3 : Rat := ((170558239462938037610244854818394777564825398956575 : Rat) / 1192422546492851386960989191219730886621756698774213)
def q11EdgeS003G002082F03LogH4 : Rat := ((14448043587230065641289652 : Rat) / 129862472365846811481473979)
def q11EdgeS003G002082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G002082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G002082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G002082F03LogP1 : Rat := ((2097776780540485063369 : Rat) / 1311742145109563752338121)
def q11EdgeS003G002082F03LogP2 : Rat := ((4400667420974802432036757647364991945630161 : Rat) / 1720667455256639808024515427445499114894309810641)
def q11EdgeS003G002082F03LogP3 : Rat := ((9231617934601920516905698191361350561203337241067672170722672409 : Rat) / 2257072018778559010194469460301506806308933238688568437476416412515745561)
def q11EdgeS003G002082F03LogP4 : Rat := ((19365873750029019008152087023894715319487457969270434530026956421557224403503392885921 : Rat) / 2960696491579360555716327067364628359645791964518489528758826784983919970777936581556741276830881)
def q11EdgeS003G002082F03LogP5 : Rat := ((40625280287689365902460566871475625244630408655798864898722616816874422069702326156689547243933515472927849 : Rat) / 3883670366882669870235471685540827913228588251274041210850034045596746136610986653196916336812995915255153909088846314601)
def q11EdgeS003G002082F03LogP6 : Rat := ((85222769690463828833780695528997638332720656348928833684211172823381038111162958404348287764801780788276085658754570470729863281 : Rat) / 5094374097953119837149581646759177712525847405194414638060287155666486509875701610280715805639842092609955914568913951769289357619087747691204721)
theorem q11EdgeS003G002082F03LogH6_exact : hsum (q11EdgeS003G002082F03LogY ^ 2) 6 0 = q11EdgeS003G002082F03LogH6 := by
  have hBridge1 : q11EdgeS003G002082F03LogY = N3.frac (45801493213) (1145313120989) := rfl
  have hInt2 : (1145313120989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1145313120989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1311742145109563752338121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45801493213 : Int) * (45801493213 : Int) * (1311742145109563752338121 : Int) = (2097776780540485063369 : Int) * 1145313120989 * 1145313120989 := rfl
  have hBridge6 : (q11EdgeS003G002082F03LogY * q11EdgeS003G002082F03LogY) = N3.frac (2097776780540485063369) (1311742145109563752338121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082F03LogY ^ 2) = (q11EdgeS003G002082F03LogY * q11EdgeS003G002082F03LogY) := pow_two q11EdgeS003G002082F03LogY
  have hBridge8 : (q11EdgeS003G002082F03LogY ^ 2) = N3.frac (2097776780540485063369) (1311742145109563752338121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G002082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G002082F03LogH5_exact : hsum (q11EdgeS003G002082F03LogY ^ 2) 5 1 = q11EdgeS003G002082F03LogH5 := by
  have hBridge1 : q11EdgeS003G002082F03LogY = N3.frac (45801493213) (1145313120989) := rfl
  have hInt2 : (1145313120989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1145313120989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1311742145109563752338121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45801493213 : Int) * (45801493213 : Int) * (1311742145109563752338121 : Int) = (2097776780540485063369 : Int) * 1145313120989 * 1145313120989 := rfl
  have hBridge6 : (q11EdgeS003G002082F03LogY * q11EdgeS003G002082F03LogY) = N3.frac (2097776780540485063369) (1311742145109563752338121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082F03LogY ^ 2) = (q11EdgeS003G002082F03LogY * q11EdgeS003G002082F03LogY) := pow_two q11EdgeS003G002082F03LogY
  have hBridge8 : (q11EdgeS003G002082F03LogY ^ 2) = N3.frac (2097776780540485063369) (1311742145109563752338121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1311742145109563752338121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2097776780540485063369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1311742145109563752338121 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G002082F03LogY ^ 2) * q11EdgeS003G002082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G002082F03LogY ^ 2) * q11EdgeS003G002082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G002082F03LogY ^ 2) * q11EdgeS003G002082F03LogH6)) = q11EdgeS003G002082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082F03LogY ^ 2) 5 0 q11EdgeS003G002082F03LogH6 q11EdgeS003G002082F03LogH5 q11EdgeS003G002082F03LogH6_exact hBridge32
theorem q11EdgeS003G002082F03LogH4_exact : hsum (q11EdgeS003G002082F03LogY ^ 2) 4 2 = q11EdgeS003G002082F03LogH4 := by
  have hBridge1 : q11EdgeS003G002082F03LogY = N3.frac (45801493213) (1145313120989) := rfl
  have hInt2 : (1145313120989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1145313120989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1311742145109563752338121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45801493213 : Int) * (45801493213 : Int) * (1311742145109563752338121 : Int) = (2097776780540485063369 : Int) * 1145313120989 * 1145313120989 := rfl
  have hBridge6 : (q11EdgeS003G002082F03LogY * q11EdgeS003G002082F03LogY) = N3.frac (2097776780540485063369) (1311742145109563752338121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082F03LogY ^ 2) = (q11EdgeS003G002082F03LogY * q11EdgeS003G002082F03LogY) := pow_two q11EdgeS003G002082F03LogY
  have hBridge8 : (q11EdgeS003G002082F03LogY ^ 2) = N3.frac (2097776780540485063369) (1311742145109563752338121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082F03LogH4 = N3.frac (14448043587230065641289652) (129862472365846811481473979) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1311742145109563752338121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14429163596205201275719331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2097776780540485063369 : Int) * (1 : Int) * (14429163596205201275719331 : Int) = (2097776780540485063369 : Int) * 1311742145109563752338121 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G002082F03LogY ^ 2) * q11EdgeS003G002082F03LogH5) = N3.frac (2097776780540485063369) (14429163596205201275719331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14429163596205201275719331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (129862472365846811481473979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14429163596205201275719331 + (2097776780540485063369 : Int) * 9) * (129862472365846811481473979 : Int) = (14448043587230065641289652 : Int) * 9 * 14429163596205201275719331 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G002082F03LogY ^ 2) * q11EdgeS003G002082F03LogH5)) = N3.frac (14448043587230065641289652) (129862472365846811481473979) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (129862472365846811481473979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (129862472365846811481473979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14448043587230065641289652 : Int) * 129862472365846811481473979 = (14448043587230065641289652 : Int) * 129862472365846811481473979 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G002082F03LogY ^ 2) * q11EdgeS003G002082F03LogH5)) = q11EdgeS003G002082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082F03LogY ^ 2) 4 1 q11EdgeS003G002082F03LogH5 q11EdgeS003G002082F03LogH4 q11EdgeS003G002082F03LogH5_exact hBridge32
theorem q11EdgeS003G002082F03LogH3_exact : hsum (q11EdgeS003G002082F03LogY ^ 2) 3 3 = q11EdgeS003G002082F03LogH3 := by
  have hBridge1 : q11EdgeS003G002082F03LogY = N3.frac (45801493213) (1145313120989) := rfl
  have hInt2 : (1145313120989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1145313120989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1311742145109563752338121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45801493213 : Int) * (45801493213 : Int) * (1311742145109563752338121 : Int) = (2097776780540485063369 : Int) * 1145313120989 * 1145313120989 := rfl
  have hBridge6 : (q11EdgeS003G002082F03LogY * q11EdgeS003G002082F03LogY) = N3.frac (2097776780540485063369) (1311742145109563752338121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082F03LogY ^ 2) = (q11EdgeS003G002082F03LogY * q11EdgeS003G002082F03LogY) := pow_two q11EdgeS003G002082F03LogY
  have hBridge8 : (q11EdgeS003G002082F03LogY ^ 2) = N3.frac (2097776780540485063369) (1311742145109563752338121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082F03LogH3 = N3.frac (170558239462938037610244854818394777564825398956575) (1192422546492851386960989191219730886621756698774213) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082F03LogH4 = N3.frac (14448043587230065641289652) (129862472365846811481473979) := rfl
  have hInt19 : (1311742145109563752338121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (129862472365846811481473979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (170346078070407340994427027317104412374536671253459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2097776780540485063369 : Int) * (14448043587230065641289652 : Int) * (170346078070407340994427027317104412374536671253459 : Int) = (30308770361528087973975357327195027184103957588 : Int) * 1311742145109563752338121 * 129862472365846811481473979 := rfl
  have hBridge23 : ((q11EdgeS003G002082F03LogY ^ 2) * q11EdgeS003G002082F03LogH4) = N3.frac (30308770361528087973975357327195027184103957588) (170346078070407340994427027317104412374536671253459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (170346078070407340994427027317104412374536671253459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1192422546492851386960989191219730886621756698774213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 170346078070407340994427027317104412374536671253459 + (30308770361528087973975357327195027184103957588 : Int) * 7) * (1192422546492851386960989191219730886621756698774213 : Int) = (170558239462938037610244854818394777564825398956575 : Int) * 7 * 170346078070407340994427027317104412374536671253459 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G002082F03LogY ^ 2) * q11EdgeS003G002082F03LogH4)) = N3.frac (170558239462938037610244854818394777564825398956575) (1192422546492851386960989191219730886621756698774213) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1192422546492851386960989191219730886621756698774213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1192422546492851386960989191219730886621756698774213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (170558239462938037610244854818394777564825398956575 : Int) * 1192422546492851386960989191219730886621756698774213 = (170558239462938037610244854818394777564825398956575 : Int) * 1192422546492851386960989191219730886621756698774213 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G002082F03LogY ^ 2) * q11EdgeS003G002082F03LogH4)) = q11EdgeS003G002082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082F03LogY ^ 2) 3 2 q11EdgeS003G002082F03LogH4 q11EdgeS003G002082F03LogH3 q11EdgeS003G002082F03LogH4_exact hBridge32
theorem q11EdgeS003G002082F03LogH2_exact : hsum (q11EdgeS003G002082F03LogY ^ 2) 2 4 = q11EdgeS003G002082F03LogH2 := by
  have hBridge1 : q11EdgeS003G002082F03LogY = N3.frac (45801493213) (1145313120989) := rfl
  have hInt2 : (1145313120989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1145313120989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1311742145109563752338121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45801493213 : Int) * (45801493213 : Int) * (1311742145109563752338121 : Int) = (2097776780540485063369 : Int) * 1145313120989 * 1145313120989 := rfl
  have hBridge6 : (q11EdgeS003G002082F03LogY * q11EdgeS003G002082F03LogY) = N3.frac (2097776780540485063369) (1311742145109563752338121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082F03LogY ^ 2) = (q11EdgeS003G002082F03LogY * q11EdgeS003G002082F03LogY) := pow_two q11EdgeS003G002082F03LogY
  have hBridge8 : (q11EdgeS003G002082F03LogY ^ 2) = N3.frac (2097776780540485063369) (1311742145109563752338121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082F03LogH2 = N3.frac (223705696369416781485496597632947169093819306325185648580585914228597525664) (1117250649295386710046262382849245869122921953150841376550826124195294052695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082F03LogH3 = N3.frac (170558239462938037610244854818394777564825398956575) (1192422546492851386960989191219730886621756698774213) := rfl
  have hInt19 : (1311742145109563752338121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1192422546492851386960989191219730886621756698774213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (223450129859077342009252476569849173824584390630168275310165224839058810539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2097776780540485063369 : Int) * (170558239462938037610244854818394777564825398956575 : Int) * (223450129859077342009252476569849173824584390630168275310165224839058810539 : Int) = (51113302067887895248824212619599053846983139003474654084137877907743025 : Int) * 1311742145109563752338121 * 1192422546492851386960989191219730886621756698774213 := rfl
  have hBridge23 : ((q11EdgeS003G002082F03LogY ^ 2) * q11EdgeS003G002082F03LogH3) = N3.frac (51113302067887895248824212619599053846983139003474654084137877907743025) (223450129859077342009252476569849173824584390630168275310165224839058810539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (223450129859077342009252476569849173824584390630168275310165224839058810539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1117250649295386710046262382849245869122921953150841376550826124195294052695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 223450129859077342009252476569849173824584390630168275310165224839058810539 + (51113302067887895248824212619599053846983139003474654084137877907743025 : Int) * 5) * (1117250649295386710046262382849245869122921953150841376550826124195294052695 : Int) = (223705696369416781485496597632947169093819306325185648580585914228597525664 : Int) * 5 * 223450129859077342009252476569849173824584390630168275310165224839058810539 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G002082F03LogY ^ 2) * q11EdgeS003G002082F03LogH3)) = N3.frac (223705696369416781485496597632947169093819306325185648580585914228597525664) (1117250649295386710046262382849245869122921953150841376550826124195294052695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1117250649295386710046262382849245869122921953150841376550826124195294052695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1117250649295386710046262382849245869122921953150841376550826124195294052695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (223705696369416781485496597632947169093819306325185648580585914228597525664 : Int) * 1117250649295386710046262382849245869122921953150841376550826124195294052695 = (223705696369416781485496597632947169093819306325185648580585914228597525664 : Int) * 1117250649295386710046262382849245869122921953150841376550826124195294052695 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G002082F03LogY ^ 2) * q11EdgeS003G002082F03LogH3)) = q11EdgeS003G002082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082F03LogY ^ 2) 2 3 q11EdgeS003G002082F03LogH3 q11EdgeS003G002082F03LogH2 q11EdgeS003G002082F03LogH3_exact hBridge32
theorem q11EdgeS003G002082F03LogH1_exact : hsum (q11EdgeS003G002082F03LogY ^ 2) 1 5 = q11EdgeS003G002082F03LogH1 := by
  have hBridge1 : q11EdgeS003G002082F03LogY = N3.frac (45801493213) (1145313120989) := rfl
  have hInt2 : (1145313120989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1145313120989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1311742145109563752338121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45801493213 : Int) * (45801493213 : Int) * (1311742145109563752338121 : Int) = (2097776780540485063369 : Int) * 1145313120989 * 1145313120989 := rfl
  have hBridge6 : (q11EdgeS003G002082F03LogY * q11EdgeS003G002082F03LogY) = N3.frac (2097776780540485063369) (1311742145109563752338121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082F03LogY ^ 2) = (q11EdgeS003G002082F03LogY * q11EdgeS003G002082F03LogY) := pow_two q11EdgeS003G002082F03LogY
  have hBridge8 : (q11EdgeS003G002082F03LogY ^ 2) = N3.frac (2097776780540485063369) (1311742145109563752338121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082F03LogH1 = N3.frac (488984205726112894107014805286821839530373499273965355914073416199804386022417921571192814320897381) (1465544763331783475079581898345491038024667022436652316735619258567040385535078607870586932031286095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082F03LogH2 = N3.frac (223705696369416781485496597632947169093819306325185648580585914228597525664) (1117250649295386710046262382849245869122921953150841376550826124195294052695) := rfl
  have hInt19 : (1311742145109563752338121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1117250649295386710046262382849245869122921953150841376550826124195294052695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1465544763331783475079581898345491038024667022436652316735619258567040385535078607870586932031286095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2097776780540485063369 : Int) * (223705696369416781485496597632947169093819306325185648580585914228597525664 : Int) * (1465544763331783475079581898345491038024667022436652316735619258567040385535078607870586932031286095 : Int) = (469284615518402413820839171658160188817825128414583668866996677457590844058385614330503643802016 : Int) * 1311742145109563752338121 * 1117250649295386710046262382849245869122921953150841376550826124195294052695 := rfl
  have hBridge23 : ((q11EdgeS003G002082F03LogY ^ 2) * q11EdgeS003G002082F03LogH2) = N3.frac (469284615518402413820839171658160188817825128414583668866996677457590844058385614330503643802016) (1465544763331783475079581898345491038024667022436652316735619258567040385535078607870586932031286095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1465544763331783475079581898345491038024667022436652316735619258567040385535078607870586932031286095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1465544763331783475079581898345491038024667022436652316735619258567040385535078607870586932031286095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1465544763331783475079581898345491038024667022436652316735619258567040385535078607870586932031286095 + (469284615518402413820839171658160188817825128414583668866996677457590844058385614330503643802016 : Int) * 3) * (1465544763331783475079581898345491038024667022436652316735619258567040385535078607870586932031286095 : Int) = (488984205726112894107014805286821839530373499273965355914073416199804386022417921571192814320897381 : Int) * 3 * 1465544763331783475079581898345491038024667022436652316735619258567040385535078607870586932031286095 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G002082F03LogY ^ 2) * q11EdgeS003G002082F03LogH2)) = N3.frac (488984205726112894107014805286821839530373499273965355914073416199804386022417921571192814320897381) (1465544763331783475079581898345491038024667022436652316735619258567040385535078607870586932031286095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1465544763331783475079581898345491038024667022436652316735619258567040385535078607870586932031286095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1465544763331783475079581898345491038024667022436652316735619258567040385535078607870586932031286095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (488984205726112894107014805286821839530373499273965355914073416199804386022417921571192814320897381 : Int) * 1465544763331783475079581898345491038024667022436652316735619258567040385535078607870586932031286095 = (488984205726112894107014805286821839530373499273965355914073416199804386022417921571192814320897381 : Int) * 1465544763331783475079581898345491038024667022436652316735619258567040385535078607870586932031286095 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G002082F03LogY ^ 2) * q11EdgeS003G002082F03LogH2)) = q11EdgeS003G002082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082F03LogY ^ 2) 1 4 q11EdgeS003G002082F03LogH2 q11EdgeS003G002082F03LogH1 q11EdgeS003G002082F03LogH2_exact hBridge32
theorem q11EdgeS003G002082F03LogH0_exact : hsum (q11EdgeS003G002082F03LogY ^ 2) 0 6 = q11EdgeS003G002082F03LogH0 := by
  have hBridge1 : q11EdgeS003G002082F03LogY = N3.frac (45801493213) (1145313120989) := rfl
  have hInt2 : (1145313120989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1145313120989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1311742145109563752338121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45801493213 : Int) * (45801493213 : Int) * (1311742145109563752338121 : Int) = (2097776780540485063369 : Int) * 1145313120989 * 1145313120989 := rfl
  have hBridge6 : (q11EdgeS003G002082F03LogY * q11EdgeS003G002082F03LogY) = N3.frac (2097776780540485063369) (1311742145109563752338121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082F03LogY ^ 2) = (q11EdgeS003G002082F03LogY * q11EdgeS003G002082F03LogY) := pow_two q11EdgeS003G002082F03LogY
  have hBridge8 : (q11EdgeS003G002082F03LogY ^ 2) = N3.frac (2097776780540485063369) (1311742145109563752338121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082F03LogH0 = N3.frac (1923442611319744857094893097096586211026817757110313857822883158898991691713252047792546226813413215466218945850649656864084) (1922416831606921585766558484342709817048151184380650399370766852570389337622438393332473586722432978051301184998978925727495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082F03LogH1 = N3.frac (488984205726112894107014805286821839530373499273965355914073416199804386022417921571192814320897381) (1465544763331783475079581898345491038024667022436652316735619258567040385535078607870586932031286095) := rfl
  have hInt19 : (1311742145109563752338121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1465544763331783475079581898345491038024667022436652316735619258567040385535078607870586932031286095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1922416831606921585766558484342709817048151184380650399370766852570389337622438393332473586722432978051301184998978925727495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2097776780540485063369 : Int) * (488984205726112894107014805286821839530373499273965355914073416199804386022417921571192814320897381 : Int) * (1922416831606921585766558484342709817048151184380650399370766852570389337622438393332473586722432978051301184998978925727495 : Int) = (1025779712823271328334612753876393978666572729663458452116306328602354090813654460072640090980237414917760851670731136589 : Int) * 1311742145109563752338121 * 1465544763331783475079581898345491038024667022436652316735619258567040385535078607870586932031286095 := rfl
  have hBridge23 : ((q11EdgeS003G002082F03LogY ^ 2) * q11EdgeS003G002082F03LogH1) = N3.frac (1025779712823271328334612753876393978666572729663458452116306328602354090813654460072640090980237414917760851670731136589) (1922416831606921585766558484342709817048151184380650399370766852570389337622438393332473586722432978051301184998978925727495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1922416831606921585766558484342709817048151184380650399370766852570389337622438393332473586722432978051301184998978925727495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1922416831606921585766558484342709817048151184380650399370766852570389337622438393332473586722432978051301184998978925727495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1922416831606921585766558484342709817048151184380650399370766852570389337622438393332473586722432978051301184998978925727495 + (1025779712823271328334612753876393978666572729663458452116306328602354090813654460072640090980237414917760851670731136589 : Int) * 1) * (1922416831606921585766558484342709817048151184380650399370766852570389337622438393332473586722432978051301184998978925727495 : Int) = (1923442611319744857094893097096586211026817757110313857822883158898991691713252047792546226813413215466218945850649656864084 : Int) * 1 * 1922416831606921585766558484342709817048151184380650399370766852570389337622438393332473586722432978051301184998978925727495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G002082F03LogY ^ 2) * q11EdgeS003G002082F03LogH1)) = N3.frac (1923442611319744857094893097096586211026817757110313857822883158898991691713252047792546226813413215466218945850649656864084) (1922416831606921585766558484342709817048151184380650399370766852570389337622438393332473586722432978051301184998978925727495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1922416831606921585766558484342709817048151184380650399370766852570389337622438393332473586722432978051301184998978925727495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1922416831606921585766558484342709817048151184380650399370766852570389337622438393332473586722432978051301184998978925727495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1923442611319744857094893097096586211026817757110313857822883158898991691713252047792546226813413215466218945850649656864084 : Int) * 1922416831606921585766558484342709817048151184380650399370766852570389337622438393332473586722432978051301184998978925727495 = (1923442611319744857094893097096586211026817757110313857822883158898991691713252047792546226813413215466218945850649656864084 : Int) * 1922416831606921585766558484342709817048151184380650399370766852570389337622438393332473586722432978051301184998978925727495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G002082F03LogY ^ 2) * q11EdgeS003G002082F03LogH1)) = q11EdgeS003G002082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082F03LogY ^ 2) 0 5 q11EdgeS003G002082F03LogH1 q11EdgeS003G002082F03LogH0 q11EdgeS003G002082F03LogH1_exact hBridge32
theorem q11EdgeS003G002082F03LogP0_exact : (q11EdgeS003G002082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G002082F03LogP0 := by
  have hBridge1 : q11EdgeS003G002082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G002082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G002082F03LogP1_exact : (q11EdgeS003G002082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G002082F03LogP1 := by
  have hBridge1 : q11EdgeS003G002082F03LogP1 = N3.frac (2097776780540485063369) (1311742145109563752338121) := rfl
  have hBridge2 : q11EdgeS003G002082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G002082F03LogY = N3.frac (45801493213) (1145313120989) := rfl
  have hInt4 : (1145313120989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1145313120989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1311742145109563752338121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45801493213 : Int) * (45801493213 : Int) * (1311742145109563752338121 : Int) = (2097776780540485063369 : Int) * 1145313120989 * 1145313120989 := rfl
  have hBridge8 : (q11EdgeS003G002082F03LogY * q11EdgeS003G002082F03LogY) = N3.frac (2097776780540485063369) (1311742145109563752338121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082F03LogY ^ 2) = (q11EdgeS003G002082F03LogY * q11EdgeS003G002082F03LogY) := pow_two q11EdgeS003G002082F03LogY
  have hBridge10 : (q11EdgeS003G002082F03LogY ^ 2) = N3.frac (2097776780540485063369) (1311742145109563752338121) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1311742145109563752338121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1311742145109563752338121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2097776780540485063369 : Int) * (1311742145109563752338121 : Int) = (2097776780540485063369 : Int) * 1 * 1311742145109563752338121 := rfl
  have hBridge15 : (q11EdgeS003G002082F03LogP0 * (q11EdgeS003G002082F03LogY ^ 2)) = N3.frac (2097776780540485063369) (1311742145109563752338121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1311742145109563752338121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1311742145109563752338121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2097776780540485063369 : Int) * 1311742145109563752338121 = (2097776780540485063369 : Int) * 1311742145109563752338121 := rfl
  have hBridge19 : (q11EdgeS003G002082F03LogP0 * (q11EdgeS003G002082F03LogY ^ 2)) = q11EdgeS003G002082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082F03LogY ^ 2) 0 q11EdgeS003G002082F03LogP0 q11EdgeS003G002082F03LogP1 q11EdgeS003G002082F03LogP0_exact hBridge19
theorem q11EdgeS003G002082F03LogP2_exact : (q11EdgeS003G002082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G002082F03LogP2 := by
  have hBridge1 : q11EdgeS003G002082F03LogP2 = N3.frac (4400667420974802432036757647364991945630161) (1720667455256639808024515427445499114894309810641) := rfl
  have hBridge2 : q11EdgeS003G002082F03LogP1 = N3.frac (2097776780540485063369) (1311742145109563752338121) := rfl
  have hBridge3 : q11EdgeS003G002082F03LogY = N3.frac (45801493213) (1145313120989) := rfl
  have hInt4 : (1145313120989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1145313120989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1311742145109563752338121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45801493213 : Int) * (45801493213 : Int) * (1311742145109563752338121 : Int) = (2097776780540485063369 : Int) * 1145313120989 * 1145313120989 := rfl
  have hBridge8 : (q11EdgeS003G002082F03LogY * q11EdgeS003G002082F03LogY) = N3.frac (2097776780540485063369) (1311742145109563752338121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082F03LogY ^ 2) = (q11EdgeS003G002082F03LogY * q11EdgeS003G002082F03LogY) := pow_two q11EdgeS003G002082F03LogY
  have hBridge10 : (q11EdgeS003G002082F03LogY ^ 2) = N3.frac (2097776780540485063369) (1311742145109563752338121) := hBridge9.trans hBridge8
  have hInt11 : (1311742145109563752338121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1311742145109563752338121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1720667455256639808024515427445499114894309810641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2097776780540485063369 : Int) * (2097776780540485063369 : Int) * (1720667455256639808024515427445499114894309810641 : Int) = (4400667420974802432036757647364991945630161 : Int) * 1311742145109563752338121 * 1311742145109563752338121 := rfl
  have hBridge15 : (q11EdgeS003G002082F03LogP1 * (q11EdgeS003G002082F03LogY ^ 2)) = N3.frac (4400667420974802432036757647364991945630161) (1720667455256639808024515427445499114894309810641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1720667455256639808024515427445499114894309810641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1720667455256639808024515427445499114894309810641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4400667420974802432036757647364991945630161 : Int) * 1720667455256639808024515427445499114894309810641 = (4400667420974802432036757647364991945630161 : Int) * 1720667455256639808024515427445499114894309810641 := rfl
  have hBridge19 : (q11EdgeS003G002082F03LogP1 * (q11EdgeS003G002082F03LogY ^ 2)) = q11EdgeS003G002082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082F03LogY ^ 2) 1 q11EdgeS003G002082F03LogP1 q11EdgeS003G002082F03LogP2 q11EdgeS003G002082F03LogP1_exact hBridge19
theorem q11EdgeS003G002082F03LogP3_exact : (q11EdgeS003G002082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G002082F03LogP3 := by
  have hBridge1 : q11EdgeS003G002082F03LogP3 = N3.frac (9231617934601920516905698191361350561203337241067672170722672409) (2257072018778559010194469460301506806308933238688568437476416412515745561) := rfl
  have hBridge2 : q11EdgeS003G002082F03LogP2 = N3.frac (4400667420974802432036757647364991945630161) (1720667455256639808024515427445499114894309810641) := rfl
  have hBridge3 : q11EdgeS003G002082F03LogY = N3.frac (45801493213) (1145313120989) := rfl
  have hInt4 : (1145313120989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1145313120989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1311742145109563752338121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45801493213 : Int) * (45801493213 : Int) * (1311742145109563752338121 : Int) = (2097776780540485063369 : Int) * 1145313120989 * 1145313120989 := rfl
  have hBridge8 : (q11EdgeS003G002082F03LogY * q11EdgeS003G002082F03LogY) = N3.frac (2097776780540485063369) (1311742145109563752338121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082F03LogY ^ 2) = (q11EdgeS003G002082F03LogY * q11EdgeS003G002082F03LogY) := pow_two q11EdgeS003G002082F03LogY
  have hBridge10 : (q11EdgeS003G002082F03LogY ^ 2) = N3.frac (2097776780540485063369) (1311742145109563752338121) := hBridge9.trans hBridge8
  have hInt11 : (1720667455256639808024515427445499114894309810641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1311742145109563752338121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2257072018778559010194469460301506806308933238688568437476416412515745561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4400667420974802432036757647364991945630161 : Int) * (2097776780540485063369 : Int) * (2257072018778559010194469460301506806308933238688568437476416412515745561 : Int) = (9231617934601920516905698191361350561203337241067672170722672409 : Int) * 1720667455256639808024515427445499114894309810641 * 1311742145109563752338121 := rfl
  have hBridge15 : (q11EdgeS003G002082F03LogP2 * (q11EdgeS003G002082F03LogY ^ 2)) = N3.frac (9231617934601920516905698191361350561203337241067672170722672409) (2257072018778559010194469460301506806308933238688568437476416412515745561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2257072018778559010194469460301506806308933238688568437476416412515745561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2257072018778559010194469460301506806308933238688568437476416412515745561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9231617934601920516905698191361350561203337241067672170722672409 : Int) * 2257072018778559010194469460301506806308933238688568437476416412515745561 = (9231617934601920516905698191361350561203337241067672170722672409 : Int) * 2257072018778559010194469460301506806308933238688568437476416412515745561 := rfl
  have hBridge19 : (q11EdgeS003G002082F03LogP2 * (q11EdgeS003G002082F03LogY ^ 2)) = q11EdgeS003G002082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082F03LogY ^ 2) 2 q11EdgeS003G002082F03LogP2 q11EdgeS003G002082F03LogP3 q11EdgeS003G002082F03LogP2_exact hBridge19
theorem q11EdgeS003G002082F03LogP4_exact : (q11EdgeS003G002082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G002082F03LogP4 := by
  have hBridge1 : q11EdgeS003G002082F03LogP4 = N3.frac (19365873750029019008152087023894715319487457969270434530026956421557224403503392885921) (2960696491579360555716327067364628359645791964518489528758826784983919970777936581556741276830881) := rfl
  have hBridge2 : q11EdgeS003G002082F03LogP3 = N3.frac (9231617934601920516905698191361350561203337241067672170722672409) (2257072018778559010194469460301506806308933238688568437476416412515745561) := rfl
  have hBridge3 : q11EdgeS003G002082F03LogY = N3.frac (45801493213) (1145313120989) := rfl
  have hInt4 : (1145313120989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1145313120989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1311742145109563752338121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45801493213 : Int) * (45801493213 : Int) * (1311742145109563752338121 : Int) = (2097776780540485063369 : Int) * 1145313120989 * 1145313120989 := rfl
  have hBridge8 : (q11EdgeS003G002082F03LogY * q11EdgeS003G002082F03LogY) = N3.frac (2097776780540485063369) (1311742145109563752338121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082F03LogY ^ 2) = (q11EdgeS003G002082F03LogY * q11EdgeS003G002082F03LogY) := pow_two q11EdgeS003G002082F03LogY
  have hBridge10 : (q11EdgeS003G002082F03LogY ^ 2) = N3.frac (2097776780540485063369) (1311742145109563752338121) := hBridge9.trans hBridge8
  have hInt11 : (2257072018778559010194469460301506806308933238688568437476416412515745561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1311742145109563752338121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2960696491579360555716327067364628359645791964518489528758826784983919970777936581556741276830881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9231617934601920516905698191361350561203337241067672170722672409 : Int) * (2097776780540485063369 : Int) * (2960696491579360555716327067364628359645791964518489528758826784983919970777936581556741276830881 : Int) = (19365873750029019008152087023894715319487457969270434530026956421557224403503392885921 : Int) * 2257072018778559010194469460301506806308933238688568437476416412515745561 * 1311742145109563752338121 := rfl
  have hBridge15 : (q11EdgeS003G002082F03LogP3 * (q11EdgeS003G002082F03LogY ^ 2)) = N3.frac (19365873750029019008152087023894715319487457969270434530026956421557224403503392885921) (2960696491579360555716327067364628359645791964518489528758826784983919970777936581556741276830881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2960696491579360555716327067364628359645791964518489528758826784983919970777936581556741276830881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2960696491579360555716327067364628359645791964518489528758826784983919970777936581556741276830881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19365873750029019008152087023894715319487457969270434530026956421557224403503392885921 : Int) * 2960696491579360555716327067364628359645791964518489528758826784983919970777936581556741276830881 = (19365873750029019008152087023894715319487457969270434530026956421557224403503392885921 : Int) * 2960696491579360555716327067364628359645791964518489528758826784983919970777936581556741276830881 := rfl
  have hBridge19 : (q11EdgeS003G002082F03LogP3 * (q11EdgeS003G002082F03LogY ^ 2)) = q11EdgeS003G002082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082F03LogY ^ 2) 3 q11EdgeS003G002082F03LogP3 q11EdgeS003G002082F03LogP4 q11EdgeS003G002082F03LogP3_exact hBridge19
theorem q11EdgeS003G002082F03LogP5_exact : (q11EdgeS003G002082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G002082F03LogP5 := by
  have hBridge1 : q11EdgeS003G002082F03LogP5 = N3.frac (40625280287689365902460566871475625244630408655798864898722616816874422069702326156689547243933515472927849) (3883670366882669870235471685540827913228588251274041210850034045596746136610986653196916336812995915255153909088846314601) := rfl
  have hBridge2 : q11EdgeS003G002082F03LogP4 = N3.frac (19365873750029019008152087023894715319487457969270434530026956421557224403503392885921) (2960696491579360555716327067364628359645791964518489528758826784983919970777936581556741276830881) := rfl
  have hBridge3 : q11EdgeS003G002082F03LogY = N3.frac (45801493213) (1145313120989) := rfl
  have hInt4 : (1145313120989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1145313120989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1311742145109563752338121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45801493213 : Int) * (45801493213 : Int) * (1311742145109563752338121 : Int) = (2097776780540485063369 : Int) * 1145313120989 * 1145313120989 := rfl
  have hBridge8 : (q11EdgeS003G002082F03LogY * q11EdgeS003G002082F03LogY) = N3.frac (2097776780540485063369) (1311742145109563752338121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082F03LogY ^ 2) = (q11EdgeS003G002082F03LogY * q11EdgeS003G002082F03LogY) := pow_two q11EdgeS003G002082F03LogY
  have hBridge10 : (q11EdgeS003G002082F03LogY ^ 2) = N3.frac (2097776780540485063369) (1311742145109563752338121) := hBridge9.trans hBridge8
  have hInt11 : (2960696491579360555716327067364628359645791964518489528758826784983919970777936581556741276830881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1311742145109563752338121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3883670366882669870235471685540827913228588251274041210850034045596746136610986653196916336812995915255153909088846314601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19365873750029019008152087023894715319487457969270434530026956421557224403503392885921 : Int) * (2097776780540485063369 : Int) * (3883670366882669870235471685540827913228588251274041210850034045596746136610986653196916336812995915255153909088846314601 : Int) = (40625280287689365902460566871475625244630408655798864898722616816874422069702326156689547243933515472927849 : Int) * 2960696491579360555716327067364628359645791964518489528758826784983919970777936581556741276830881 * 1311742145109563752338121 := rfl
  have hBridge15 : (q11EdgeS003G002082F03LogP4 * (q11EdgeS003G002082F03LogY ^ 2)) = N3.frac (40625280287689365902460566871475625244630408655798864898722616816874422069702326156689547243933515472927849) (3883670366882669870235471685540827913228588251274041210850034045596746136610986653196916336812995915255153909088846314601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3883670366882669870235471685540827913228588251274041210850034045596746136610986653196916336812995915255153909088846314601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3883670366882669870235471685540827913228588251274041210850034045596746136610986653196916336812995915255153909088846314601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40625280287689365902460566871475625244630408655798864898722616816874422069702326156689547243933515472927849 : Int) * 3883670366882669870235471685540827913228588251274041210850034045596746136610986653196916336812995915255153909088846314601 = (40625280287689365902460566871475625244630408655798864898722616816874422069702326156689547243933515472927849 : Int) * 3883670366882669870235471685540827913228588251274041210850034045596746136610986653196916336812995915255153909088846314601 := rfl
  have hBridge19 : (q11EdgeS003G002082F03LogP4 * (q11EdgeS003G002082F03LogY ^ 2)) = q11EdgeS003G002082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082F03LogY ^ 2) 4 q11EdgeS003G002082F03LogP4 q11EdgeS003G002082F03LogP5 q11EdgeS003G002082F03LogP4_exact hBridge19
theorem q11EdgeS003G002082F03LogP6_exact : (q11EdgeS003G002082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G002082F03LogP6 := by
  have hBridge1 : q11EdgeS003G002082F03LogP6 = N3.frac (85222769690463828833780695528997638332720656348928833684211172823381038111162958404348287764801780788276085658754570470729863281) (5094374097953119837149581646759177712525847405194414638060287155666486509875701610280715805639842092609955914568913951769289357619087747691204721) := rfl
  have hBridge2 : q11EdgeS003G002082F03LogP5 = N3.frac (40625280287689365902460566871475625244630408655798864898722616816874422069702326156689547243933515472927849) (3883670366882669870235471685540827913228588251274041210850034045596746136610986653196916336812995915255153909088846314601) := rfl
  have hBridge3 : q11EdgeS003G002082F03LogY = N3.frac (45801493213) (1145313120989) := rfl
  have hInt4 : (1145313120989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1145313120989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1311742145109563752338121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45801493213 : Int) * (45801493213 : Int) * (1311742145109563752338121 : Int) = (2097776780540485063369 : Int) * 1145313120989 * 1145313120989 := rfl
  have hBridge8 : (q11EdgeS003G002082F03LogY * q11EdgeS003G002082F03LogY) = N3.frac (2097776780540485063369) (1311742145109563752338121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082F03LogY ^ 2) = (q11EdgeS003G002082F03LogY * q11EdgeS003G002082F03LogY) := pow_two q11EdgeS003G002082F03LogY
  have hBridge10 : (q11EdgeS003G002082F03LogY ^ 2) = N3.frac (2097776780540485063369) (1311742145109563752338121) := hBridge9.trans hBridge8
  have hInt11 : (3883670366882669870235471685540827913228588251274041210850034045596746136610986653196916336812995915255153909088846314601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1311742145109563752338121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5094374097953119837149581646759177712525847405194414638060287155666486509875701610280715805639842092609955914568913951769289357619087747691204721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40625280287689365902460566871475625244630408655798864898722616816874422069702326156689547243933515472927849 : Int) * (2097776780540485063369 : Int) * (5094374097953119837149581646759177712525847405194414638060287155666486509875701610280715805639842092609955914568913951769289357619087747691204721 : Int) = (85222769690463828833780695528997638332720656348928833684211172823381038111162958404348287764801780788276085658754570470729863281 : Int) * 3883670366882669870235471685540827913228588251274041210850034045596746136610986653196916336812995915255153909088846314601 * 1311742145109563752338121 := rfl
  have hBridge15 : (q11EdgeS003G002082F03LogP5 * (q11EdgeS003G002082F03LogY ^ 2)) = N3.frac (85222769690463828833780695528997638332720656348928833684211172823381038111162958404348287764801780788276085658754570470729863281) (5094374097953119837149581646759177712525847405194414638060287155666486509875701610280715805639842092609955914568913951769289357619087747691204721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5094374097953119837149581646759177712525847405194414638060287155666486509875701610280715805639842092609955914568913951769289357619087747691204721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5094374097953119837149581646759177712525847405194414638060287155666486509875701610280715805639842092609955914568913951769289357619087747691204721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (85222769690463828833780695528997638332720656348928833684211172823381038111162958404348287764801780788276085658754570470729863281 : Int) * 5094374097953119837149581646759177712525847405194414638060287155666486509875701610280715805639842092609955914568913951769289357619087747691204721 = (85222769690463828833780695528997638332720656348928833684211172823381038111162958404348287764801780788276085658754570470729863281 : Int) * 5094374097953119837149581646759177712525847405194414638060287155666486509875701610280715805639842092609955914568913951769289357619087747691204721 := rfl
  have hBridge19 : (q11EdgeS003G002082F03LogP5 * (q11EdgeS003G002082F03LogY ^ 2)) = q11EdgeS003G002082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082F03LogY ^ 2) 5 q11EdgeS003G002082F03LogP5 q11EdgeS003G002082F03LogP6 q11EdgeS003G002082F03LogP5_exact hBridge19
def q11EdgeS003G002082F03LogPositive : QI := ⟨((3898603596863 : Rat) / 1099511627776), ((3898603596865 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G002082F03LogPositive_exact : logPos q11EdgeS003G002082F03LogArgument q11EdgeS003G002082F03LogK = q11EdgeS003G002082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G002082F03LogArgument q11EdgeS003G002082F03LogK q11EdgeS003G002082F03LogDown q11EdgeS003G002082F03LogUp q11EdgeS003G002082F03LogY q11EdgeS003G002082F03LogH0 q11EdgeS003G002082F03LogP6 q11EdgeS003G002082F03LogPositive
    q11EdgeS003G002082F03LogDown_exact q11EdgeS003G002082F03LogUp_exact q11EdgeS003G002082F03LogY_exact q11EdgeS003G002082F03LogH0_exact q11EdgeS003G002082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082F03LogDown = N3.frac (595557307101) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G002082F03LogUp = N3.frac (1191114614203) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G002082F03LogY = N3.frac (45801493213) (1145313120989) := rfl
  have hBridge7 : q11EdgeS003G002082F03LogH0 = N3.frac (1923442611319744857094893097096586211026817757110313857822883158898991691713252047792546226813413215466218945850649656864084) (1922416831606921585766558484342709817048151184380650399370766852570389337622438393332473586722432978051301184998978925727495) := rfl
  have hBridge8 : q11EdgeS003G002082F03LogP6 = N3.frac (85222769690463828833780695528997638332720656348928833684211172823381038111162958404348287764801780788276085658754570470729863281) (5094374097953119837149581646759177712525847405194414638060287155666486509875701610280715805639842092609955914568913951769289357619087747691204721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (595557307101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 595557307100 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G002082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1145313120989 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1145313120988 rfl
  have hInt15 : (0 : Int) * 1145313120989 ≤ (45801493213 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45801493213 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G002082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1145313120989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1922416831606921585766558484342709817048151184380650399370766852570389337622438393332473586722432978051301184998978925727495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2201769221249508221448890137688146470832987232275319497885042265687661049079203353183994091932476665351313495543614622203195725778892555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (45801493213 : Int) * (1923442611319744857094893097096586211026817757110313857822883158898991691713252047792546226813413215466218945850649656864084 : Int) * (2201769221249508221448890137688146470832987232275319497885042265687661049079203353183994091932476665351313495543614622203195725778892555 : Int) = (88096543707956291045123401083629843349814179263275922651374629958404168520547902009128657639383304005540533679150544770501122189461892 : Int) * 1145313120989 * 1922416831606921585766558484342709817048151184380650399370766852570389337622438393332473586722432978051301184998978925727495 := rfl
  have hBridge21 : (q11EdgeS003G002082F03LogY * q11EdgeS003G002082F03LogH0) = N3.frac (88096543707956291045123401083629843349814179263275922651374629958404168520547902009128657639383304005540533679150544770501122189461892) (2201769221249508221448890137688146470832987232275319497885042265687661049079203353183994091932476665351313495543614622203195725778892555) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (2201769221249508221448890137688146470832987232275319497885042265687661049079203353183994091932476665351313495543614622203195725778892555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2201769221249508221448890137688146470832987232275319497885042265687661049079203353183994091932476665351313495543614622203195725778892555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (88096543707956291045123401083629843349814179263275922651374629958404168520547902009128657639383304005540533679150544770501122189461892 : Int) * (2201769221249508221448890137688146470832987232275319497885042265687661049079203353183994091932476665351313495543614622203195725778892555 : Int) = (176193087415912582090246802167259686699628358526551845302749259916808337041095804018257315278766608011081067358301089541002244378923784 : Int) * 1 * 2201769221249508221448890137688146470832987232275319497885042265687661049079203353183994091932476665351313495543614622203195725778892555 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G002082F03LogY * q11EdgeS003G002082F03LogH0)) = N3.frac (176193087415912582090246802167259686699628358526551845302749259916808337041095804018257315278766608011081067358301089541002244378923784) (2201769221249508221448890137688146470832987232275319497885042265687661049079203353183994091932476665351313495543614622203195725778892555) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1145313120989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (5094374097953119837149581646759177712525847405194414638060287155666486509875701610280715805639842092609955914568913951769289357619087747691204721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5834653497612209277295314781485427963212268129975182319427774307393933341017805781726699587758309075172241381168622692621070212657340334547264258033840989069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (45801493213 : Int) * (85222769690463828833780695528997638332720656348928833684211172823381038111162958404348287764801780788276085658754570470729863281 : Int) * (5834653497612209277295314781485427963212268129975182319427774307393933341017805781726699587758309075172241381168622692621070212657340334547264258033840989069 : Int) = (3903330107570841167152400231401804776789133777590369335807403817328856664761324578893759411747739703064540927269654093447864048221139411853 : Int) * 1145313120989 * 5094374097953119837149581646759177712525847405194414638060287155666486509875701610280715805639842092609955914568913951769289357619087747691204721 := rfl
  have hBridge31 : (q11EdgeS003G002082F03LogY * q11EdgeS003G002082F03LogP6) = N3.frac (3903330107570841167152400231401804776789133777590369335807403817328856664761324578893759411747739703064540927269654093447864048221139411853) (5834653497612209277295314781485427963212268129975182319427774307393933341017805781726699587758309075172241381168622692621070212657340334547264258033840989069) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1145313120989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1145313120989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1311742145109563752338121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (45801493213 : Int) * (45801493213 : Int) * (1311742145109563752338121 : Int) = (2097776780540485063369 : Int) * 1145313120989 * 1145313120989 := rfl
  have hBridge36 : (q11EdgeS003G002082F03LogY * q11EdgeS003G002082F03LogY) = N3.frac (2097776780540485063369) (1311742145109563752338121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G002082F03LogY ^ 2) = (q11EdgeS003G002082F03LogY * q11EdgeS003G002082F03LogY) := pow_two q11EdgeS003G002082F03LogY
  have hBridge38 : (q11EdgeS003G002082F03LogY ^ 2) = N3.frac (2097776780540485063369) (1311742145109563752338121) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1311742145109563752338121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1311742145109563752338121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1311742145109563752338121 - (2097776780540485063369 : Int) * 1) * (1311742145109563752338121 : Int) = (1309644368329023267274752 : Int) * 1 * 1311742145109563752338121 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G002082F03LogY ^ 2)) = N3.frac (1309644368329023267274752) (1311742145109563752338121) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (5834653497612209277295314781485427963212268129975182319427774307393933341017805781726699587758309075172241381168622692621070212657340334547264258033840989069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1311742145109563752338121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5825322547413328622122697541242916677517691392895683425237478560413837816953732585783910722875159937371917214995706436635186148246190804340727313408645398528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1309644368329023267274752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3903330107570841167152400231401804776789133777590369335807403817328856664761324578893759411747739703064540927269654093447864048221139411853 : Int) * 1311742145109563752338121 * (5825322547413328622122697541242916677517691392895683425237478560413837816953732585783910722875159937371917214995706436635186148246190804340727313408645398528 : Int) = (3903330107570841167152400231401804776789133777590369335807403817328856664761324578893759411747739703064540927269654093447864048221139411853 : Int) * 5834653497612209277295314781485427963212268129975182319427774307393933341017805781726699587758309075172241381168622692621070212657340334547264258033840989069 * (1309644368329023267274752 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G002082F03LogY * q11EdgeS003G002082F03LogP6) / ((1 : Rat) - (q11EdgeS003G002082F03LogY ^ 2))) = N3.frac (3903330107570841167152400231401804776789133777590369335807403817328856664761324578893759411747739703064540927269654093447864048221139411853) (5825322547413328622122697541242916677517691392895683425237478560413837816953732585783910722875159937371917214995706436635186148246190804340727313408645398528) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5825322547413328622122697541242916677517691392895683425237478560413837816953732585783910722875159937371917214995706436635186148246190804340727313408645398528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2912661273706664311061348770621458338758845696447841712618739280206918908476866292891955361437579968685958607497853218317593074123095402170363656704322699264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (3903330107570841167152400231401804776789133777590369335807403817328856664761324578893759411747739703064540927269654093447864048221139411853 : Int) * (2912661273706664311061348770621458338758845696447841712618739280206918908476866292891955361437579968685958607497853218317593074123095402170363656704322699264 : Int) = (3903330107570841167152400231401804776789133777590369335807403817328856664761324578893759411747739703064540927269654093447864048221139411853 : Int) * 1 * 5825322547413328622122697541242916677517691392895683425237478560413837816953732585783910722875159937371917214995706436635186148246190804340727313408645398528 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G002082F03LogY * q11EdgeS003G002082F03LogP6) / ((1 : Rat) - (q11EdgeS003G002082F03LogY ^ 2)))) = N3.frac (3903330107570841167152400231401804776789133777590369335807403817328856664761324578893759411747739703064540927269654093447864048221139411853) (2912661273706664311061348770621458338758845696447841712618739280206918908476866292891955361437579968685958607497853218317593074123095402170363656704322699264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS003G002082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS003G002082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G002082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G002082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1191114614203 : Int) * 549755813888 - (595557307101 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS003G002082F03LogUp - q11EdgeS003G002082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1191114614202 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (595557307101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1191114614202 : Int) = (1 : Int) * 1099511627776 * (595557307101 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G002082F03LogUp - q11EdgeS003G002082F03LogDown) / q11EdgeS003G002082F03LogDown) = N3.frac (1) (1191114614202) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2201769221249508221448890137688146470832987232275319497885042265687661049079203353183994091932476665351313495543614622203195725778892555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2912661273706664311061348770621458338758845696447841712618739280206918908476866292891955361437579968685958607497853218317593074123095402170363656704322699264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (480589110161599611325122547152540625895209539913893882582091981234141619898682938327172634637200694833183170237145781022402857230310741358110003356213245378560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((176193087415912582090246802167259686699628358526551845302749259916808337041095804018257315278766608011081067358301089541002244378923784 : Int) * 2912661273706664311061348770621458338758845696447841712618739280206918908476866292891955361437579968685958607497853218317593074123095402170363656704322699264 - (3903330107570841167152400231401804776789133777590369335807403817328856664761324578893759411747739703064540927269654093447864048221139411853 : Int) * 2201769221249508221448890137688146470832987232275319497885042265687661049079203353183994091932476665351313495543614622203195725778892555) * (480589110161599611325122547152540625895209539913893882582091981234141619898682938327172634637200694833183170237145781022402857230310741358110003356213245378560 : Int) = (38458380778792201357223689065444098773095085048993962881310011416671147145378086175355957155453268154774537135458550333346267649754611492819740377392062961183 : Int) * 2201769221249508221448890137688146470832987232275319497885042265687661049079203353183994091932476665351313495543614622203195725778892555 * 2912661273706664311061348770621458338758845696447841712618739280206918908476866292891955361437579968685958607497853218317593074123095402170363656704322699264 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G002082F03LogY * q11EdgeS003G002082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G002082F03LogY * q11EdgeS003G002082F03LogP6) / ((1 : Rat) - (q11EdgeS003G002082F03LogY ^ 2))))) = N3.frac (38458380778792201357223689065444098773095085048993962881310011416671147145378086175355957155453268154774537135458550333346267649754611492819740377392062961183) (480589110161599611325122547152540625895209539913893882582091981234141619898682938327172634637200694833183170237145781022402857230310741358110003356213245378560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G002082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (480589110161599611325122547152540625895209539913893882582091981234141619898682938327172634637200694833183170237145781022402857230310741358110003356213245378560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (9166509822113029695990038817454159276870909498479726459161605477030594251607569471877529804939283272422469525092044468353325981718268229639244143604531200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((38458380778792201357223689065444098773095085048993962881310011416671147145378086175355957155453268154774537135458550333346267649754611492819740377392062961183 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 480589110161599611325122547152540625895209539913893882582091981234141619898682938327172634637200694833183170237145781022402857230310741358110003356213245378560) * (9166509822113029695990038817454159276870909498479726459161605477030594251607569471877529804939283272422469525092044468353325981718268229639244143604531200000000000000000000 : Int) = (32502237593849580110781391883983809135445691888310215811960763854610955650118405201838535556356816065723307314636553086158837362728969354181145737882015584626315175412323427 : Int) * 480589110161599611325122547152540625895209539913893882582091981234141619898682938327172634637200694833183170237145781022402857230310741358110003356213245378560 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G002082F03LogY * q11EdgeS003G002082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G002082F03LogY * q11EdgeS003G002082F03LogP6) / ((1 : Rat) - (q11EdgeS003G002082F03LogY ^ 2))))) + ((q11EdgeS003G002082F03LogK : Rat) * L2.lo)) = N3.frac (32502237593849580110781391883983809135445691888310215811960763854610955650118405201838535556356816065723307314636553086158837362728969354181145737882015584626315175412323427) (9166509822113029695990038817454159276870909498479726459161605477030594251607569471877529804939283272422469525092044468353325981718268229639244143604531200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2201769221249508221448890137688146470832987232275319497885042265687661049079203353183994091932476665351313495543614622203195725778892555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2912661273706664311061348770621458338758845696447841712618739280206918908476866292891955361437579968685958607497853218317593074123095402170363656704322699264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (480589110161599611325122547152540625895209539913893882582091981234141619898682938327172634637200694833183170237145781022402857230310741358110003356213245378560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((176193087415912582090246802167259686699628358526551845302749259916808337041095804018257315278766608011081067358301089541002244378923784 : Int) * 2912661273706664311061348770621458338758845696447841712618739280206918908476866292891955361437579968685958607497853218317593074123095402170363656704322699264 + (3903330107570841167152400231401804776789133777590369335807403817328856664761324578893759411747739703064540927269654093447864048221139411853 : Int) * 2201769221249508221448890137688146470832987232275319497885042265687661049079203353183994091932476665351313495543614622203195725778892555) * (480589110161599611325122547152540625895209539913893882582091981234141619898682938327172634637200694833183170237145781022402857230310741358110003356213245378560 : Int) = (38458380778792202645322624563821683933387161411589539221724158021493027961821345893878656526690379189715143012212652344644773648740462330614876290368068872673 : Int) * 2201769221249508221448890137688146470832987232275319497885042265687661049079203353183994091932476665351313495543614622203195725778892555 * 2912661273706664311061348770621458338758845696447841712618739280206918908476866292891955361437579968685958607497853218317593074123095402170363656704322699264 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G002082F03LogY * q11EdgeS003G002082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G002082F03LogY * q11EdgeS003G002082F03LogP6) / ((1 : Rat) - (q11EdgeS003G002082F03LogY ^ 2))))) = N3.frac (38458380778792202645322624563821683933387161411589539221724158021493027961821345893878656526690379189715143012212652344644773648740462330614876290368068872673) (480589110161599611325122547152540625895209539913893882582091981234141619898682938327172634637200694833183170237145781022402857230310741358110003356213245378560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (480589110161599611325122547152540625895209539913893882582091981234141619898682938327172634637200694833183170237145781022402857230310741358110003356213245378560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1191114614202 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (480589110161599611325122547152540625895209539913893882582091981234141619898682938327172634637200694833183170237145781022402857230310741358110003356213245378560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((38458380778792202645322624563821683933387161411589539221724158021493027961821345893878656526690379189715143012212652344644773648740462330614876290368068872673 : Int) * 1191114614202 + (1 : Int) * 480589110161599611325122547152540625895209539913893882582091981234141619898682938327172634637200694833183170237145781022402857230310741358110003356213245378560) * (480589110161599611325122547152540625895209539913893882582091981234141619898682938327172634637200694833183170237145781022402857230310741358110003356213245378560 : Int) = (38458380779195681122063148342689144578800175860190520471456768279044703596966145772557194310825154319123450413512578864708913021284040831261588936803178473953 : Int) * 480589110161599611325122547152540625895209539913893882582091981234141619898682938327172634637200694833183170237145781022402857230310741358110003356213245378560 * 1191114614202 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G002082F03LogY * q11EdgeS003G002082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G002082F03LogY * q11EdgeS003G002082F03LogP6) / ((1 : Rat) - (q11EdgeS003G002082F03LogY ^ 2))))) + ((q11EdgeS003G002082F03LogUp - q11EdgeS003G002082F03LogDown) / q11EdgeS003G002082F03LogDown)) = N3.frac (38458380779195681122063148342689144578800175860190520471456768279044703596966145772557194310825154319123450413512578864708913021284040831261588936803178473953) (480589110161599611325122547152540625895209539913893882582091981234141619898682938327172634637200694833183170237145781022402857230310741358110003356213245378560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G002082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (480589110161599611325122547152540625895209539913893882582091981234141619898682938327172634637200694833183170237145781022402857230310741358110003356213245378560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (9166509822113029695990038817454159276870909498479726459161605477030594251607569471877529804939283272422469525092044468353325981718268229639244143604531200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((38458380779195681122063148342689144578800175860190520471456768279044703596966145772557194310825154319123450413512578864708913021284040831261588936803178473953 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 480589110161599611325122547152540625895209539913893882582091981234141619898682938327172634637200694833183170237145781022402857230310741358110003356213245378560) * (9166509822113029695990038817454159276870909498479726459161605477030594251607569471877529804939283272422469525092044468353325981718268229639244143604531200000000000000000000 : Int) = (32502237593857275876605564949704425359016147507110555715212846766330144833630110972395404019012175350238397807862414292318973799624628958130766229778886564308485089978002333 : Int) * 480589110161599611325122547152540625895209539913893882582091981234141619898682938327172634637200694833183170237145781022402857230310741358110003356213245378560 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G002082F03LogY * q11EdgeS003G002082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G002082F03LogY * q11EdgeS003G002082F03LogP6) / ((1 : Rat) - (q11EdgeS003G002082F03LogY ^ 2))))) + ((q11EdgeS003G002082F03LogUp - q11EdgeS003G002082F03LogDown) / q11EdgeS003G002082F03LogDown)) + ((q11EdgeS003G002082F03LogK : Rat) * L2.hi)) = N3.frac (32502237593857275876605564949704425359016147507110555715212846766330144833630110972395404019012175350238397807862414292318973799624628958130766229778886564308485089978002333) (9166509822113029695990038817454159276870909498479726459161605477030594251607569471877529804939283272422469525092044468353325981718268229639244143604531200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (9166509822113029695990038817454159276870909498479726459161605477030594251607569471877529804939283272422469525092044468353325981718268229639244143604531200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3898603596863 : Int) * 9166509822113029695990038817454159276870909498479726459161605477030594251607569471877529804939283272422469525092044468353325981718268229639244143604531200000000000000000000 ≤ (32502237593849580110781391883983809135445691888310215811960763854610955650118405201838535556356816065723307314636553086158837362728969354181145737882015584626315175412323427 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5977525974265856104216904714165092859311569487046803886400372053030067591743034130160067504573038513475878123720396905784946939554538670106147943374453602414703190948708352 rfl
  have hInt114 : (32502237593849580110781391883983809135445691888310215811960763854610955650118405201838535556356816065723307314636553086158837362728969354181145737882015584626315175412323427 : Int) * 1099511627776 < ((3898603596863 : Int)+1) * 9166509822113029695990038817454159276870909498479726459161605477030594251607569471877529804939283272422469525092044468353325981718268229639244143604531200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3188983847847173591773134103289066417559340011432922572761233424000526659864535341717462300366244758946591401371647562568379042163729559533096200230077597585296809051291647 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G002082F03LogY * q11EdgeS003G002082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G002082F03LogY * q11EdgeS003G002082F03LogP6) / ((1 : Rat) - (q11EdgeS003G002082F03LogY ^ 2))))) + ((q11EdgeS003G002082F03LogK : Rat) * L2.lo))) = N3.frac (3898603596863) 1099511627776 := root129_rdn_cert (3898603596863 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (9166509822113029695990038817454159276870909498479726459161605477030594251607569471877529804939283272422469525092044468353325981718268229639244143604531200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3898603596865 : Int)-1) * 9166509822113029695990038817454159276870909498479726459161605477030594251607569471877529804939283272422469525092044468353325981718268229639244143604531200000000000000000000 < (32502237593857275876605564949704425359016147507110555715212846766330144833630110972395404019012175350238397807862414292318973799624628958130766229778886564308485089978002333 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5272600160472264107837836316456529631567735355351115754118172353847465075490282009595291906935614283762764603210684690827016365690976183441332591168388290339169189555601407 rfl
  have hInt118 : (32502237593857275876605564949704425359016147507110555715212846766330144833630110972395404019012175350238397807862414292318973799624628958130766229778886564308485089978002333 : Int) * 1099511627776 ≤ (3898603596865 : Int) * 9166509822113029695990038817454159276870909498479726459161605477030594251607569471877529804939283272422469525092044468353325981718268229639244143604531200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3893909661640765588152202500997629645303174143128610705043433123183129176117287462282237898003668988659704921881359777526309616027292046197911552436142909660830810444398592 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G002082F03LogY * q11EdgeS003G002082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G002082F03LogY * q11EdgeS003G002082F03LogP6) / ((1 : Rat) - (q11EdgeS003G002082F03LogY ^ 2))))) + ((q11EdgeS003G002082F03LogUp - q11EdgeS003G002082F03LogDown) / q11EdgeS003G002082F03LogDown)) + ((q11EdgeS003G002082F03LogK : Rat) * L2.hi))) = N3.frac (3898603596865) 1099511627776 := root129_rup_cert (3898603596865 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G002082F03LogPositive.lo = N3.frac (3898603596863) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G002082F03LogPositive.hi = N3.frac (3898603596865) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3898603596863 : Int) * 1099511627776 = (3898603596863 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G002082F03LogY * q11EdgeS003G002082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G002082F03LogY * q11EdgeS003G002082F03LogP6) / ((1 : Rat) - (q11EdgeS003G002082F03LogY ^ 2))))) + ((q11EdgeS003G002082F03LogK : Rat) * L2.lo))) = q11EdgeS003G002082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3898603596865 : Int) * 1099511627776 = (3898603596865 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G002082F03LogY * q11EdgeS003G002082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G002082F03LogY * q11EdgeS003G002082F03LogP6) / ((1 : Rat) - (q11EdgeS003G002082F03LogY ^ 2))))) + ((q11EdgeS003G002082F03LogUp - q11EdgeS003G002082F03LogDown) / q11EdgeS003G002082F03LogDown)) + ((q11EdgeS003G002082F03LogK : Rat) * L2.hi))) = q11EdgeS003G002082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G002082F03LogValue : QI := ⟨((3898603596863 : Rat) / 1099511627776), ((3898603596865 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G002082F03LogValue_exact : logI q11EdgeS003G002082F03LogArgument = q11EdgeS003G002082F03LogValue := by
  refine q11LogI082_exact q11EdgeS003G002082F03LogArgument q11EdgeS003G002082F03LogK q11EdgeS003G002082F03LogPositive q11EdgeS003G002082F03LogValue q11EdgeS003G002082F03LogK_exact q11EdgeS003G002082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082F03LogArgument = N3.frac (882109995762209432577207931766513717563196281) (25445971617497494354832848259288682025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25445971617497494354832848259288682025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25445971617497494354832848259288682024999999 rfl
  have hInt7 : (0 : Int) * 25445971617497494354832848259288682025000000 < (882109995762209432577207931766513717563196281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 882109995762209432577207931766513717563196280 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G002082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G002082F03LogPositive.lo = N3.frac (3898603596863) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G002082F03LogPositive.hi = N3.frac (3898603596865) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G002082F03LogValue.lo = N3.frac (3898603596863) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G002082F03LogValue.hi = N3.frac (3898603596865) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3898603596863 : Int) * 1099511627776 = (3898603596863 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G002082F03LogPositive.lo = q11EdgeS003G002082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3898603596865 : Int) * 1099511627776 = (3898603596865 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G002082F03LogPositive.hi = q11EdgeS003G002082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G002082F03AtanMagnitude : Rat := ((29680731205497294465909 : Rat) / 1078976769550000000000)
def q11EdgeS003G002082F03AtanReduced : Rat := ((1078976769550000000000 : Rat) / 29680731205497294465909)
def q11EdgeS003G002082F03AtanRatio : Rat := ((1078976769550000000000 : Rat) / 29680731205497294465909)
def q11EdgeS003G002082F03AtanDown : Rat := ((4996286547 : Rat) / 137438953472)
def q11EdgeS003G002082F03AtanUp : Rat := ((39970292377 : Rat) / 1099511627776)
def q11EdgeS003G002082F03AtanIndex : Nat := 0
theorem q11EdgeS003G002082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G002082F03AtanArgument = q11EdgeS003G002082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS003G002082F03AtanArgument = N3.frac (29680731205497294465909) (1078976769550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1078976769550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1078976769549999999999 rfl
  have hInt5 : (0 : Int) * 1078976769550000000000 ≤ (29680731205497294465909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29680731205497294465909 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G002082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G002082F03AtanMagnitude = N3.frac (29680731205497294465909) (1078976769550000000000) := rfl
  have hInt8 : (1078976769550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1078976769550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29680731205497294465909 : Int) * 1078976769550000000000 = (29680731205497294465909 : Int) * 1078976769550000000000 := rfl
  have hBridge11 : q11EdgeS003G002082F03AtanArgument = q11EdgeS003G002082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G002082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS003G002082F03AtanMagnitude = q11EdgeS003G002082F03AtanReduced := by
  have hBridge1 : q11EdgeS003G002082F03AtanMagnitude = N3.frac (29680731205497294465909) (1078976769550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1078976769550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1078976769549999999999 rfl
  have hInt5 : (1 : Int) * 1078976769550000000000 < (29680731205497294465909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28601754435947294465908 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G002082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1078976769550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29680731205497294465909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29680731205497294465909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1078976769550000000000 * (29680731205497294465909 : Int) = (1078976769550000000000 : Int) * 1 * (29680731205497294465909 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G002082F03AtanMagnitude) = N3.frac (1078976769550000000000) (29680731205497294465909) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G002082F03AtanReduced = N3.frac (1078976769550000000000) (29680731205497294465909) := rfl
  have hInt14 : (29680731205497294465909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (29680731205497294465909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1078976769550000000000 : Int) * 29680731205497294465909 = (1078976769550000000000 : Int) * 29680731205497294465909 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G002082F03AtanMagnitude) = q11EdgeS003G002082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G002082F03AtanIndex_exact : atIdx q11EdgeS003G002082F03AtanReduced = q11EdgeS003G002082F03AtanIndex := by
  have hBridge1 : q11EdgeS003G002082F03AtanReduced = N3.frac (1078976769550000000000) (29680731205497294465909) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (29680731205497294465909 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29680731205497294465908 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1078976769550000000000 : Int) * 8 < (1 : Int) * 29680731205497294465909 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21048917049097294465908 rfl
  have hBridge13 : q11EdgeS003G002082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G002082F03AtanIndex]
theorem q11EdgeS003G002082F03AtanRatio_exact : (q11EdgeS003G002082F03AtanReduced - (q11EdgeS003G002082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS003G002082F03AtanReduced * ((q11EdgeS003G002082F03AtanIndex : Rat) / 4)) = q11EdgeS003G002082F03AtanRatio := by
  have hBridge1 : q11EdgeS003G002082F03AtanReduced = N3.frac (1078976769550000000000) (29680731205497294465909) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G002082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G002082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G002082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G002082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (29680731205497294465909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29680731205497294465909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1078976769550000000000 : Int) * 1 - (0 : Int) * 29680731205497294465909) * (29680731205497294465909 : Int) = (1078976769550000000000 : Int) * 29680731205497294465909 * 1 := rfl
  have hBridge16 : (q11EdgeS003G002082F03AtanReduced - ((q11EdgeS003G002082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (1078976769550000000000) (29680731205497294465909) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (29680731205497294465909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1078976769550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 29680731205497294465909 * 1 := rfl
  have hBridge22 : (q11EdgeS003G002082F03AtanReduced * ((q11EdgeS003G002082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G002082F03AtanReduced * ((q11EdgeS003G002082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (29680731205497294465909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29680731205497294465909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1078976769550000000000 : Int) * 1 * (29680731205497294465909 : Int) = (1078976769550000000000 : Int) * 29680731205497294465909 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G002082F03AtanReduced - ((q11EdgeS003G002082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G002082F03AtanReduced * ((q11EdgeS003G002082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1078976769550000000000) (29680731205497294465909) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G002082F03AtanRatio = N3.frac (1078976769550000000000) (29680731205497294465909) := rfl
  have hInt35 : (29680731205497294465909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (29680731205497294465909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1078976769550000000000 : Int) * 29680731205497294465909 = (1078976769550000000000 : Int) * 29680731205497294465909 := rfl
  have hBridge38 : ((q11EdgeS003G002082F03AtanReduced - ((q11EdgeS003G002082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G002082F03AtanReduced * ((q11EdgeS003G002082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G002082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G002082F03AtanDown_exact : rdn q11EdgeS003G002082F03AtanRatio = q11EdgeS003G002082F03AtanDown := by
  have hBridge1 : q11EdgeS003G002082F03AtanRatio = N3.frac (1078976769550000000000) (29680731205497294465909) := rfl
  have hInt2 : 0 < (29680731205497294465909 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (39970292376 : Int) * 29680731205497294465909 ≤ (1078976769550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3216732741450505390216 rfl
  have hInt4 : (1078976769550000000000 : Int) * 1099511627776 < ((39970292376 : Int)+1) * 29680731205497294465909 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26463998464046789075692 rfl
  have hBridge5 : (rdn q11EdgeS003G002082F03AtanRatio) = N3.frac (39970292376) 1099511627776 := root129_rdn_cert (39970292376 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G002082F03AtanDown = N3.frac (4996286547) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (39970292376 : Int) * 137438953472 = (4996286547 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G002082F03AtanRatio) = q11EdgeS003G002082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G002082F03AtanUp_exact : rup q11EdgeS003G002082F03AtanRatio = q11EdgeS003G002082F03AtanUp := by
  have hBridge1 : q11EdgeS003G002082F03AtanRatio = N3.frac (1078976769550000000000) (29680731205497294465909) := rfl
  have hInt2 : 0 < (29680731205497294465909 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((39970292377 : Int)-1) * 29680731205497294465909 < (1078976769550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3216732741450505390215 rfl
  have hInt4 : (1078976769550000000000 : Int) * 1099511627776 ≤ (39970292377 : Int) * 29680731205497294465909 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26463998464046789075693 rfl
  have hBridge5 : (rup q11EdgeS003G002082F03AtanRatio) = N3.frac (39970292377) 1099511627776 := root129_rup_cert (39970292377 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G002082F03AtanUp = N3.frac (39970292377) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (39970292377 : Int) * 1099511627776 = (39970292377 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G002082F03AtanRatio) = q11EdgeS003G002082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G002082F03AtanH0 : Rat := ((132211698468747022490575930424571536711197607047727299690633707258968617911615195063580356853409189508761844177619 : Rat) / (55 * 2 ^ 370))
def q11EdgeS003G002082F03AtanH1 : Rat := ((6996764171652752153018846925575397006575296940552990898547142993840114570761737082661961967 : Rat) / (165 * 2 ^ 296))
def q11EdgeS003G002082F03AtanH2 : Rat := ((74069941202541898352564626699300878644900941083929297070310297286819 : Rat) / (55 * 2 ^ 222))
def q11EdgeS003G002082F03AtanH3 : Rat := ((3920901269157189288588301032583237917858052215 : Rat) / (77 * 2 ^ 148))
def q11EdgeS003G002082F03AtanH4 : Rat := ((207559459332926790753743 : Rat) / (99 * 2 ^ 74))
def q11EdgeS003G002082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G002082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G002082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G002082F03AtanP1 : Rat := ((24962879259733183209 : Rat) / (1 * 2 ^ 74))
def q11EdgeS003G002082F03AtanP2 : Rat := ((623145340936017116923523881879959537681 : Rat) / (1 * 2 ^ 148))
def q11EdgeS003G002082F03AtanP3 : Rat := ((15555501907051065034860080293637325318241149545006111998329 : Rat) / (1 * 2 ^ 222))
def q11EdgeS003G002082F03AtanP4 : Rat := ((388310115930265010018386129918240228390644242796355352490574507877759258857761 : Rat) / (1 * 2 ^ 296))
def q11EdgeS003G002082F03AtanP5 : Rat := ((9693338539300200365846312051455015854806782396433244640991403326539214270275025411217893884535049 : Rat) / (1 * 2 ^ 370))
def q11EdgeS003G002082F03AtanP6 : Rat := ((241973639580269321143296608609482329124173545380022873019058839757533486189970548046407945623476195577133573698792241 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS003G002082F03AtanH6_exact : hsum (-q11EdgeS003G002082F03AtanDown ^ 2) 6 0 = q11EdgeS003G002082F03AtanH6 := by
  have hBridge1 : q11EdgeS003G002082F03AtanDown = N3.frac (4996286547) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4996286547 : Int) * (4996286547 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (24962879259733183209 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G002082F03AtanDown * q11EdgeS003G002082F03AtanDown) = N3.frac (24962879259733183209) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082F03AtanDown ^ 2) = (q11EdgeS003G002082F03AtanDown * q11EdgeS003G002082F03AtanDown) := pow_two q11EdgeS003G002082F03AtanDown
  have hBridge8 : (q11EdgeS003G002082F03AtanDown ^ 2) = N3.frac (24962879259733183209) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082F03AtanDown ^ 2)) = N3.frac (-24962879259733183209) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (24962879259733183209) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G002082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G002082F03AtanH5_exact : hsum (-q11EdgeS003G002082F03AtanDown ^ 2) 5 1 = q11EdgeS003G002082F03AtanH5 := by
  have hBridge1 : q11EdgeS003G002082F03AtanDown = N3.frac (4996286547) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4996286547 : Int) * (4996286547 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (24962879259733183209 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G002082F03AtanDown * q11EdgeS003G002082F03AtanDown) = N3.frac (24962879259733183209) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082F03AtanDown ^ 2) = (q11EdgeS003G002082F03AtanDown * q11EdgeS003G002082F03AtanDown) := pow_two q11EdgeS003G002082F03AtanDown
  have hBridge8 : (q11EdgeS003G002082F03AtanDown ^ 2) = N3.frac (24962879259733183209) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082F03AtanDown ^ 2)) = N3.frac (-24962879259733183209) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (24962879259733183209) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-24962879259733183209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G002082F03AtanDown ^ 2)) * q11EdgeS003G002082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G002082F03AtanDown ^ 2)) * q11EdgeS003G002082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G002082F03AtanDown ^ 2)) * q11EdgeS003G002082F03AtanH6)) = q11EdgeS003G002082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082F03AtanDown ^ 2) 5 0 q11EdgeS003G002082F03AtanH6 q11EdgeS003G002082F03AtanH5 q11EdgeS003G002082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_af64ac5f8cb81ac6 : q11EdgeS003G002082F03AtanH4 = N3.frac (207559459332926790753743) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS003G002082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082F03AtanH4_exact : hsum (-q11EdgeS003G002082F03AtanDown ^ 2) 4 2 = q11EdgeS003G002082F03AtanH4 := by
  have hBridge1 : q11EdgeS003G002082F03AtanDown = N3.frac (4996286547) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4996286547 : Int) * (4996286547 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (24962879259733183209 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G002082F03AtanDown * q11EdgeS003G002082F03AtanDown) = N3.frac (24962879259733183209) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082F03AtanDown ^ 2) = (q11EdgeS003G002082F03AtanDown * q11EdgeS003G002082F03AtanDown) := pow_two q11EdgeS003G002082F03AtanDown
  have hBridge8 : (q11EdgeS003G002082F03AtanDown ^ 2) = N3.frac (24962879259733183209) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082F03AtanDown ^ 2)) = N3.frac (-24962879259733183209) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (24962879259733183209) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082F03AtanH4 = N3.frac (207559459332926790753743) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_af64ac5f8cb81ac6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-24962879259733183209 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-24962879259733183209 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G002082F03AtanDown ^ 2)) * q11EdgeS003G002082F03AtanH5) = N3.frac (-24962879259733183209) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-24962879259733183209 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207559459332926790753743 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G002082F03AtanDown ^ 2)) * q11EdgeS003G002082F03AtanH5)) = N3.frac (207559459332926790753743) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207559459332926790753743 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207559459332926790753743 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G002082F03AtanDown ^ 2)) * q11EdgeS003G002082F03AtanH5)) = q11EdgeS003G002082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082F03AtanDown ^ 2) 4 1 q11EdgeS003G002082F03AtanH5 q11EdgeS003G002082F03AtanH4 q11EdgeS003G002082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_dd31cdb0e8c152ef : q11EdgeS003G002082F03AtanH3 = N3.frac (3920901269157189288588301032583237917858052215) (((77 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS003G002082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082F03AtanH3_exact : hsum (-q11EdgeS003G002082F03AtanDown ^ 2) 3 3 = q11EdgeS003G002082F03AtanH3 := by
  have hBridge1 : q11EdgeS003G002082F03AtanDown = N3.frac (4996286547) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4996286547 : Int) * (4996286547 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (24962879259733183209 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G002082F03AtanDown * q11EdgeS003G002082F03AtanDown) = N3.frac (24962879259733183209) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082F03AtanDown ^ 2) = (q11EdgeS003G002082F03AtanDown * q11EdgeS003G002082F03AtanDown) := pow_two q11EdgeS003G002082F03AtanDown
  have hBridge8 : (q11EdgeS003G002082F03AtanDown ^ 2) = N3.frac (24962879259733183209) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082F03AtanDown ^ 2)) = N3.frac (-24962879259733183209) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (24962879259733183209) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082F03AtanH3 = N3.frac (3920901269157189288588301032583237917858052215) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_dd31cdb0e8c152ef
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082F03AtanH4 = N3.frac (207559459332926790753743) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_af64ac5f8cb81ac6
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-24962879259733183209 : Int) * (207559459332926790753743 : Int) * (((11 * 2 ^ 148 : Nat) : Int) : Int) = (-575697969171483474569340486124815313500143 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G002082F03AtanDown ^ 2)) * q11EdgeS003G002082F03AtanH4) = N3.frac (-575697969171483474569340486124815313500143) (((11 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 148 : Nat) : Int) + (-575697969171483474569340486124815313500143 : Int) * 7) * (((77 * 2 ^ 148 : Nat) : Int) : Int) = (3920901269157189288588301032583237917858052215 : Int) * 7 * ((11 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G002082F03AtanDown ^ 2)) * q11EdgeS003G002082F03AtanH4)) = N3.frac (3920901269157189288588301032583237917858052215) (((77 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (3920901269157189288588301032583237917858052215 : Int) * ((77 * 2 ^ 148 : Nat) : Int) = (3920901269157189288588301032583237917858052215 : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G002082F03AtanDown ^ 2)) * q11EdgeS003G002082F03AtanH4)) = q11EdgeS003G002082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082F03AtanDown ^ 2) 3 2 q11EdgeS003G002082F03AtanH4 q11EdgeS003G002082F03AtanH3 q11EdgeS003G002082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0d06ce93bbdd7b98 : q11EdgeS003G002082F03AtanH2 = N3.frac (74069941202541898352564626699300878644900941083929297070310297286819) (((55 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS003G002082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082F03AtanH2_exact : hsum (-q11EdgeS003G002082F03AtanDown ^ 2) 2 4 = q11EdgeS003G002082F03AtanH2 := by
  have hBridge1 : q11EdgeS003G002082F03AtanDown = N3.frac (4996286547) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4996286547 : Int) * (4996286547 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (24962879259733183209 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G002082F03AtanDown * q11EdgeS003G002082F03AtanDown) = N3.frac (24962879259733183209) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082F03AtanDown ^ 2) = (q11EdgeS003G002082F03AtanDown * q11EdgeS003G002082F03AtanDown) := pow_two q11EdgeS003G002082F03AtanDown
  have hBridge8 : (q11EdgeS003G002082F03AtanDown ^ 2) = N3.frac (24962879259733183209) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082F03AtanDown ^ 2)) = N3.frac (-24962879259733183209) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (24962879259733183209) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082F03AtanH2 = N3.frac (74069941202541898352564626699300878644900941083929297070310297286819) (((55 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_0d06ce93bbdd7b98
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082F03AtanH3 = N3.frac (3920901269157189288588301032583237917858052215) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_dd31cdb0e8c152ef
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-24962879259733183209 : Int) * (3920901269157189288588301032583237917858052215 : Int) * (((11 * 2 ^ 222 : Nat) : Int) : Int) = (-13982426424472216553932958000621141520241215611455450544926179705 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G002082F03AtanDown ^ 2)) * q11EdgeS003G002082F03AtanH3) = N3.frac (-13982426424472216553932958000621141520241215611455450544926179705) (((11 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 222 : Nat) : Int) + (-13982426424472216553932958000621141520241215611455450544926179705 : Int) * 5) * (((55 * 2 ^ 222 : Nat) : Int) : Int) = (74069941202541898352564626699300878644900941083929297070310297286819 : Int) * 5 * ((11 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G002082F03AtanDown ^ 2)) * q11EdgeS003G002082F03AtanH3)) = N3.frac (74069941202541898352564626699300878644900941083929297070310297286819) (((55 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (74069941202541898352564626699300878644900941083929297070310297286819 : Int) * ((55 * 2 ^ 222 : Nat) : Int) = (74069941202541898352564626699300878644900941083929297070310297286819 : Int) * ((55 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G002082F03AtanDown ^ 2)) * q11EdgeS003G002082F03AtanH3)) = q11EdgeS003G002082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082F03AtanDown ^ 2) 2 3 q11EdgeS003G002082F03AtanH3 q11EdgeS003G002082F03AtanH2 q11EdgeS003G002082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c367f00f55e33a75 : q11EdgeS003G002082F03AtanH1 = N3.frac (6996764171652752153018846925575397006575296940552990898547142993840114570761737082661961967) (((165 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS003G002082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082F03AtanH1_exact : hsum (-q11EdgeS003G002082F03AtanDown ^ 2) 1 5 = q11EdgeS003G002082F03AtanH1 := by
  have hBridge1 : q11EdgeS003G002082F03AtanDown = N3.frac (4996286547) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4996286547 : Int) * (4996286547 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (24962879259733183209 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G002082F03AtanDown * q11EdgeS003G002082F03AtanDown) = N3.frac (24962879259733183209) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082F03AtanDown ^ 2) = (q11EdgeS003G002082F03AtanDown * q11EdgeS003G002082F03AtanDown) := pow_two q11EdgeS003G002082F03AtanDown
  have hBridge8 : (q11EdgeS003G002082F03AtanDown ^ 2) = N3.frac (24962879259733183209) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082F03AtanDown ^ 2)) = N3.frac (-24962879259733183209) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (24962879259733183209) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082F03AtanH1 = N3.frac (6996764171652752153018846925575397006575296940552990898547142993840114570761737082661961967) (((165 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_c367f00f55e33a75
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082F03AtanH2 = N3.frac (74069941202541898352564626699300878644900941083929297070310297286819) (((55 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_0d06ce93bbdd7b98
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-24962879259733183209 : Int) * (74069941202541898352564626699300878644900941083929297070310297286819 : Int) * (((55 * 2 ^ 296 : Nat) : Int) : Int) = (-1848998999014589509645042777280140679708554224554987671529933605190382391577614947822171 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((55 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G002082F03AtanDown ^ 2)) * q11EdgeS003G002082F03AtanH2) = N3.frac (-1848998999014589509645042777280140679708554224554987671529933605190382391577614947822171) (((55 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 296 : Nat) : Int) + (-1848998999014589509645042777280140679708554224554987671529933605190382391577614947822171 : Int) * 3) * (((165 * 2 ^ 296 : Nat) : Int) : Int) = (6996764171652752153018846925575397006575296940552990898547142993840114570761737082661961967 : Int) * 3 * ((55 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G002082F03AtanDown ^ 2)) * q11EdgeS003G002082F03AtanH2)) = N3.frac (6996764171652752153018846925575397006575296940552990898547142993840114570761737082661961967) (((165 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (6996764171652752153018846925575397006575296940552990898547142993840114570761737082661961967 : Int) * ((165 * 2 ^ 296 : Nat) : Int) = (6996764171652752153018846925575397006575296940552990898547142993840114570761737082661961967 : Int) * ((165 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G002082F03AtanDown ^ 2)) * q11EdgeS003G002082F03AtanH2)) = q11EdgeS003G002082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082F03AtanDown ^ 2) 1 4 q11EdgeS003G002082F03AtanH2 q11EdgeS003G002082F03AtanH1 q11EdgeS003G002082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ab73da3b72805848 : q11EdgeS003G002082F03AtanH0 = N3.frac (132211698468747022490575930424571536711197607047727299690633707258968617911615195063580356853409189508761844177619) (((55 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS003G002082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082F03AtanH0_exact : hsum (-q11EdgeS003G002082F03AtanDown ^ 2) 0 6 = q11EdgeS003G002082F03AtanH0 := by
  have hBridge1 : q11EdgeS003G002082F03AtanDown = N3.frac (4996286547) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4996286547 : Int) * (4996286547 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (24962879259733183209 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G002082F03AtanDown * q11EdgeS003G002082F03AtanDown) = N3.frac (24962879259733183209) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082F03AtanDown ^ 2) = (q11EdgeS003G002082F03AtanDown * q11EdgeS003G002082F03AtanDown) := pow_two q11EdgeS003G002082F03AtanDown
  have hBridge8 : (q11EdgeS003G002082F03AtanDown ^ 2) = N3.frac (24962879259733183209) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082F03AtanDown ^ 2)) = N3.frac (-24962879259733183209) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (24962879259733183209) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082F03AtanH0 = N3.frac (132211698468747022490575930424571536711197607047727299690633707258968617911615195063580356853409189508761844177619) (((55 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_ab73da3b72805848
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082F03AtanH1 = N3.frac (6996764171652752153018846925575397006575296940552990898547142993840114570761737082661961967) (((165 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_c367f00f55e33a75
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-24962879259733183209 : Int) * (6996764171652752153018846925575397006575296940552990898547142993840114570761737082661961967 : Int) * (((55 * 2 ^ 370 : Nat) : Int) : Int) = (-58219793075264904159616786603924670600834106789275427600920257725394382839552472295170735620983845996733670701 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((165 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G002082F03AtanDown ^ 2)) * q11EdgeS003G002082F03AtanH1) = N3.frac (-58219793075264904159616786603924670600834106789275427600920257725394382839552472295170735620983845996733670701) (((55 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 370 : Nat) : Int) + (-58219793075264904159616786603924670600834106789275427600920257725394382839552472295170735620983845996733670701 : Int) * 1) * (((55 * 2 ^ 370 : Nat) : Int) : Int) = (132211698468747022490575930424571536711197607047727299690633707258968617911615195063580356853409189508761844177619 : Int) * 1 * ((55 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G002082F03AtanDown ^ 2)) * q11EdgeS003G002082F03AtanH1)) = N3.frac (132211698468747022490575930424571536711197607047727299690633707258968617911615195063580356853409189508761844177619) (((55 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (132211698468747022490575930424571536711197607047727299690633707258968617911615195063580356853409189508761844177619 : Int) * ((55 * 2 ^ 370 : Nat) : Int) = (132211698468747022490575930424571536711197607047727299690633707258968617911615195063580356853409189508761844177619 : Int) * ((55 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G002082F03AtanDown ^ 2)) * q11EdgeS003G002082F03AtanH1)) = q11EdgeS003G002082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082F03AtanDown ^ 2) 0 5 q11EdgeS003G002082F03AtanH1 q11EdgeS003G002082F03AtanH0 q11EdgeS003G002082F03AtanH1_exact hBridge33
theorem q11EdgeS003G002082F03AtanP0_exact : (q11EdgeS003G002082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G002082F03AtanP0 := by
  have hBridge1 : q11EdgeS003G002082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G002082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_fb266937f4cf1cdd : q11EdgeS003G002082F03AtanP1 = N3.frac (24962879259733183209) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS003G002082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082F03AtanP1_exact : (q11EdgeS003G002082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G002082F03AtanP1 := by
  have hBridge1 : q11EdgeS003G002082F03AtanP1 = N3.frac (24962879259733183209) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_fb266937f4cf1cdd
  have hBridge2 : q11EdgeS003G002082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G002082F03AtanDown = N3.frac (4996286547) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4996286547 : Int) * (4996286547 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (24962879259733183209 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G002082F03AtanDown * q11EdgeS003G002082F03AtanDown) = N3.frac (24962879259733183209) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082F03AtanDown ^ 2) = (q11EdgeS003G002082F03AtanDown * q11EdgeS003G002082F03AtanDown) := pow_two q11EdgeS003G002082F03AtanDown
  have hBridge10 : (q11EdgeS003G002082F03AtanDown ^ 2) = N3.frac (24962879259733183209) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (24962879259733183209 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (24962879259733183209 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082F03AtanP0 * (q11EdgeS003G002082F03AtanDown ^ 2)) = N3.frac (24962879259733183209) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24962879259733183209 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (24962879259733183209 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082F03AtanP0 * (q11EdgeS003G002082F03AtanDown ^ 2)) = q11EdgeS003G002082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082F03AtanDown ^ 2) 0 q11EdgeS003G002082F03AtanP0 q11EdgeS003G002082F03AtanP1 q11EdgeS003G002082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ed83586ca8b155dd : q11EdgeS003G002082F03AtanP2 = N3.frac (623145340936017116923523881879959537681) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS003G002082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082F03AtanP2_exact : (q11EdgeS003G002082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G002082F03AtanP2 := by
  have hBridge1 : q11EdgeS003G002082F03AtanP2 = N3.frac (623145340936017116923523881879959537681) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_ed83586ca8b155dd
  have hBridge2 : q11EdgeS003G002082F03AtanP1 = N3.frac (24962879259733183209) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_fb266937f4cf1cdd
  have hBridge3 : q11EdgeS003G002082F03AtanDown = N3.frac (4996286547) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4996286547 : Int) * (4996286547 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (24962879259733183209 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G002082F03AtanDown * q11EdgeS003G002082F03AtanDown) = N3.frac (24962879259733183209) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082F03AtanDown ^ 2) = (q11EdgeS003G002082F03AtanDown * q11EdgeS003G002082F03AtanDown) := pow_two q11EdgeS003G002082F03AtanDown
  have hBridge10 : (q11EdgeS003G002082F03AtanDown ^ 2) = N3.frac (24962879259733183209) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24962879259733183209 : Int) * (24962879259733183209 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (623145340936017116923523881879959537681 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082F03AtanP1 * (q11EdgeS003G002082F03AtanDown ^ 2)) = N3.frac (623145340936017116923523881879959537681) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (623145340936017116923523881879959537681 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (623145340936017116923523881879959537681 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082F03AtanP1 * (q11EdgeS003G002082F03AtanDown ^ 2)) = q11EdgeS003G002082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082F03AtanDown ^ 2) 1 q11EdgeS003G002082F03AtanP1 q11EdgeS003G002082F03AtanP2 q11EdgeS003G002082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_97dc70f3670e6873 : q11EdgeS003G002082F03AtanP3 = N3.frac (15555501907051065034860080293637325318241149545006111998329) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS003G002082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082F03AtanP3_exact : (q11EdgeS003G002082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G002082F03AtanP3 := by
  have hBridge1 : q11EdgeS003G002082F03AtanP3 = N3.frac (15555501907051065034860080293637325318241149545006111998329) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_97dc70f3670e6873
  have hBridge2 : q11EdgeS003G002082F03AtanP2 = N3.frac (623145340936017116923523881879959537681) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_ed83586ca8b155dd
  have hBridge3 : q11EdgeS003G002082F03AtanDown = N3.frac (4996286547) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4996286547 : Int) * (4996286547 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (24962879259733183209 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G002082F03AtanDown * q11EdgeS003G002082F03AtanDown) = N3.frac (24962879259733183209) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082F03AtanDown ^ 2) = (q11EdgeS003G002082F03AtanDown * q11EdgeS003G002082F03AtanDown) := pow_two q11EdgeS003G002082F03AtanDown
  have hBridge10 : (q11EdgeS003G002082F03AtanDown ^ 2) = N3.frac (24962879259733183209) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (623145340936017116923523881879959537681 : Int) * (24962879259733183209 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (15555501907051065034860080293637325318241149545006111998329 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082F03AtanP2 * (q11EdgeS003G002082F03AtanDown ^ 2)) = N3.frac (15555501907051065034860080293637325318241149545006111998329) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15555501907051065034860080293637325318241149545006111998329 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (15555501907051065034860080293637325318241149545006111998329 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082F03AtanP2 * (q11EdgeS003G002082F03AtanDown ^ 2)) = q11EdgeS003G002082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082F03AtanDown ^ 2) 2 q11EdgeS003G002082F03AtanP2 q11EdgeS003G002082F03AtanP3 q11EdgeS003G002082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_76b6496bcfb6f39a : q11EdgeS003G002082F03AtanP4 = N3.frac (388310115930265010018386129918240228390644242796355352490574507877759258857761) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS003G002082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082F03AtanP4_exact : (q11EdgeS003G002082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G002082F03AtanP4 := by
  have hBridge1 : q11EdgeS003G002082F03AtanP4 = N3.frac (388310115930265010018386129918240228390644242796355352490574507877759258857761) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_76b6496bcfb6f39a
  have hBridge2 : q11EdgeS003G002082F03AtanP3 = N3.frac (15555501907051065034860080293637325318241149545006111998329) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_97dc70f3670e6873
  have hBridge3 : q11EdgeS003G002082F03AtanDown = N3.frac (4996286547) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4996286547 : Int) * (4996286547 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (24962879259733183209 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G002082F03AtanDown * q11EdgeS003G002082F03AtanDown) = N3.frac (24962879259733183209) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082F03AtanDown ^ 2) = (q11EdgeS003G002082F03AtanDown * q11EdgeS003G002082F03AtanDown) := pow_two q11EdgeS003G002082F03AtanDown
  have hBridge10 : (q11EdgeS003G002082F03AtanDown ^ 2) = N3.frac (24962879259733183209) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15555501907051065034860080293637325318241149545006111998329 : Int) * (24962879259733183209 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (388310115930265010018386129918240228390644242796355352490574507877759258857761 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082F03AtanP3 * (q11EdgeS003G002082F03AtanDown ^ 2)) = N3.frac (388310115930265010018386129918240228390644242796355352490574507877759258857761) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (388310115930265010018386129918240228390644242796355352490574507877759258857761 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (388310115930265010018386129918240228390644242796355352490574507877759258857761 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082F03AtanP3 * (q11EdgeS003G002082F03AtanDown ^ 2)) = q11EdgeS003G002082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082F03AtanDown ^ 2) 3 q11EdgeS003G002082F03AtanP3 q11EdgeS003G002082F03AtanP4 q11EdgeS003G002082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c27c4be95daa78f9 : q11EdgeS003G002082F03AtanP5 = N3.frac (9693338539300200365846312051455015854806782396433244640991403326539214270275025411217893884535049) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS003G002082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082F03AtanP5_exact : (q11EdgeS003G002082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G002082F03AtanP5 := by
  have hBridge1 : q11EdgeS003G002082F03AtanP5 = N3.frac (9693338539300200365846312051455015854806782396433244640991403326539214270275025411217893884535049) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_c27c4be95daa78f9
  have hBridge2 : q11EdgeS003G002082F03AtanP4 = N3.frac (388310115930265010018386129918240228390644242796355352490574507877759258857761) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_76b6496bcfb6f39a
  have hBridge3 : q11EdgeS003G002082F03AtanDown = N3.frac (4996286547) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4996286547 : Int) * (4996286547 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (24962879259733183209 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G002082F03AtanDown * q11EdgeS003G002082F03AtanDown) = N3.frac (24962879259733183209) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082F03AtanDown ^ 2) = (q11EdgeS003G002082F03AtanDown * q11EdgeS003G002082F03AtanDown) := pow_two q11EdgeS003G002082F03AtanDown
  have hBridge10 : (q11EdgeS003G002082F03AtanDown ^ 2) = N3.frac (24962879259733183209) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (388310115930265010018386129918240228390644242796355352490574507877759258857761 : Int) * (24962879259733183209 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (9693338539300200365846312051455015854806782396433244640991403326539214270275025411217893884535049 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082F03AtanP4 * (q11EdgeS003G002082F03AtanDown ^ 2)) = N3.frac (9693338539300200365846312051455015854806782396433244640991403326539214270275025411217893884535049) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9693338539300200365846312051455015854806782396433244640991403326539214270275025411217893884535049 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (9693338539300200365846312051455015854806782396433244640991403326539214270275025411217893884535049 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082F03AtanP4 * (q11EdgeS003G002082F03AtanDown ^ 2)) = q11EdgeS003G002082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082F03AtanDown ^ 2) 4 q11EdgeS003G002082F03AtanP4 q11EdgeS003G002082F03AtanP5 q11EdgeS003G002082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0240c40ca7855696 : q11EdgeS003G002082F03AtanP6 = N3.frac (241973639580269321143296608609482329124173545380022873019058839757533486189970548046407945623476195577133573698792241) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS003G002082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082F03AtanP6_exact : (q11EdgeS003G002082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G002082F03AtanP6 := by
  have hBridge1 : q11EdgeS003G002082F03AtanP6 = N3.frac (241973639580269321143296608609482329124173545380022873019058839757533486189970548046407945623476195577133573698792241) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_0240c40ca7855696
  have hBridge2 : q11EdgeS003G002082F03AtanP5 = N3.frac (9693338539300200365846312051455015854806782396433244640991403326539214270275025411217893884535049) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_c27c4be95daa78f9
  have hBridge3 : q11EdgeS003G002082F03AtanDown = N3.frac (4996286547) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4996286547 : Int) * (4996286547 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (24962879259733183209 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G002082F03AtanDown * q11EdgeS003G002082F03AtanDown) = N3.frac (24962879259733183209) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082F03AtanDown ^ 2) = (q11EdgeS003G002082F03AtanDown * q11EdgeS003G002082F03AtanDown) := pow_two q11EdgeS003G002082F03AtanDown
  have hBridge10 : (q11EdgeS003G002082F03AtanDown ^ 2) = N3.frac (24962879259733183209) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9693338539300200365846312051455015854806782396433244640991403326539214270275025411217893884535049 : Int) * (24962879259733183209 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (241973639580269321143296608609482329124173545380022873019058839757533486189970548046407945623476195577133573698792241 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082F03AtanP5 * (q11EdgeS003G002082F03AtanDown ^ 2)) = N3.frac (241973639580269321143296608609482329124173545380022873019058839757533486189970548046407945623476195577133573698792241) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (241973639580269321143296608609482329124173545380022873019058839757533486189970548046407945623476195577133573698792241 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (241973639580269321143296608609482329124173545380022873019058839757533486189970548046407945623476195577133573698792241 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082F03AtanP5 * (q11EdgeS003G002082F03AtanDown ^ 2)) = q11EdgeS003G002082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082F03AtanDown ^ 2) 5 q11EdgeS003G002082F03AtanP5 q11EdgeS003G002082F03AtanP6 q11EdgeS003G002082F03AtanP5_exact hBridge19
def q11EdgeS003G002082F03AtanSeries : QI := ⟨((162210982195899531923611280680253584402705404154806958302563565751958489876318766833485443071694245259732831363096642509644305755905757019038701371 : Rat) / (715 * 2 ^ 481)), ((162210982199959607743092932713419344805988110014313904980884684979617377667719794231950639668849755490432611573269195174724379494470317882014542021 : Rat) / (715 * 2 ^ 481))⟩
def q11EdgeS003G002082F03AtanShifted : QI := ⟨((162210982195899531923611280680253584402705404154806958302563565751958489876318766833485443071694245259732831363096642509644305755905757019038701371 : Rat) / (715 * 2 ^ 481)), ((162210982199959607743092932713419344805988110014313904980884684979617377667719794231950639668849755490432611573269195174724379494470317882014542021 : Rat) / (715 * 2 ^ 481))⟩
def q11EdgeS003G002082F03AtanPositive : QI := ⟨((130653029840461077922160465872769068051359920657185016272565591125503500989910278642881317285819833420431498059664638840456794827496669400428813072541927040037903 : Rat) / (13637542724609375 * 2 ^ 481)), ((130653029840538517723220229860652161024261477169112202966985902022333362278363266307290699238672403656915262113907278768490105456312942483480080575824605858548721 : Rat) / (13637542724609375 * 2 ^ 481))⟩
def q11EdgeS003G002082F03AtanValue : QI := ⟨((1687156127085 : Rat) / 1099511627776), ((1687156127087 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f374b5a91c8b5e79 : q11EdgeS003G002082F03AtanSeries.lo = N3.frac (162210982195899531923611280680253584402705404154806958302563565751958489876318766833485443071694245259732831363096642509644305755905757019038701371) (((715 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G002082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_28fa8407b922cd3a : q11EdgeS003G002082F03AtanSeries.hi = N3.frac (162210982199959607743092932713419344805988110014313904980884684979617377667719794231950639668849755490432611573269195174724379494470317882014542021) (((715 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G002082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082F03AtanSeries_exact : atser q11EdgeS003G002082F03AtanRatio = q11EdgeS003G002082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G002082F03AtanRatio q11EdgeS003G002082F03AtanDown q11EdgeS003G002082F03AtanUp q11EdgeS003G002082F03AtanH0 q11EdgeS003G002082F03AtanP6 q11EdgeS003G002082F03AtanSeries
    q11EdgeS003G002082F03AtanDown_exact q11EdgeS003G002082F03AtanUp_exact q11EdgeS003G002082F03AtanH0_exact q11EdgeS003G002082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082F03AtanDown = N3.frac (4996286547) (137438953472) := rfl
  have hBridge5 : q11EdgeS003G002082F03AtanUp = N3.frac (39970292377) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G002082F03AtanH0 = N3.frac (132211698468747022490575930424571536711197607047727299690633707258968617911615195063580356853409189508761844177619) (((55 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_ab73da3b72805848
  have hBridge7 : q11EdgeS003G002082F03AtanP6 = N3.frac (241973639580269321143296608609482329124173545380022873019058839757533486189970548046407945623476195577133573698792241) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_0240c40ca7855696
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (4996286547 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4996286547 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G002082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (4996286547 : Int) * (132211698468747022490575930424571536711197607047727299690633707258968617911615195063580356853409189508761844177619 : Int) * (((55 * 2 ^ 407 : Nat) : Int) : Int) = (660567530415421248415970955462294767109273228351152294368950453482721150766986234136947346600147584628800340691548088191593 : Int) * 137438953472 * ((55 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G002082F03AtanDown * q11EdgeS003G002082F03AtanH0) = N3.frac (660567530415421248415970955462294767109273228351152294368950453482721150766986234136947346600147584628800340691548088191593) (((55 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (4996286547 : Int) * (241973639580269321143296608609482329124173545380022873019058839757533486189970548046407945623476195577133573698792241 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (1208969640163526335865075504826280937637334577275502283017412955681993298952960135530485150392481643336773375093308703856281827 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G002082F03AtanDown * q11EdgeS003G002082F03AtanP6) = N3.frac (1208969640163526335865075504826280937637334577275502283017412955681993298952960135530485150392481643336773375093308703856281827) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1208969640163526335865075504826280937637334577275502283017412955681993298952960135530485150392481643336773375093308703856281827 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (1208969640163526335865075504826280937637334577275502283017412955681993298952960135530485150392481643336773375093308703856281827 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G002082F03AtanDown * q11EdgeS003G002082F03AtanP6) / (13 : Rat)) = N3.frac (1208969640163526335865075504826280937637334577275502283017412955681993298952960135530485150392481643336773375093308703856281827) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((715 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : ((660567530415421248415970955462294767109273228351152294368950453482721150766986234136947346600147584628800340691548088191593 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (1208969640163526335865075504826280937637334577275502283017412955681993298952960135530485150392481643336773375093308703856281827 : Int) * ((55 * 2 ^ 407 : Nat) : Int)) * (((715 * 2 ^ 481 : Nat) : Int) : Int) = (162210982195899531923611280680253584402705404154806958302563565751958489876318766833485443071694245259732831363096642509644305755905757019038701371 : Int) * ((55 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G002082F03AtanDown * q11EdgeS003G002082F03AtanH0) - ((q11EdgeS003G002082F03AtanDown * q11EdgeS003G002082F03AtanP6) / (13 : Rat))) = N3.frac (162210982195899531923611280680253584402705404154806958302563565751958489876318766833485443071694245259732831363096642509644305755905757019038701371) (((715 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((715 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt37 : ((660567530415421248415970955462294767109273228351152294368950453482721150766986234136947346600147584628800340691548088191593 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (1208969640163526335865075504826280937637334577275502283017412955681993298952960135530485150392481643336773375093308703856281827 : Int) * ((55 * 2 ^ 407 : Nat) : Int)) * (((715 * 2 ^ 481 : Nat) : Int) : Int) = (162210982195899532056597941098241481347863709685697861442670369252263741008234191958504705956519860168086197906269623276689377016169714443229702341 : Int) * ((55 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G002082F03AtanDown * q11EdgeS003G002082F03AtanH0) + ((q11EdgeS003G002082F03AtanDown * q11EdgeS003G002082F03AtanP6) / (13 : Rat))) = N3.frac (162210982195899532056597941098241481347863709685697861442670369252263741008234191958504705956519860168086197906269623276689377016169714443229702341) (((715 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((39970292377 : Int) * 137438953472 - (4996286547 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS003G002082F03AtanUp - q11EdgeS003G002082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((715 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((715 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt47 : ((162210982195899532056597941098241481347863709685697861442670369252263741008234191958504705956519860168086197906269623276689377016169714443229702341 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 481 : Nat) : Int)) * (((715 * 2 ^ 481 : Nat) : Int) : Int) = (162210982199959607743092932713419344805988110014313904980884684979617377667719794231950639668849755490432611573269195174724379494470317882014542021 : Int) * ((715 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G002082F03AtanDown * q11EdgeS003G002082F03AtanH0) + ((q11EdgeS003G002082F03AtanDown * q11EdgeS003G002082F03AtanP6) / (13 : Rat))) + (q11EdgeS003G002082F03AtanUp - q11EdgeS003G002082F03AtanDown)) = N3.frac (162210982199959607743092932713419344805988110014313904980884684979617377667719794231950639668849755490432611573269195174724379494470317882014542021) (((715 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G002082F03AtanSeries.lo = N3.frac (162210982195899531923611280680253584402705404154806958302563565751958489876318766833485443071694245259732831363096642509644305755905757019038701371) (((715 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f374b5a91c8b5e79
  have hBridge52 : q11EdgeS003G002082F03AtanSeries.hi = N3.frac (162210982199959607743092932713419344805988110014313904980884684979617377667719794231950639668849755490432611573269195174724379494470317882014542021) (((715 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_28fa8407b922cd3a
  have hInt53 : (((715 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt54 : (((715 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (162210982195899531923611280680253584402705404154806958302563565751958489876318766833485443071694245259732831363096642509644305755905757019038701371 : Int) * ((715 * 2 ^ 481 : Nat) : Int) = (162210982195899531923611280680253584402705404154806958302563565751958489876318766833485443071694245259732831363096642509644305755905757019038701371 : Int) * ((715 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G002082F03AtanDown * q11EdgeS003G002082F03AtanH0) - ((q11EdgeS003G002082F03AtanDown * q11EdgeS003G002082F03AtanP6) / (13 : Rat))) = q11EdgeS003G002082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((715 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt58 : (((715 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (162210982199959607743092932713419344805988110014313904980884684979617377667719794231950639668849755490432611573269195174724379494470317882014542021 : Int) * ((715 * 2 ^ 481 : Nat) : Int) = (162210982199959607743092932713419344805988110014313904980884684979617377667719794231950639668849755490432611573269195174724379494470317882014542021 : Int) * ((715 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G002082F03AtanDown * q11EdgeS003G002082F03AtanH0) + ((q11EdgeS003G002082F03AtanDown * q11EdgeS003G002082F03AtanP6) / (13 : Rat))) + (q11EdgeS003G002082F03AtanUp - q11EdgeS003G002082F03AtanDown)) = q11EdgeS003G002082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_771228dd40c1d60e : q11EdgeS003G002082F03AtanShifted.lo = N3.frac (162210982195899531923611280680253584402705404154806958302563565751958489876318766833485443071694245259732831363096642509644305755905757019038701371) (((715 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G002082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_38e18239c37d8dbc : q11EdgeS003G002082F03AtanShifted.hi = N3.frac (162210982199959607743092932713419344805988110014313904980884684979617377667719794231950639668849755490432611573269195174724379494470317882014542021) (((715 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G002082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082F03AtanShifted_exact : atanS q11EdgeS003G002082F03AtanReduced = q11EdgeS003G002082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G002082F03AtanReduced q11EdgeS003G002082F03AtanRatio q11EdgeS003G002082F03AtanIndex q11EdgeS003G002082F03AtanSeries q11EdgeS003G002082F03AtanShifted
    q11EdgeS003G002082F03AtanIndex_exact q11EdgeS003G002082F03AtanRatio_exact q11EdgeS003G002082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082F03AtanSeries.lo = N3.frac (162210982195899531923611280680253584402705404154806958302563565751958489876318766833485443071694245259732831363096642509644305755905757019038701371) (((715 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f374b5a91c8b5e79
  have hBridge5 : q11EdgeS003G002082F03AtanSeries.hi = N3.frac (162210982199959607743092932713419344805988110014313904980884684979617377667719794231950639668849755490432611573269195174724379494470317882014542021) (((715 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_28fa8407b922cd3a
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((715 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt8 : (((715 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt9 : ((0 : Int) * ((715 * 2 ^ 481 : Nat) : Int) + (162210982195899531923611280680253584402705404154806958302563565751958489876318766833485443071694245259732831363096642509644305755905757019038701371 : Int) * 1) * (((715 * 2 ^ 481 : Nat) : Int) : Int) = (162210982195899531923611280680253584402705404154806958302563565751958489876318766833485443071694245259732831363096642509644305755905757019038701371 : Int) * 1 * ((715 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G002082F03AtanSeries.lo) = N3.frac (162210982195899531923611280680253584402705404154806958302563565751958489876318766833485443071694245259732831363096642509644305755905757019038701371) (((715 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((715 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt13 : (((715 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt14 : ((0 : Int) * ((715 * 2 ^ 481 : Nat) : Int) + (162210982199959607743092932713419344805988110014313904980884684979617377667719794231950639668849755490432611573269195174724379494470317882014542021 : Int) * 1) * (((715 * 2 ^ 481 : Nat) : Int) : Int) = (162210982199959607743092932713419344805988110014313904980884684979617377667719794231950639668849755490432611573269195174724379494470317882014542021 : Int) * 1 * ((715 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G002082F03AtanSeries.hi) = N3.frac (162210982199959607743092932713419344805988110014313904980884684979617377667719794231950639668849755490432611573269195174724379494470317882014542021) (((715 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G002082F03AtanShifted.lo = N3.frac (162210982195899531923611280680253584402705404154806958302563565751958489876318766833485443071694245259732831363096642509644305755905757019038701371) (((715 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_771228dd40c1d60e
  have hBridge17 : q11EdgeS003G002082F03AtanShifted.hi = N3.frac (162210982199959607743092932713419344805988110014313904980884684979617377667719794231950639668849755490432611573269195174724379494470317882014542021) (((715 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_38e18239c37d8dbc
  have hInt18 : (((715 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt19 : (((715 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt20 : (162210982195899531923611280680253584402705404154806958302563565751958489876318766833485443071694245259732831363096642509644305755905757019038701371 : Int) * ((715 * 2 ^ 481 : Nat) : Int) = (162210982195899531923611280680253584402705404154806958302563565751958489876318766833485443071694245259732831363096642509644305755905757019038701371 : Int) * ((715 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G002082F03AtanSeries.lo) = q11EdgeS003G002082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((715 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt23 : (((715 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt24 : (162210982199959607743092932713419344805988110014313904980884684979617377667719794231950639668849755490432611573269195174724379494470317882014542021 : Int) * ((715 * 2 ^ 481 : Nat) : Int) = (162210982199959607743092932713419344805988110014313904980884684979617377667719794231950639668849755490432611573269195174724379494470317882014542021 : Int) * ((715 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G002082F03AtanSeries.hi) = q11EdgeS003G002082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G002082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_65f1440e3200a11a : q11EdgeS003G002082F03AtanPositive.lo = N3.frac (130653029840461077922160465872769068051359920657185016272565591125503500989910278642881317285819833420431498059664638840456794827496669400428813072541927040037903) (((13637542724609375 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G002082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f07d9ab4f2d575be : q11EdgeS003G002082F03AtanPositive.hi = N3.frac (130653029840538517723220229860652161024261477169112202966985902022333362278363266307290699238672403656915262113907278768490105456312942483480080575824605858548721) (((13637542724609375 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G002082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082F03AtanPositive_exact : atanP q11EdgeS003G002082F03AtanMagnitude = q11EdgeS003G002082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G002082F03AtanMagnitude q11EdgeS003G002082F03AtanReduced q11EdgeS003G002082F03AtanShifted q11EdgeS003G002082F03AtanPositive
    q11EdgeS003G002082F03AtanReduced_exact q11EdgeS003G002082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082F03AtanMagnitude = N3.frac (29680731205497294465909) (1078976769550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1078976769550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1078976769549999999999 rfl
  have hInt7 : (1 : Int) * 1078976769550000000000 < (29680731205497294465909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28601754435947294465908 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G002082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G002082F03AtanShifted.lo = N3.frac (162210982195899531923611280680253584402705404154806958302563565751958489876318766833485443071694245259732831363096642509644305755905757019038701371) (((715 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_771228dd40c1d60e
  have hBridge24 : q11EdgeS003G002082F03AtanShifted.hi = N3.frac (162210982199959607743092932713419344805988110014313904980884684979617377667719794231950639668849755490432611573269195174724379494470317882014542021) (((715 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_38e18239c37d8dbc
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((715 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : (((13637542724609375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((715 * 2 ^ 481 : Nat) : Int) - (162210982199959607743092932713419344805988110014313904980884684979617377667719794231950639668849755490432611573269195174724379494470317882014542021 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 481 : Nat) : Int) : Int) = (130653029840461077922160465872769068051359920657185016272565591125503500989910278642881317285819833420431498059664638840456794827496669400428813072541927040037903 : Int) * 100000000000000000000 * ((715 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G002082F03AtanShifted.hi) = N3.frac (130653029840461077922160465872769068051359920657185016272565591125503500989910278642881317285819833420431498059664638840456794827496669400428813072541927040037903) (((13637542724609375 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((715 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt42 : (((13637542724609375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt43 : ((314159265358979323847 : Int) * ((715 * 2 ^ 481 : Nat) : Int) - (162210982195899531923611280680253584402705404154806958302563565751958489876318766833485443071694245259732831363096642509644305755905757019038701371 : Int) * 200000000000000000000) * (((13637542724609375 * 2 ^ 481 : Nat) : Int) : Int) = (130653029840538517723220229860652161024261477169112202966985902022333362278363266307290699238672403656915262113907278768490105456312942483480080575824605858548721 : Int) * 200000000000000000000 * ((715 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G002082F03AtanShifted.lo) = N3.frac (130653029840538517723220229860652161024261477169112202966985902022333362278363266307290699238672403656915262113907278768490105456312942483480080575824605858548721) (((13637542724609375 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G002082F03AtanPositive.lo = N3.frac (130653029840461077922160465872769068051359920657185016272565591125503500989910278642881317285819833420431498059664638840456794827496669400428813072541927040037903) (((13637542724609375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_65f1440e3200a11a
  have hBridge46 : q11EdgeS003G002082F03AtanPositive.hi = N3.frac (130653029840538517723220229860652161024261477169112202966985902022333362278363266307290699238672403656915262113907278768490105456312942483480080575824605858548721) (((13637542724609375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f07d9ab4f2d575be
  have hInt47 : (((13637542724609375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (130653029840461077922160465872769068051359920657185016272565591125503500989910278642881317285819833420431498059664638840456794827496669400428813072541927040037903 : Int) * ((13637542724609375 * 2 ^ 481 : Nat) : Int) = (130653029840461077922160465872769068051359920657185016272565591125503500989910278642881317285819833420431498059664638840456794827496669400428813072541927040037903 : Int) * ((13637542724609375 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G002082F03AtanShifted.hi) = q11EdgeS003G002082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((13637542724609375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt52 : (((13637542724609375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt53 : (130653029840538517723220229860652161024261477169112202966985902022333362278363266307290699238672403656915262113907278768490105456312942483480080575824605858548721 : Int) * ((13637542724609375 * 2 ^ 481 : Nat) : Int) = (130653029840538517723220229860652161024261477169112202966985902022333362278363266307290699238672403656915262113907278768490105456312942483480080575824605858548721 : Int) * ((13637542724609375 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G002082F03AtanShifted.lo) = q11EdgeS003G002082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G002082F03AtanValue_exact : atanI q11EdgeS003G002082F03AtanArgument = q11EdgeS003G002082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G002082F03AtanArgument q11EdgeS003G002082F03AtanMagnitude q11EdgeS003G002082F03AtanPositive q11EdgeS003G002082F03AtanValue
    q11EdgeS003G002082F03AtanMagnitude_exact q11EdgeS003G002082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082F03AtanArgument = N3.frac (29680731205497294465909) (1078976769550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1078976769550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1078976769549999999999 rfl
  have hInt7 : (0 : Int) * 1078976769550000000000 ≤ (29680731205497294465909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29680731205497294465909 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G002082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G002082F03AtanPositive.lo = N3.frac (130653029840461077922160465872769068051359920657185016272565591125503500989910278642881317285819833420431498059664638840456794827496669400428813072541927040037903) (((13637542724609375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_65f1440e3200a11a
  have hBridge10 : q11EdgeS003G002082F03AtanPositive.hi = N3.frac (130653029840538517723220229860652161024261477169112202966985902022333362278363266307290699238672403656915262113907278768490105456312942483480080575824605858548721) (((13637542724609375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f07d9ab4f2d575be
  have hInt11 : 0 < ((13637542724609375 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt12 : (1687156127085 : Int) * ((13637542724609375 * 2 ^ 481 : Nat) : Int) ≤ (130653029840461077922160465872769068051359920657185016272565591125503500989910278642881317285819833420431498059664638840456794827496669400428813072541927040037903 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 14744456052527704910102863233809262250906865069623951077771422499505075404213925736254176573434460977141934310416280782255162178067172272346169799904252267593728 rfl
  have hInt13 : (130653029840461077922160465872769068051359920657185016272565591125503500989910278642881317285819833420431498059664638840456794827496669400428813072541927040037903 : Int) * 1099511627776 < ((1687156127085 : Int)+1) * ((13637542724609375 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 70401502408315741647432003835515761728671064312908335484739915777630422385402942030546469777059800168612927740662734391475508850477868773567430200095747732406271 rfl
  have hBridge14 : (rdn q11EdgeS003G002082F03AtanPositive.lo) = N3.frac (1687156127085) 1099511627776 := root129_rdn_cert (1687156127085 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((13637542724609375 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt16 : ((1687156127087 : Int)-1) * ((13637542724609375 * 2 ^ 481 : Nat) : Int) < (130653029840538517723220229860652161024261477169112202966985902022333362278363266307290699238672403656915262113907278768490105456312942483480080575824605858548721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14744459309554970528292691189021696504442736857416395404651267613602717359805030596500717484572877707229258398694129448547040732955300620782181006530231712874495 rfl
  have hInt17 : (130653029840538517723220229860652161024261477169112202966985902022333362278363266307290699238672403656915262113907278768490105456312942483480080575824605858548721 : Int) * 1099511627776 ≤ (1687156127087 : Int) * ((13637542724609375 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 70401499151288476029242175880303327475135192525115891157860070663532780429811837170299928865921383438525603652384885725183630295589740425131418993469768287125504 rfl
  have hBridge18 : (rup q11EdgeS003G002082F03AtanPositive.hi) = N3.frac (1687156127087) 1099511627776 := root129_rup_cert (1687156127087 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G002082F03AtanValue.lo = N3.frac (1687156127085) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G002082F03AtanValue.hi = N3.frac (1687156127087) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1687156127085 : Int) * 1099511627776 = (1687156127085 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G002082F03AtanPositive.lo) = q11EdgeS003G002082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1687156127087 : Int) * 1099511627776 = (1687156127087 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G002082F03AtanPositive.hi) = q11EdgeS003G002082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G002082F03 : EV := ⟨⟨((5360953882959 : Rat) / 1099511627776), ((2680476941483 : Rat) / 549755813888)⟩, ⟨((3898603596863 : Rat) / 2199023255552), ((3898603596865 : Rat) / 2199023255552)⟩, ⟨((1687156127085 : Rat) / 1099511627776), ((1687156127087 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G002082F03AtU_exact : edge q11EdgeS003G002082F03U q11EdgeS003G002082Y = q11EdgeS003G002082F03 := by
  refine q11Edge082_exact q11EdgeS003G002082F03U q11EdgeS003G002082Y q11EdgeS003G002082F03LogArgument q11EdgeS003G002082F03AtanArgument q11EdgeS003G002082F03LogValue q11EdgeS003G002082F03AtanValue q11EdgeS003G002082F03
    q11EdgeS003G002082F03LogArgument_exact q11EdgeS003G002082F03AtanArgument_exact q11EdgeS003G002082F03LogValue_exact q11EdgeS003G002082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082F03U = N3.frac (29680731205497294465909) (5044400025523104205000) := rfl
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
  have hInt18 : (0 : Int) * 5044400025523104205000 ≤ (29680731205497294465909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29680731205497294465909 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G002082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1008880005104620841 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008880005104620840 rfl
  have hInt22 : (0 : Int) * 1008880005104620841 ≤ (215795353910000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 215795353910000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G002082F03LogValue.lo = N3.frac (3898603596863) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G002082F03LogValue.hi = N3.frac (3898603596865) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3898603596863 : Int) * (2199023255552 : Int) = (3898603596863 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082F03LogValue.lo) = N3.frac (3898603596863) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3898603596865 : Int) * (2199023255552 : Int) = (3898603596865 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082F03LogValue.hi) = N3.frac (3898603596865) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G002082F03AtanValue.lo = N3.frac (1687156127085) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G002082F03AtanValue.hi = N3.frac (1687156127087) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3898603596863 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1699580341311 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082F03LogValue.lo) - (1 : Rat)) = N3.frac (1699580341311) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11092752966432408500672040796160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (29680731205497294465909 : Int) * (1699580341311 : Int) * (11092752966432408500672040796160000 : Int) = (50444787272599140207856689673866699 : Int) * 5044400025523104205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G002082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082F03LogValue.lo) - (1 : Rat))) = N3.frac (50444787272599140207856689673866699) (11092752966432408500672040796160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1008880005104620841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8666213255025319141150031872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (215795353910000000 : Int) * (1687156127085 : Int) * (8666213255025319141150031872 : Int) = (2844378543326035247283984375 : Int) * 1008880005104620841 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G002082Y * q11EdgeS003G002082F03AtanValue.lo) = N3.frac (2844378543326035247283984375) (8666213255025319141150031872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11092752966432408500672040796160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8666213255025319141150031872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11092752966432408500672040796160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((50444787272599140207856689673866699 : Int) * 8666213255025319141150031872 + (2844378543326035247283984375 : Int) * 11092752966432408500672040796160000) * (11092752966432408500672040796160000 : Int) = (54085591808056465324380189673866699 : Int) * 11092752966432408500672040796160000 * 8666213255025319141150031872 := rfl
  have hBridge57 : ((q11EdgeS003G002082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082F03AtanValue.lo)) = N3.frac (54085591808056465324380189673866699) (11092752966432408500672040796160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3898603596865 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1699580341313 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082F03LogValue.hi) - (1 : Rat)) = N3.frac (1699580341313) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11092752966432408500672040796160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (29680731205497294465909 : Int) * (1699580341313 : Int) * (11092752966432408500672040796160000 : Int) = (50444787272658501670267684262798517 : Int) * 5044400025523104205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G002082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082F03LogValue.hi) - (1 : Rat))) = N3.frac (50444787272658501670267684262798517) (11092752966432408500672040796160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1008880005104620841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8666213255025319141150031872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (215795353910000000 : Int) * (1687156127087 : Int) * (8666213255025319141150031872 : Int) = (2844378543329407049688828125 : Int) * 1008880005104620841 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G002082Y * q11EdgeS003G002082F03AtanValue.hi) = N3.frac (2844378543329407049688828125) (8666213255025319141150031872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11092752966432408500672040796160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8666213255025319141150031872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11092752966432408500672040796160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((50444787272658501670267684262798517 : Int) * 8666213255025319141150031872 + (2844378543329407049688828125 : Int) * 11092752966432408500672040796160000) * (11092752966432408500672040796160000 : Int) = (54085591808120142693869384262798517 : Int) * 11092752966432408500672040796160000 * 8666213255025319141150031872 := rfl
  have hBridge77 : ((q11EdgeS003G002082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082F03AtanValue.hi)) = N3.frac (54085591808120142693869384262798517) (11092752966432408500672040796160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11092752966432408500672040796160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5360953882959 : Int) * 11092752966432408500672040796160000 ≤ (54085591808056465324380189673866699 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3669002633905739419990968892391424 rfl
  have hInt80 : (54085591808056465324380189673866699 : Int) * 1099511627776 < ((5360953882959 : Int)+1) * 11092752966432408500672040796160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7423750332526669080681071903768575 rfl
  have hBridge81 : (rdn ((q11EdgeS003G002082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082F03AtanValue.lo))) = N3.frac (5360953882959) 1099511627776 := root129_rdn_cert (5360953882959 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11092752966432408500672040796160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5360953882966 : Int)-1) * 11092752966432408500672040796160000 < (54085591808120142693869384262798517 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7126493014869428535593126374408191 rfl
  have hInt84 : (54085591808120142693869384262798517 : Int) * 1099511627776 ≤ (5360953882966 : Int) * 11092752966432408500672040796160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3966259951562979965078914421751808 rfl
  have hBridge85 : (rup ((q11EdgeS003G002082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082F03AtanValue.hi))) = N3.frac (5360953882966) 1099511627776 := root129_rup_cert (5360953882966 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G002082F03.g.lo = N3.frac (5360953882959) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5360953882959 : Int) * 1099511627776 = (5360953882959 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G002082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082F03AtanValue.lo))) = q11EdgeS003G002082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G002082F03.g.hi = N3.frac (2680476941483) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5360953882966 : Int) * 549755813888 = (2680476941483 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G002082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082F03AtanValue.hi))) = q11EdgeS003G002082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G002082F03.l.lo = N3.frac (3898603596863) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3898603596863 : Int) * 2199023255552 = (3898603596863 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082F03LogValue.lo) = q11EdgeS003G002082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G002082F03.l.hi = N3.frac (3898603596865) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3898603596865 : Int) * 2199023255552 = (3898603596865 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082F03LogValue.hi) = q11EdgeS003G002082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G002082F03.a.lo = N3.frac (1687156127085) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1687156127085 : Int) * 1099511627776 = (1687156127085 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G002082F03AtanValue.lo = q11EdgeS003G002082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G002082F03.a.hi = N3.frac (1687156127087) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1687156127087 : Int) * 1099511627776 = (1687156127087 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G002082F03AtanValue.hi = q11EdgeS003G002082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G002082F03_exact : edge (q11EdgeS003G002082X + frequencyEdge 3) q11EdgeS003G002082Y = q11EdgeS003G002082F03 := by
  rw [q11EdgeS003G002082F03U_exact]
  exact q11EdgeS003G002082F03AtU_exact

end Li2Lean.P0.Q11Data
end
