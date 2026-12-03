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
def q11EdgeS003G002082P00U : Rat := ((10764231109785653697159 : Rat) / 5044400025523104205000)
def q11EdgeS003G002082P00LogArgument : Rat := ((117032862254105839624539297170521605684671281 : Rat) / 25445971617497494354832848259288682025000000)
def q11EdgeS003G002082P00AtanArgument : Rat := ((10764231109785653697159 : Rat) / 1078976769550000000000)
theorem q11EdgeS003G002082P00U_exact : q11EdgeS003G002082X - pinnedEdge 0 = q11EdgeS003G002082P00U := by
  have hBridge1 : q11EdgeS003G002082X = N3.frac (12025331116166429748409) (5044400025523104205000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12025331116166429748409 : Int) * 32 - (8 : Int) * 5044400025523104205000) * (5044400025523104205000 : Int) = (10764231109785653697159 : Int) * 5044400025523104205000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G002082X - pinnedEdge 0) = N3.frac (10764231109785653697159) (5044400025523104205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G002082P00U = N3.frac (10764231109785653697159) (5044400025523104205000) := rfl
  have hInt9 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10764231109785653697159 : Int) * 5044400025523104205000 = (10764231109785653697159 : Int) * 5044400025523104205000 := rfl
  have hBridge12 : (q11EdgeS003G002082X - pinnedEdge 0) = q11EdgeS003G002082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G002082P00LogArgument_exact : q11EdgeS003G002082P00U ^ 2 + q11EdgeS003G002082Y ^ 2 = q11EdgeS003G002082P00LogArgument := by
  have hBridge1 : q11EdgeS003G002082P00U = N3.frac (10764231109785653697159) (5044400025523104205000) := rfl
  have hInt2 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25445971617497494354832848259288682025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10764231109785653697159 : Int) * (10764231109785653697159 : Int) * (25445971617497494354832848259288682025000000 : Int) = (115868671384877285817336797170521605684671281 : Int) * 5044400025523104205000 * 5044400025523104205000 := rfl
  have hBridge6 : (q11EdgeS003G002082P00U * q11EdgeS003G002082P00U) = N3.frac (115868671384877285817336797170521605684671281) (25445971617497494354832848259288682025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P00U ^ 2) = (q11EdgeS003G002082P00U * q11EdgeS003G002082P00U) := pow_two q11EdgeS003G002082P00U
  have hBridge8 : (q11EdgeS003G002082P00U ^ 2) = N3.frac (115868671384877285817336797170521605684671281) (25445971617497494354832848259288682025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((115868671384877285817336797170521605684671281 : Int) * 1017838864699899774193313930371547281 + (46567634769142152288100000000000000 : Int) * 25445971617497494354832848259288682025000000) * (25445971617497494354832848259288682025000000 : Int) = (117032862254105839624539297170521605684671281 : Int) * 25445971617497494354832848259288682025000000 * 1017838864699899774193313930371547281 := rfl
  have hBridge21 : ((q11EdgeS003G002082P00U ^ 2) + (q11EdgeS003G002082Y ^ 2)) = N3.frac (117032862254105839624539297170521605684671281) (25445971617497494354832848259288682025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G002082P00LogArgument = N3.frac (117032862254105839624539297170521605684671281) (25445971617497494354832848259288682025000000) := rfl
  have hInt23 : (25445971617497494354832848259288682025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25445971617497494354832848259288682025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (117032862254105839624539297170521605684671281 : Int) * 25445971617497494354832848259288682025000000 = (117032862254105839624539297170521605684671281 : Int) * 25445971617497494354832848259288682025000000 := rfl
  have hBridge26 : ((q11EdgeS003G002082P00U ^ 2) + (q11EdgeS003G002082Y ^ 2)) = q11EdgeS003G002082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G002082P00AtanArgument_exact : q11EdgeS003G002082P00U / q11EdgeS003G002082Y = q11EdgeS003G002082P00AtanArgument := by
  have hBridge1 : q11EdgeS003G002082P00U = N3.frac (10764231109785653697159) (5044400025523104205000) := rfl
  have hBridge2 : q11EdgeS003G002082Y = N3.frac (215795353910000000) (1008880005104620841) := rfl
  have hInt3 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1008880005104620841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1078976769550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (215795353910000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10764231109785653697159 : Int) * 1008880005104620841 * (1078976769550000000000 : Int) = (10764231109785653697159 : Int) * 5044400025523104205000 * (215795353910000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G002082P00U / q11EdgeS003G002082Y) = N3.frac (10764231109785653697159) (1078976769550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G002082P00AtanArgument = N3.frac (10764231109785653697159) (1078976769550000000000) := rfl
  have hInt10 : (1078976769550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1078976769550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10764231109785653697159 : Int) * 1078976769550000000000 = (10764231109785653697159 : Int) * 1078976769550000000000 := rfl
  have hBridge13 : (q11EdgeS003G002082P00U / q11EdgeS003G002082Y) = q11EdgeS003G002082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G002082P00LogK : Int := 2
def q11EdgeS003G002082P00LogDown : Rat := ((1264237369421 : Rat) / 1099511627776)
def q11EdgeS003G002082P00LogUp : Rat := ((632118684711 : Rat) / 549755813888)
def q11EdgeS003G002082P00LogY : Rat := ((164725741645 : Rat) / 2363748997197)
theorem q11EdgeS003G002082P00LogK_exact : logRed q11EdgeS003G002082P00LogArgument = q11EdgeS003G002082P00LogK := by
  have hBridge1 : q11EdgeS003G002082P00LogArgument = N3.frac (117032862254105839624539297170521605684671281) (25445971617497494354832848259288682025000000) := rfl
  have hInt2 : (25445971617497494354832848259288682025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-4432894612552765173542438267595910847224879 : Int) * 117032862254105839624539297170521605684671281 + (20388073694977928741366002423305822562865288 : Int) * 25445971617497494354832848259288682025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G002082P00LogArgument.num = (117032862254105839624539297170521605684671281 : Int) ∧ q11EdgeS003G002082P00LogArgument.den = (25445971617497494354832848259288682025000000 : Nat) := N3.canonical hInt2 (-4432894612552765173542438267595910847224879) (20388073694977928741366002423305822562865288) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 117032862254105839624539297170521605684671281 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (117032862254105839624539297170521605684671281 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 117032862254105839624539297170521605684671281 = 146 := N3.log2 hInt5 hInt6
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
  have hInt21 : (117032862254105839624539297170521605684671281 : Int) * 1 * (101783886469989977419331393037154728100000000 : Int) = (117032862254105839624539297170521605684671281 : Int) * 25445971617497494354832848259288682025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G002082P00LogArgument / pow2z (2 : Int)) = N3.frac (117032862254105839624539297170521605684671281) (101783886469989977419331393037154728100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (117032862254105839624539297170521605684671281 : Int) * 3 ≤ (4 : Int) * 101783886469989977419331393037154728100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56036959117642390803707680637054095345986157 rfl
  have hBridge42 : (q11EdgeS003G002082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (101783886469989977419331393037154728100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101783886469989977419331393037154728099999999 rfl
  have hInt45 : (2 : Int) * 101783886469989977419331393037154728100000000 ≤ (117032862254105839624539297170521605684671281 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 147530813822337564034955105437255360854013843 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G002082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G002082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G002082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 117032862254105839624539297170521605684671281 : Int) - (Nat.log2 25445971617497494354832848259288682025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G002082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G002082P00LogDown_exact : rdn (q11EdgeS003G002082P00LogArgument / pow2z q11EdgeS003G002082P00LogK) = q11EdgeS003G002082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G002082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G002082P00LogK]
  have hBridge8 : pow2z q11EdgeS003G002082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082P00LogArgument = N3.frac (117032862254105839624539297170521605684671281) (25445971617497494354832848259288682025000000) := rfl
  have hInt10 : (25445971617497494354832848259288682025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101783886469989977419331393037154728100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (117032862254105839624539297170521605684671281 : Int) * 1 * (101783886469989977419331393037154728100000000 : Int) = (117032862254105839624539297170521605684671281 : Int) * 25445971617497494354832848259288682025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082P00LogArgument / pow2z q11EdgeS003G002082P00LogK) = N3.frac (117032862254105839624539297170521605684671281) (101783886469989977419331393037154728100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101783886469989977419331393037154728100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1264237369421 : Int) * 101783886469989977419331393037154728100000000 ≤ (117032862254105839624539297170521605684671281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30457552113692740103272541633625713689101056 rfl
  have hInt18 : (117032862254105839624539297170521605684671281 : Int) * 1099511627776 < ((1264237369421 : Int)+1) * 101783886469989977419331393037154728100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71326334356297237316058851403529014410898943 rfl
  have hBridge19 : (rdn (q11EdgeS003G002082P00LogArgument / pow2z q11EdgeS003G002082P00LogK)) = N3.frac (1264237369421) 1099511627776 := root129_rdn_cert (1264237369421 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G002082P00LogDown = N3.frac (1264237369421) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1264237369421 : Int) * 1099511627776 = (1264237369421 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G002082P00LogArgument / pow2z q11EdgeS003G002082P00LogK)) = q11EdgeS003G002082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G002082P00LogUp_exact : rup (q11EdgeS003G002082P00LogArgument / pow2z q11EdgeS003G002082P00LogK) = q11EdgeS003G002082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G002082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G002082P00LogK]
  have hBridge8 : pow2z q11EdgeS003G002082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082P00LogArgument = N3.frac (117032862254105839624539297170521605684671281) (25445971617497494354832848259288682025000000) := rfl
  have hInt10 : (25445971617497494354832848259288682025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101783886469989977419331393037154728100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (117032862254105839624539297170521605684671281 : Int) * 1 * (101783886469989977419331393037154728100000000 : Int) = (117032862254105839624539297170521605684671281 : Int) * 25445971617497494354832848259288682025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082P00LogArgument / pow2z q11EdgeS003G002082P00LogK) = N3.frac (117032862254105839624539297170521605684671281) (101783886469989977419331393037154728100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101783886469989977419331393037154728100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1264237369422 : Int)-1) * 101783886469989977419331393037154728100000000 < (117032862254105839624539297170521605684671281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30457552113692740103272541633625713689101055 rfl
  have hInt18 : (117032862254105839624539297170521605684671281 : Int) * 1099511627776 ≤ (1264237369422 : Int) * 101783886469989977419331393037154728100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 71326334356297237316058851403529014410898944 rfl
  have hBridge19 : (rup (q11EdgeS003G002082P00LogArgument / pow2z q11EdgeS003G002082P00LogK)) = N3.frac (1264237369422) 1099511627776 := root129_rup_cert (1264237369422 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G002082P00LogUp = N3.frac (632118684711) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1264237369422 : Int) * 549755813888 = (632118684711 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G002082P00LogArgument / pow2z q11EdgeS003G002082P00LogK)) = q11EdgeS003G002082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G002082P00LogY_exact : logCoordinate q11EdgeS003G002082P00LogDown = q11EdgeS003G002082P00LogY := by
  have hBridge1 : q11EdgeS003G002082P00LogDown = N3.frac (1264237369421) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1264237369421 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (164725741645 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G002082P00LogDown - (1 : Rat)) = N3.frac (164725741645) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1264237369421 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2363748997197 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G002082P00LogDown + (1 : Rat)) = N3.frac (2363748997197) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2363748997197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2363748997197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (164725741645 : Int) * 1099511627776 * (2363748997197 : Int) = (164725741645 : Int) * 1099511627776 * (2363748997197 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G002082P00LogDown - (1 : Rat)) / (q11EdgeS003G002082P00LogDown + (1 : Rat))) = N3.frac (164725741645) (2363748997197) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G002082P00LogDown = ((q11EdgeS003G002082P00LogDown - (1 : Rat)) / (q11EdgeS003G002082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G002082P00LogDown = N3.frac (164725741645) (2363748997197) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G002082P00LogY = N3.frac (164725741645) (2363748997197) := rfl
  have hInt23 : (2363748997197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2363748997197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (164725741645 : Int) * 2363748997197 = (164725741645 : Int) * 2363748997197 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G002082P00LogDown = q11EdgeS003G002082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G002082P00LogH0 : Rat := ((6666045612554210994370804396730008781785202122397349237877538299577202689617989136190322547882628390488447361051136399844996 : Rat) / 6655240463557727803069339380091822745229876734264225356472866409340681987633947769913072775511936685446838400607380366868171)
def q11EdgeS003G002082P00LogH1 : Rat := ((398206015876212726115329924218506156627703445474389580717728439096872607281355564169286432063438353 : Rat) / 1191135138634753804136838552827786319618628921722293398130105999954438721430091856181244489500203219)
def q11EdgeS003G002082P00LogH2 : Rat := ((213928148910846707421403755656440433482592357388457772621652866086817107616 : Rat) / 1065929117256851928429687948818683943191235006984377450885932162996246952455)
def q11EdgeS003G002082P00LogH3 : Rat := ((5471437067600920024602291248249884676435943724057 : Rat) / 38155364447337461362951025754797810075872945809699)
def q11EdgeS003G002082P00LogH4 : Rat := ((761785353936944590594804 : Rat) / 6828933615472006028047211)
def q11EdgeS003G002082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G002082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G002082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G002082P00LogP1 : Rat := ((27134569960495287306025 : Rat) / 5587309321749823113856809)
def q11EdgeS003G002082P00LogP2 : Rat := ((736284886941013217711515893533509502001300625 : Rat) / 31218025456912468387869021072107299152986955662481)
def q11EdgeS003G002082P00LogP3 : Rat := ((19978773775556286107397775250421178708906234459364188532602398765625 : Rat) / 174424764642030315561221664352148281613111182961079946508607081217567683129)
def q11EdgeS003G002082P00LogP4 : Rat := ((542115434737740616339939197022797171069338219367119607396235041442342045592079191625390625 : Rat) / 974565113428434930657413361404552443324332754136421871197359454508177135715529700511927309591075361)
def q11EdgeS003G002082P00LogP5 : Rat := ((14710069190555539899635426536023545133776768835687857505730784323431966460771464269147296655289224463644541015625 : Rat) / 5445196742910868202511277674620582246097171873488911655295981607642376171700502720837968634509766379001958691406038481983049)
def q11EdgeS003G002082P00LogP6 : Rat := ((399151401574855579213060465566201174928362192279998208282120082971653437396639813733541243018879975327215967812376045897826523681640625 : Rat) / 30423998520427668957426158812263223039382735667238728850152546694332989990626161069567793221404291600792993796721586326582351587682969640120951230641)
theorem q11EdgeS003G002082P00LogH6_exact : hsum (q11EdgeS003G002082P00LogY ^ 2) 6 0 = q11EdgeS003G002082P00LogH6 := by
  have hBridge1 : q11EdgeS003G002082P00LogY = N3.frac (164725741645) (2363748997197) := rfl
  have hInt2 : (2363748997197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2363748997197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5587309321749823113856809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (164725741645 : Int) * (164725741645 : Int) * (5587309321749823113856809 : Int) = (27134569960495287306025 : Int) * 2363748997197 * 2363748997197 := rfl
  have hBridge6 : (q11EdgeS003G002082P00LogY * q11EdgeS003G002082P00LogY) = N3.frac (27134569960495287306025) (5587309321749823113856809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P00LogY ^ 2) = (q11EdgeS003G002082P00LogY * q11EdgeS003G002082P00LogY) := pow_two q11EdgeS003G002082P00LogY
  have hBridge8 : (q11EdgeS003G002082P00LogY ^ 2) = N3.frac (27134569960495287306025) (5587309321749823113856809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G002082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G002082P00LogH5_exact : hsum (q11EdgeS003G002082P00LogY ^ 2) 5 1 = q11EdgeS003G002082P00LogH5 := by
  have hBridge1 : q11EdgeS003G002082P00LogY = N3.frac (164725741645) (2363748997197) := rfl
  have hInt2 : (2363748997197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2363748997197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5587309321749823113856809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (164725741645 : Int) * (164725741645 : Int) * (5587309321749823113856809 : Int) = (27134569960495287306025 : Int) * 2363748997197 * 2363748997197 := rfl
  have hBridge6 : (q11EdgeS003G002082P00LogY * q11EdgeS003G002082P00LogY) = N3.frac (27134569960495287306025) (5587309321749823113856809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P00LogY ^ 2) = (q11EdgeS003G002082P00LogY * q11EdgeS003G002082P00LogY) := pow_two q11EdgeS003G002082P00LogY
  have hBridge8 : (q11EdgeS003G002082P00LogY ^ 2) = N3.frac (27134569960495287306025) (5587309321749823113856809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5587309321749823113856809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27134569960495287306025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5587309321749823113856809 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G002082P00LogY ^ 2) * q11EdgeS003G002082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G002082P00LogY ^ 2) * q11EdgeS003G002082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G002082P00LogY ^ 2) * q11EdgeS003G002082P00LogH6)) = q11EdgeS003G002082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082P00LogY ^ 2) 5 0 q11EdgeS003G002082P00LogH6 q11EdgeS003G002082P00LogH5 q11EdgeS003G002082P00LogH6_exact hBridge32
theorem q11EdgeS003G002082P00LogH4_exact : hsum (q11EdgeS003G002082P00LogY ^ 2) 4 2 = q11EdgeS003G002082P00LogH4 := by
  have hBridge1 : q11EdgeS003G002082P00LogY = N3.frac (164725741645) (2363748997197) := rfl
  have hInt2 : (2363748997197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2363748997197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5587309321749823113856809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (164725741645 : Int) * (164725741645 : Int) * (5587309321749823113856809 : Int) = (27134569960495287306025 : Int) * 2363748997197 * 2363748997197 := rfl
  have hBridge6 : (q11EdgeS003G002082P00LogY * q11EdgeS003G002082P00LogY) = N3.frac (27134569960495287306025) (5587309321749823113856809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P00LogY ^ 2) = (q11EdgeS003G002082P00LogY * q11EdgeS003G002082P00LogY) := pow_two q11EdgeS003G002082P00LogY
  have hBridge8 : (q11EdgeS003G002082P00LogY ^ 2) = N3.frac (27134569960495287306025) (5587309321749823113856809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082P00LogH4 = N3.frac (761785353936944590594804) (6828933615472006028047211) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5587309321749823113856809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61460402539248054252424899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27134569960495287306025 : Int) * (1 : Int) * (61460402539248054252424899 : Int) = (27134569960495287306025 : Int) * 5587309321749823113856809 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G002082P00LogY ^ 2) * q11EdgeS003G002082P00LogH5) = N3.frac (27134569960495287306025) (61460402539248054252424899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61460402539248054252424899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6828933615472006028047211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 61460402539248054252424899 + (27134569960495287306025 : Int) * 9) * (6828933615472006028047211 : Int) = (761785353936944590594804 : Int) * 9 * 61460402539248054252424899 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G002082P00LogY ^ 2) * q11EdgeS003G002082P00LogH5)) = N3.frac (761785353936944590594804) (6828933615472006028047211) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6828933615472006028047211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6828933615472006028047211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (761785353936944590594804 : Int) * 6828933615472006028047211 = (761785353936944590594804 : Int) * 6828933615472006028047211 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G002082P00LogY ^ 2) * q11EdgeS003G002082P00LogH5)) = q11EdgeS003G002082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082P00LogY ^ 2) 4 1 q11EdgeS003G002082P00LogH5 q11EdgeS003G002082P00LogH4 q11EdgeS003G002082P00LogH5_exact hBridge32
theorem q11EdgeS003G002082P00LogH3_exact : hsum (q11EdgeS003G002082P00LogY ^ 2) 3 3 = q11EdgeS003G002082P00LogH3 := by
  have hBridge1 : q11EdgeS003G002082P00LogY = N3.frac (164725741645) (2363748997197) := rfl
  have hInt2 : (2363748997197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2363748997197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5587309321749823113856809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (164725741645 : Int) * (164725741645 : Int) * (5587309321749823113856809 : Int) = (27134569960495287306025 : Int) * 2363748997197 * 2363748997197 := rfl
  have hBridge6 : (q11EdgeS003G002082P00LogY * q11EdgeS003G002082P00LogY) = N3.frac (27134569960495287306025) (5587309321749823113856809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P00LogY ^ 2) = (q11EdgeS003G002082P00LogY * q11EdgeS003G002082P00LogY) := pow_two q11EdgeS003G002082P00LogY
  have hBridge8 : (q11EdgeS003G002082P00LogY ^ 2) = N3.frac (27134569960495287306025) (5587309321749823113856809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082P00LogH3 = N3.frac (5471437067600920024602291248249884676435943724057) (38155364447337461362951025754797810075872945809699) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082P00LogH4 = N3.frac (761785353936944590594804) (6828933615472006028047211) := rfl
  have hInt19 : (5587309321749823113856809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6828933615472006028047211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38155364447337461362951025754797810075872945809699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27134569960495287306025 : Int) * (761785353936944590594804 : Int) * (38155364447337461362951025754797810075872945809699 : Int) = (20670717981282687037858997564483237025522894100 : Int) * 5587309321749823113856809 * 6828933615472006028047211 := rfl
  have hBridge23 : ((q11EdgeS003G002082P00LogY ^ 2) * q11EdgeS003G002082P00LogH4) = N3.frac (20670717981282687037858997564483237025522894100) (38155364447337461362951025754797810075872945809699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38155364447337461362951025754797810075872945809699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (38155364447337461362951025754797810075872945809699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 38155364447337461362951025754797810075872945809699 + (20670717981282687037858997564483237025522894100 : Int) * 7) * (38155364447337461362951025754797810075872945809699 : Int) = (5471437067600920024602291248249884676435943724057 : Int) * 7 * 38155364447337461362951025754797810075872945809699 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G002082P00LogY ^ 2) * q11EdgeS003G002082P00LogH4)) = N3.frac (5471437067600920024602291248249884676435943724057) (38155364447337461362951025754797810075872945809699) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (38155364447337461362951025754797810075872945809699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (38155364447337461362951025754797810075872945809699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5471437067600920024602291248249884676435943724057 : Int) * 38155364447337461362951025754797810075872945809699 = (5471437067600920024602291248249884676435943724057 : Int) * 38155364447337461362951025754797810075872945809699 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G002082P00LogY ^ 2) * q11EdgeS003G002082P00LogH4)) = q11EdgeS003G002082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082P00LogY ^ 2) 3 2 q11EdgeS003G002082P00LogH4 q11EdgeS003G002082P00LogH3 q11EdgeS003G002082P00LogH4_exact hBridge32
theorem q11EdgeS003G002082P00LogH2_exact : hsum (q11EdgeS003G002082P00LogY ^ 2) 2 4 = q11EdgeS003G002082P00LogH2 := by
  have hBridge1 : q11EdgeS003G002082P00LogY = N3.frac (164725741645) (2363748997197) := rfl
  have hInt2 : (2363748997197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2363748997197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5587309321749823113856809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (164725741645 : Int) * (164725741645 : Int) * (5587309321749823113856809 : Int) = (27134569960495287306025 : Int) * 2363748997197 * 2363748997197 := rfl
  have hBridge6 : (q11EdgeS003G002082P00LogY * q11EdgeS003G002082P00LogY) = N3.frac (27134569960495287306025) (5587309321749823113856809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P00LogY ^ 2) = (q11EdgeS003G002082P00LogY * q11EdgeS003G002082P00LogY) := pow_two q11EdgeS003G002082P00LogY
  have hBridge8 : (q11EdgeS003G002082P00LogY ^ 2) = N3.frac (27134569960495287306025) (5587309321749823113856809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082P00LogH2 = N3.frac (213928148910846707421403755656440433482592357388457772621652866086817107616) (1065929117256851928429687948818683943191235006984377450885932162996246952455) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082P00LogH3 = N3.frac (5471437067600920024602291248249884676435943724057) (38155364447337461362951025754797810075872945809699) := rfl
  have hInt19 : (5587309321749823113856809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (38155364447337461362951025754797810075872945809699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (213185823451370385685937589763736788638247001396875490177186432599249390491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27134569960495287306025 : Int) * (5471437067600920024602291248249884676435943724057 : Int) * (213185823451370385685937589763736788638247001396875490177186432599249390491 : Int) = (148465091895264347093233178540728968869071198316456488893286697513543425 : Int) * 5587309321749823113856809 * 38155364447337461362951025754797810075872945809699 := rfl
  have hBridge23 : ((q11EdgeS003G002082P00LogY ^ 2) * q11EdgeS003G002082P00LogH3) = N3.frac (148465091895264347093233178540728968869071198316456488893286697513543425) (213185823451370385685937589763736788638247001396875490177186432599249390491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (213185823451370385685937589763736788638247001396875490177186432599249390491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1065929117256851928429687948818683943191235006984377450885932162996246952455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 213185823451370385685937589763736788638247001396875490177186432599249390491 + (148465091895264347093233178540728968869071198316456488893286697513543425 : Int) * 5) * (1065929117256851928429687948818683943191235006984377450885932162996246952455 : Int) = (213928148910846707421403755656440433482592357388457772621652866086817107616 : Int) * 5 * 213185823451370385685937589763736788638247001396875490177186432599249390491 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G002082P00LogY ^ 2) * q11EdgeS003G002082P00LogH3)) = N3.frac (213928148910846707421403755656440433482592357388457772621652866086817107616) (1065929117256851928429687948818683943191235006984377450885932162996246952455) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1065929117256851928429687948818683943191235006984377450885932162996246952455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1065929117256851928429687948818683943191235006984377450885932162996246952455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (213928148910846707421403755656440433482592357388457772621652866086817107616 : Int) * 1065929117256851928429687948818683943191235006984377450885932162996246952455 = (213928148910846707421403755656440433482592357388457772621652866086817107616 : Int) * 1065929117256851928429687948818683943191235006984377450885932162996246952455 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G002082P00LogY ^ 2) * q11EdgeS003G002082P00LogH3)) = q11EdgeS003G002082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082P00LogY ^ 2) 2 3 q11EdgeS003G002082P00LogH3 q11EdgeS003G002082P00LogH2 q11EdgeS003G002082P00LogH3_exact hBridge32
theorem q11EdgeS003G002082P00LogH1_exact : hsum (q11EdgeS003G002082P00LogY ^ 2) 1 5 = q11EdgeS003G002082P00LogH1 := by
  have hBridge1 : q11EdgeS003G002082P00LogY = N3.frac (164725741645) (2363748997197) := rfl
  have hInt2 : (2363748997197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2363748997197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5587309321749823113856809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (164725741645 : Int) * (164725741645 : Int) * (5587309321749823113856809 : Int) = (27134569960495287306025 : Int) * 2363748997197 * 2363748997197 := rfl
  have hBridge6 : (q11EdgeS003G002082P00LogY * q11EdgeS003G002082P00LogY) = N3.frac (27134569960495287306025) (5587309321749823113856809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P00LogY ^ 2) = (q11EdgeS003G002082P00LogY * q11EdgeS003G002082P00LogY) := pow_two q11EdgeS003G002082P00LogY
  have hBridge8 : (q11EdgeS003G002082P00LogY ^ 2) = N3.frac (27134569960495287306025) (5587309321749823113856809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082P00LogH1 = N3.frac (398206015876212726115329924218506156627703445474389580717728439096872607281355564169286432063438353) (1191135138634753804136838552827786319618628921722293398130105999954438721430091856181244489500203219) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082P00LogH2 = N3.frac (213928148910846707421403755656440433482592357388457772621652866086817107616) (1065929117256851928429687948818683943191235006984377450885932162996246952455) := rfl
  have hInt19 : (5587309321749823113856809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1065929117256851928429687948818683943191235006984377450885932162996246952455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1191135138634753804136838552827786319618628921722293398130105999954438721430091856181244489500203219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27134569960495287306025 : Int) * (213928148910846707421403755656440433482592357388457772621652866086817107616 : Int) * (1191135138634753804136838552827786319618628921722293398130105999954438721430091856181244489500203219 : Int) = (1160969664628124736383739942577383421493804900291781341026439112059700137991612108871602230037280 : Int) * 5587309321749823113856809 * 1065929117256851928429687948818683943191235006984377450885932162996246952455 := rfl
  have hBridge23 : ((q11EdgeS003G002082P00LogY ^ 2) * q11EdgeS003G002082P00LogH2) = N3.frac (1160969664628124736383739942577383421493804900291781341026439112059700137991612108871602230037280) (1191135138634753804136838552827786319618628921722293398130105999954438721430091856181244489500203219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1191135138634753804136838552827786319618628921722293398130105999954438721430091856181244489500203219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1191135138634753804136838552827786319618628921722293398130105999954438721430091856181244489500203219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1191135138634753804136838552827786319618628921722293398130105999954438721430091856181244489500203219 + (1160969664628124736383739942577383421493804900291781341026439112059700137991612108871602230037280 : Int) * 3) * (1191135138634753804136838552827786319618628921722293398130105999954438721430091856181244489500203219 : Int) = (398206015876212726115329924218506156627703445474389580717728439096872607281355564169286432063438353 : Int) * 3 * 1191135138634753804136838552827786319618628921722293398130105999954438721430091856181244489500203219 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G002082P00LogY ^ 2) * q11EdgeS003G002082P00LogH2)) = N3.frac (398206015876212726115329924218506156627703445474389580717728439096872607281355564169286432063438353) (1191135138634753804136838552827786319618628921722293398130105999954438721430091856181244489500203219) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1191135138634753804136838552827786319618628921722293398130105999954438721430091856181244489500203219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1191135138634753804136838552827786319618628921722293398130105999954438721430091856181244489500203219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (398206015876212726115329924218506156627703445474389580717728439096872607281355564169286432063438353 : Int) * 1191135138634753804136838552827786319618628921722293398130105999954438721430091856181244489500203219 = (398206015876212726115329924218506156627703445474389580717728439096872607281355564169286432063438353 : Int) * 1191135138634753804136838552827786319618628921722293398130105999954438721430091856181244489500203219 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G002082P00LogY ^ 2) * q11EdgeS003G002082P00LogH2)) = q11EdgeS003G002082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082P00LogY ^ 2) 1 4 q11EdgeS003G002082P00LogH2 q11EdgeS003G002082P00LogH1 q11EdgeS003G002082P00LogH2_exact hBridge32
theorem q11EdgeS003G002082P00LogH0_exact : hsum (q11EdgeS003G002082P00LogY ^ 2) 0 6 = q11EdgeS003G002082P00LogH0 := by
  have hBridge1 : q11EdgeS003G002082P00LogY = N3.frac (164725741645) (2363748997197) := rfl
  have hInt2 : (2363748997197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2363748997197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5587309321749823113856809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (164725741645 : Int) * (164725741645 : Int) * (5587309321749823113856809 : Int) = (27134569960495287306025 : Int) * 2363748997197 * 2363748997197 := rfl
  have hBridge6 : (q11EdgeS003G002082P00LogY * q11EdgeS003G002082P00LogY) = N3.frac (27134569960495287306025) (5587309321749823113856809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P00LogY ^ 2) = (q11EdgeS003G002082P00LogY * q11EdgeS003G002082P00LogY) := pow_two q11EdgeS003G002082P00LogY
  have hBridge8 : (q11EdgeS003G002082P00LogY ^ 2) = N3.frac (27134569960495287306025) (5587309321749823113856809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082P00LogH0 = N3.frac (6666045612554210994370804396730008781785202122397349237877538299577202689617989136190322547882628390488447361051136399844996) (6655240463557727803069339380091822745229876734264225356472866409340681987633947769913072775511936685446838400607380366868171) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082P00LogH1 = N3.frac (398206015876212726115329924218506156627703445474389580717728439096872607281355564169286432063438353) (1191135138634753804136838552827786319618628921722293398130105999954438721430091856181244489500203219) := rfl
  have hInt19 : (5587309321749823113856809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1191135138634753804136838552827786319618628921722293398130105999954438721430091856181244489500203219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6655240463557727803069339380091822745229876734264225356472866409340681987633947769913072775511936685446838400607380366868171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27134569960495287306025 : Int) * (398206015876212726115329924218506156627703445474389580717728439096872607281355564169286432063438353 : Int) * (6655240463557727803069339380091822745229876734264225356472866409340681987633947769913072775511936685446838400607380366868171 : Int) = (10805148996483191301465016638186036555325388133123881404671890236520701984041366277249772370691705041608960443756032976825 : Int) * 5587309321749823113856809 * 1191135138634753804136838552827786319618628921722293398130105999954438721430091856181244489500203219 := rfl
  have hBridge23 : ((q11EdgeS003G002082P00LogY ^ 2) * q11EdgeS003G002082P00LogH1) = N3.frac (10805148996483191301465016638186036555325388133123881404671890236520701984041366277249772370691705041608960443756032976825) (6655240463557727803069339380091822745229876734264225356472866409340681987633947769913072775511936685446838400607380366868171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6655240463557727803069339380091822745229876734264225356472866409340681987633947769913072775511936685446838400607380366868171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6655240463557727803069339380091822745229876734264225356472866409340681987633947769913072775511936685446838400607380366868171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6655240463557727803069339380091822745229876734264225356472866409340681987633947769913072775511936685446838400607380366868171 + (10805148996483191301465016638186036555325388133123881404671890236520701984041366277249772370691705041608960443756032976825 : Int) * 1) * (6655240463557727803069339380091822745229876734264225356472866409340681987633947769913072775511936685446838400607380366868171 : Int) = (6666045612554210994370804396730008781785202122397349237877538299577202689617989136190322547882628390488447361051136399844996 : Int) * 1 * 6655240463557727803069339380091822745229876734264225356472866409340681987633947769913072775511936685446838400607380366868171 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G002082P00LogY ^ 2) * q11EdgeS003G002082P00LogH1)) = N3.frac (6666045612554210994370804396730008781785202122397349237877538299577202689617989136190322547882628390488447361051136399844996) (6655240463557727803069339380091822745229876734264225356472866409340681987633947769913072775511936685446838400607380366868171) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6655240463557727803069339380091822745229876734264225356472866409340681987633947769913072775511936685446838400607380366868171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6655240463557727803069339380091822745229876734264225356472866409340681987633947769913072775511936685446838400607380366868171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6666045612554210994370804396730008781785202122397349237877538299577202689617989136190322547882628390488447361051136399844996 : Int) * 6655240463557727803069339380091822745229876734264225356472866409340681987633947769913072775511936685446838400607380366868171 = (6666045612554210994370804396730008781785202122397349237877538299577202689617989136190322547882628390488447361051136399844996 : Int) * 6655240463557727803069339380091822745229876734264225356472866409340681987633947769913072775511936685446838400607380366868171 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G002082P00LogY ^ 2) * q11EdgeS003G002082P00LogH1)) = q11EdgeS003G002082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082P00LogY ^ 2) 0 5 q11EdgeS003G002082P00LogH1 q11EdgeS003G002082P00LogH0 q11EdgeS003G002082P00LogH1_exact hBridge32
theorem q11EdgeS003G002082P00LogP0_exact : (q11EdgeS003G002082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G002082P00LogP0 := by
  have hBridge1 : q11EdgeS003G002082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G002082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G002082P00LogP1_exact : (q11EdgeS003G002082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G002082P00LogP1 := by
  have hBridge1 : q11EdgeS003G002082P00LogP1 = N3.frac (27134569960495287306025) (5587309321749823113856809) := rfl
  have hBridge2 : q11EdgeS003G002082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G002082P00LogY = N3.frac (164725741645) (2363748997197) := rfl
  have hInt4 : (2363748997197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2363748997197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5587309321749823113856809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (164725741645 : Int) * (164725741645 : Int) * (5587309321749823113856809 : Int) = (27134569960495287306025 : Int) * 2363748997197 * 2363748997197 := rfl
  have hBridge8 : (q11EdgeS003G002082P00LogY * q11EdgeS003G002082P00LogY) = N3.frac (27134569960495287306025) (5587309321749823113856809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P00LogY ^ 2) = (q11EdgeS003G002082P00LogY * q11EdgeS003G002082P00LogY) := pow_two q11EdgeS003G002082P00LogY
  have hBridge10 : (q11EdgeS003G002082P00LogY ^ 2) = N3.frac (27134569960495287306025) (5587309321749823113856809) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5587309321749823113856809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5587309321749823113856809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (27134569960495287306025 : Int) * (5587309321749823113856809 : Int) = (27134569960495287306025 : Int) * 1 * 5587309321749823113856809 := rfl
  have hBridge15 : (q11EdgeS003G002082P00LogP0 * (q11EdgeS003G002082P00LogY ^ 2)) = N3.frac (27134569960495287306025) (5587309321749823113856809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5587309321749823113856809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5587309321749823113856809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27134569960495287306025 : Int) * 5587309321749823113856809 = (27134569960495287306025 : Int) * 5587309321749823113856809 := rfl
  have hBridge19 : (q11EdgeS003G002082P00LogP0 * (q11EdgeS003G002082P00LogY ^ 2)) = q11EdgeS003G002082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P00LogY ^ 2) 0 q11EdgeS003G002082P00LogP0 q11EdgeS003G002082P00LogP1 q11EdgeS003G002082P00LogP0_exact hBridge19
theorem q11EdgeS003G002082P00LogP2_exact : (q11EdgeS003G002082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G002082P00LogP2 := by
  have hBridge1 : q11EdgeS003G002082P00LogP2 = N3.frac (736284886941013217711515893533509502001300625) (31218025456912468387869021072107299152986955662481) := rfl
  have hBridge2 : q11EdgeS003G002082P00LogP1 = N3.frac (27134569960495287306025) (5587309321749823113856809) := rfl
  have hBridge3 : q11EdgeS003G002082P00LogY = N3.frac (164725741645) (2363748997197) := rfl
  have hInt4 : (2363748997197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2363748997197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5587309321749823113856809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (164725741645 : Int) * (164725741645 : Int) * (5587309321749823113856809 : Int) = (27134569960495287306025 : Int) * 2363748997197 * 2363748997197 := rfl
  have hBridge8 : (q11EdgeS003G002082P00LogY * q11EdgeS003G002082P00LogY) = N3.frac (27134569960495287306025) (5587309321749823113856809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P00LogY ^ 2) = (q11EdgeS003G002082P00LogY * q11EdgeS003G002082P00LogY) := pow_two q11EdgeS003G002082P00LogY
  have hBridge10 : (q11EdgeS003G002082P00LogY ^ 2) = N3.frac (27134569960495287306025) (5587309321749823113856809) := hBridge9.trans hBridge8
  have hInt11 : (5587309321749823113856809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5587309321749823113856809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31218025456912468387869021072107299152986955662481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27134569960495287306025 : Int) * (27134569960495287306025 : Int) * (31218025456912468387869021072107299152986955662481 : Int) = (736284886941013217711515893533509502001300625 : Int) * 5587309321749823113856809 * 5587309321749823113856809 := rfl
  have hBridge15 : (q11EdgeS003G002082P00LogP1 * (q11EdgeS003G002082P00LogY ^ 2)) = N3.frac (736284886941013217711515893533509502001300625) (31218025456912468387869021072107299152986955662481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31218025456912468387869021072107299152986955662481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31218025456912468387869021072107299152986955662481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (736284886941013217711515893533509502001300625 : Int) * 31218025456912468387869021072107299152986955662481 = (736284886941013217711515893533509502001300625 : Int) * 31218025456912468387869021072107299152986955662481 := rfl
  have hBridge19 : (q11EdgeS003G002082P00LogP1 * (q11EdgeS003G002082P00LogY ^ 2)) = q11EdgeS003G002082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P00LogY ^ 2) 1 q11EdgeS003G002082P00LogP1 q11EdgeS003G002082P00LogP2 q11EdgeS003G002082P00LogP1_exact hBridge19
theorem q11EdgeS003G002082P00LogP3_exact : (q11EdgeS003G002082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G002082P00LogP3 := by
  have hBridge1 : q11EdgeS003G002082P00LogP3 = N3.frac (19978773775556286107397775250421178708906234459364188532602398765625) (174424764642030315561221664352148281613111182961079946508607081217567683129) := rfl
  have hBridge2 : q11EdgeS003G002082P00LogP2 = N3.frac (736284886941013217711515893533509502001300625) (31218025456912468387869021072107299152986955662481) := rfl
  have hBridge3 : q11EdgeS003G002082P00LogY = N3.frac (164725741645) (2363748997197) := rfl
  have hInt4 : (2363748997197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2363748997197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5587309321749823113856809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (164725741645 : Int) * (164725741645 : Int) * (5587309321749823113856809 : Int) = (27134569960495287306025 : Int) * 2363748997197 * 2363748997197 := rfl
  have hBridge8 : (q11EdgeS003G002082P00LogY * q11EdgeS003G002082P00LogY) = N3.frac (27134569960495287306025) (5587309321749823113856809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P00LogY ^ 2) = (q11EdgeS003G002082P00LogY * q11EdgeS003G002082P00LogY) := pow_two q11EdgeS003G002082P00LogY
  have hBridge10 : (q11EdgeS003G002082P00LogY ^ 2) = N3.frac (27134569960495287306025) (5587309321749823113856809) := hBridge9.trans hBridge8
  have hInt11 : (31218025456912468387869021072107299152986955662481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5587309321749823113856809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (174424764642030315561221664352148281613111182961079946508607081217567683129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (736284886941013217711515893533509502001300625 : Int) * (27134569960495287306025 : Int) * (174424764642030315561221664352148281613111182961079946508607081217567683129 : Int) = (19978773775556286107397775250421178708906234459364188532602398765625 : Int) * 31218025456912468387869021072107299152986955662481 * 5587309321749823113856809 := rfl
  have hBridge15 : (q11EdgeS003G002082P00LogP2 * (q11EdgeS003G002082P00LogY ^ 2)) = N3.frac (19978773775556286107397775250421178708906234459364188532602398765625) (174424764642030315561221664352148281613111182961079946508607081217567683129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (174424764642030315561221664352148281613111182961079946508607081217567683129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (174424764642030315561221664352148281613111182961079946508607081217567683129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19978773775556286107397775250421178708906234459364188532602398765625 : Int) * 174424764642030315561221664352148281613111182961079946508607081217567683129 = (19978773775556286107397775250421178708906234459364188532602398765625 : Int) * 174424764642030315561221664352148281613111182961079946508607081217567683129 := rfl
  have hBridge19 : (q11EdgeS003G002082P00LogP2 * (q11EdgeS003G002082P00LogY ^ 2)) = q11EdgeS003G002082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P00LogY ^ 2) 2 q11EdgeS003G002082P00LogP2 q11EdgeS003G002082P00LogP3 q11EdgeS003G002082P00LogP2_exact hBridge19
theorem q11EdgeS003G002082P00LogP4_exact : (q11EdgeS003G002082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G002082P00LogP4 := by
  have hBridge1 : q11EdgeS003G002082P00LogP4 = N3.frac (542115434737740616339939197022797171069338219367119607396235041442342045592079191625390625) (974565113428434930657413361404552443324332754136421871197359454508177135715529700511927309591075361) := rfl
  have hBridge2 : q11EdgeS003G002082P00LogP3 = N3.frac (19978773775556286107397775250421178708906234459364188532602398765625) (174424764642030315561221664352148281613111182961079946508607081217567683129) := rfl
  have hBridge3 : q11EdgeS003G002082P00LogY = N3.frac (164725741645) (2363748997197) := rfl
  have hInt4 : (2363748997197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2363748997197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5587309321749823113856809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (164725741645 : Int) * (164725741645 : Int) * (5587309321749823113856809 : Int) = (27134569960495287306025 : Int) * 2363748997197 * 2363748997197 := rfl
  have hBridge8 : (q11EdgeS003G002082P00LogY * q11EdgeS003G002082P00LogY) = N3.frac (27134569960495287306025) (5587309321749823113856809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P00LogY ^ 2) = (q11EdgeS003G002082P00LogY * q11EdgeS003G002082P00LogY) := pow_two q11EdgeS003G002082P00LogY
  have hBridge10 : (q11EdgeS003G002082P00LogY ^ 2) = N3.frac (27134569960495287306025) (5587309321749823113856809) := hBridge9.trans hBridge8
  have hInt11 : (174424764642030315561221664352148281613111182961079946508607081217567683129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5587309321749823113856809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (974565113428434930657413361404552443324332754136421871197359454508177135715529700511927309591075361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19978773775556286107397775250421178708906234459364188532602398765625 : Int) * (27134569960495287306025 : Int) * (974565113428434930657413361404552443324332754136421871197359454508177135715529700511927309591075361 : Int) = (542115434737740616339939197022797171069338219367119607396235041442342045592079191625390625 : Int) * 174424764642030315561221664352148281613111182961079946508607081217567683129 * 5587309321749823113856809 := rfl
  have hBridge15 : (q11EdgeS003G002082P00LogP3 * (q11EdgeS003G002082P00LogY ^ 2)) = N3.frac (542115434737740616339939197022797171069338219367119607396235041442342045592079191625390625) (974565113428434930657413361404552443324332754136421871197359454508177135715529700511927309591075361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (974565113428434930657413361404552443324332754136421871197359454508177135715529700511927309591075361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (974565113428434930657413361404552443324332754136421871197359454508177135715529700511927309591075361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (542115434737740616339939197022797171069338219367119607396235041442342045592079191625390625 : Int) * 974565113428434930657413361404552443324332754136421871197359454508177135715529700511927309591075361 = (542115434737740616339939197022797171069338219367119607396235041442342045592079191625390625 : Int) * 974565113428434930657413361404552443324332754136421871197359454508177135715529700511927309591075361 := rfl
  have hBridge19 : (q11EdgeS003G002082P00LogP3 * (q11EdgeS003G002082P00LogY ^ 2)) = q11EdgeS003G002082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P00LogY ^ 2) 3 q11EdgeS003G002082P00LogP3 q11EdgeS003G002082P00LogP4 q11EdgeS003G002082P00LogP3_exact hBridge19
theorem q11EdgeS003G002082P00LogP5_exact : (q11EdgeS003G002082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G002082P00LogP5 := by
  have hBridge1 : q11EdgeS003G002082P00LogP5 = N3.frac (14710069190555539899635426536023545133776768835687857505730784323431966460771464269147296655289224463644541015625) (5445196742910868202511277674620582246097171873488911655295981607642376171700502720837968634509766379001958691406038481983049) := rfl
  have hBridge2 : q11EdgeS003G002082P00LogP4 = N3.frac (542115434737740616339939197022797171069338219367119607396235041442342045592079191625390625) (974565113428434930657413361404552443324332754136421871197359454508177135715529700511927309591075361) := rfl
  have hBridge3 : q11EdgeS003G002082P00LogY = N3.frac (164725741645) (2363748997197) := rfl
  have hInt4 : (2363748997197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2363748997197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5587309321749823113856809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (164725741645 : Int) * (164725741645 : Int) * (5587309321749823113856809 : Int) = (27134569960495287306025 : Int) * 2363748997197 * 2363748997197 := rfl
  have hBridge8 : (q11EdgeS003G002082P00LogY * q11EdgeS003G002082P00LogY) = N3.frac (27134569960495287306025) (5587309321749823113856809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P00LogY ^ 2) = (q11EdgeS003G002082P00LogY * q11EdgeS003G002082P00LogY) := pow_two q11EdgeS003G002082P00LogY
  have hBridge10 : (q11EdgeS003G002082P00LogY ^ 2) = N3.frac (27134569960495287306025) (5587309321749823113856809) := hBridge9.trans hBridge8
  have hInt11 : (974565113428434930657413361404552443324332754136421871197359454508177135715529700511927309591075361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5587309321749823113856809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5445196742910868202511277674620582246097171873488911655295981607642376171700502720837968634509766379001958691406038481983049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (542115434737740616339939197022797171069338219367119607396235041442342045592079191625390625 : Int) * (27134569960495287306025 : Int) * (5445196742910868202511277674620582246097171873488911655295981607642376171700502720837968634509766379001958691406038481983049 : Int) = (14710069190555539899635426536023545133776768835687857505730784323431966460771464269147296655289224463644541015625 : Int) * 974565113428434930657413361404552443324332754136421871197359454508177135715529700511927309591075361 * 5587309321749823113856809 := rfl
  have hBridge15 : (q11EdgeS003G002082P00LogP4 * (q11EdgeS003G002082P00LogY ^ 2)) = N3.frac (14710069190555539899635426536023545133776768835687857505730784323431966460771464269147296655289224463644541015625) (5445196742910868202511277674620582246097171873488911655295981607642376171700502720837968634509766379001958691406038481983049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5445196742910868202511277674620582246097171873488911655295981607642376171700502720837968634509766379001958691406038481983049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5445196742910868202511277674620582246097171873488911655295981607642376171700502720837968634509766379001958691406038481983049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14710069190555539899635426536023545133776768835687857505730784323431966460771464269147296655289224463644541015625 : Int) * 5445196742910868202511277674620582246097171873488911655295981607642376171700502720837968634509766379001958691406038481983049 = (14710069190555539899635426536023545133776768835687857505730784323431966460771464269147296655289224463644541015625 : Int) * 5445196742910868202511277674620582246097171873488911655295981607642376171700502720837968634509766379001958691406038481983049 := rfl
  have hBridge19 : (q11EdgeS003G002082P00LogP4 * (q11EdgeS003G002082P00LogY ^ 2)) = q11EdgeS003G002082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P00LogY ^ 2) 4 q11EdgeS003G002082P00LogP4 q11EdgeS003G002082P00LogP5 q11EdgeS003G002082P00LogP4_exact hBridge19
theorem q11EdgeS003G002082P00LogP6_exact : (q11EdgeS003G002082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G002082P00LogP6 := by
  have hBridge1 : q11EdgeS003G002082P00LogP6 = N3.frac (399151401574855579213060465566201174928362192279998208282120082971653437396639813733541243018879975327215967812376045897826523681640625) (30423998520427668957426158812263223039382735667238728850152546694332989990626161069567793221404291600792993796721586326582351587682969640120951230641) := rfl
  have hBridge2 : q11EdgeS003G002082P00LogP5 = N3.frac (14710069190555539899635426536023545133776768835687857505730784323431966460771464269147296655289224463644541015625) (5445196742910868202511277674620582246097171873488911655295981607642376171700502720837968634509766379001958691406038481983049) := rfl
  have hBridge3 : q11EdgeS003G002082P00LogY = N3.frac (164725741645) (2363748997197) := rfl
  have hInt4 : (2363748997197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2363748997197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5587309321749823113856809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (164725741645 : Int) * (164725741645 : Int) * (5587309321749823113856809 : Int) = (27134569960495287306025 : Int) * 2363748997197 * 2363748997197 := rfl
  have hBridge8 : (q11EdgeS003G002082P00LogY * q11EdgeS003G002082P00LogY) = N3.frac (27134569960495287306025) (5587309321749823113856809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P00LogY ^ 2) = (q11EdgeS003G002082P00LogY * q11EdgeS003G002082P00LogY) := pow_two q11EdgeS003G002082P00LogY
  have hBridge10 : (q11EdgeS003G002082P00LogY ^ 2) = N3.frac (27134569960495287306025) (5587309321749823113856809) := hBridge9.trans hBridge8
  have hInt11 : (5445196742910868202511277674620582246097171873488911655295981607642376171700502720837968634509766379001958691406038481983049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5587309321749823113856809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (30423998520427668957426158812263223039382735667238728850152546694332989990626161069567793221404291600792993796721586326582351587682969640120951230641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14710069190555539899635426536023545133776768835687857505730784323431966460771464269147296655289224463644541015625 : Int) * (27134569960495287306025 : Int) * (30423998520427668957426158812263223039382735667238728850152546694332989990626161069567793221404291600792993796721586326582351587682969640120951230641 : Int) = (399151401574855579213060465566201174928362192279998208282120082971653437396639813733541243018879975327215967812376045897826523681640625 : Int) * 5445196742910868202511277674620582246097171873488911655295981607642376171700502720837968634509766379001958691406038481983049 * 5587309321749823113856809 := rfl
  have hBridge15 : (q11EdgeS003G002082P00LogP5 * (q11EdgeS003G002082P00LogY ^ 2)) = N3.frac (399151401574855579213060465566201174928362192279998208282120082971653437396639813733541243018879975327215967812376045897826523681640625) (30423998520427668957426158812263223039382735667238728850152546694332989990626161069567793221404291600792993796721586326582351587682969640120951230641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (30423998520427668957426158812263223039382735667238728850152546694332989990626161069567793221404291600792993796721586326582351587682969640120951230641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (30423998520427668957426158812263223039382735667238728850152546694332989990626161069567793221404291600792993796721586326582351587682969640120951230641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (399151401574855579213060465566201174928362192279998208282120082971653437396639813733541243018879975327215967812376045897826523681640625 : Int) * 30423998520427668957426158812263223039382735667238728850152546694332989990626161069567793221404291600792993796721586326582351587682969640120951230641 = (399151401574855579213060465566201174928362192279998208282120082971653437396639813733541243018879975327215967812376045897826523681640625 : Int) * 30423998520427668957426158812263223039382735667238728850152546694332989990626161069567793221404291600792993796721586326582351587682969640120951230641 := rfl
  have hBridge19 : (q11EdgeS003G002082P00LogP5 * (q11EdgeS003G002082P00LogY ^ 2)) = q11EdgeS003G002082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P00LogY ^ 2) 5 q11EdgeS003G002082P00LogP5 q11EdgeS003G002082P00LogP6 q11EdgeS003G002082P00LogP5_exact hBridge19
def q11EdgeS003G002082P00LogPositive : QI := ⟨((838870925819 : Rat) / 549755813888), ((209717731455 : Rat) / 137438953472)⟩
theorem q11EdgeS003G002082P00LogPositive_exact : logPos q11EdgeS003G002082P00LogArgument q11EdgeS003G002082P00LogK = q11EdgeS003G002082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G002082P00LogArgument q11EdgeS003G002082P00LogK q11EdgeS003G002082P00LogDown q11EdgeS003G002082P00LogUp q11EdgeS003G002082P00LogY q11EdgeS003G002082P00LogH0 q11EdgeS003G002082P00LogP6 q11EdgeS003G002082P00LogPositive
    q11EdgeS003G002082P00LogDown_exact q11EdgeS003G002082P00LogUp_exact q11EdgeS003G002082P00LogY_exact q11EdgeS003G002082P00LogH0_exact q11EdgeS003G002082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082P00LogDown = N3.frac (1264237369421) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G002082P00LogUp = N3.frac (632118684711) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G002082P00LogY = N3.frac (164725741645) (2363748997197) := rfl
  have hBridge7 : q11EdgeS003G002082P00LogH0 = N3.frac (6666045612554210994370804396730008781785202122397349237877538299577202689617989136190322547882628390488447361051136399844996) (6655240463557727803069339380091822745229876734264225356472866409340681987633947769913072775511936685446838400607380366868171) := rfl
  have hBridge8 : q11EdgeS003G002082P00LogP6 = N3.frac (399151401574855579213060465566201174928362192279998208282120082971653437396639813733541243018879975327215967812376045897826523681640625) (30423998520427668957426158812263223039382735667238728850152546694332989990626161069567793221404291600792993796721586326582351587682969640120951230641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1264237369421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1264237369420 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G002082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2363748997197 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2363748997196 rfl
  have hInt15 : (0 : Int) * 2363748997197 ≤ (164725741645 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 164725741645 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G002082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2363748997197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6655240463557727803069339380091822745229876734264225356472866409340681987633947769913072775511936685446838400607380366868171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (15731317971839476517425036858349307639816996745860983935994757828019183162205824795846300260977221838528320293289806697901785164747516687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (164725741645 : Int) * (6666045612554210994370804396730008781785202122397349237877538299577202689617989136190322547882628390488447361051136399844996 : Int) * (15731317971839476517425036858349307639816996745860983935994757828019183162205824795846300260977221838528320293289806697901785164747516687 : Int) = (1098069307367390728815543674386577509406930386698131418591453022084746902981812002192503791571731986035142155353691530234522229142058420 : Int) * 2363748997197 * 6655240463557727803069339380091822745229876734264225356472866409340681987633947769913072775511936685446838400607380366868171 := rfl
  have hBridge21 : (q11EdgeS003G002082P00LogY * q11EdgeS003G002082P00LogH0) = N3.frac (1098069307367390728815543674386577509406930386698131418591453022084746902981812002192503791571731986035142155353691530234522229142058420) (15731317971839476517425036858349307639816996745860983935994757828019183162205824795846300260977221838528320293289806697901785164747516687) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (15731317971839476517425036858349307639816996745860983935994757828019183162205824795846300260977221838528320293289806697901785164747516687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (15731317971839476517425036858349307639816996745860983935994757828019183162205824795846300260977221838528320293289806697901785164747516687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1098069307367390728815543674386577509406930386698131418591453022084746902981812002192503791571731986035142155353691530234522229142058420 : Int) * (15731317971839476517425036858349307639816996745860983935994757828019183162205824795846300260977221838528320293289806697901785164747516687 : Int) = (2196138614734781457631087348773155018813860773396262837182906044169493805963624004385007583143463972070284310707383060469044458284116840 : Int) * 1 * 15731317971839476517425036858349307639816996745860983935994757828019183162205824795846300260977221838528320293289806697901785164747516687 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G002082P00LogY * q11EdgeS003G002082P00LogH0)) = N3.frac (2196138614734781457631087348773155018813860773396262837182906044169493805963624004385007583143463972070284310707383060469044458284116840) (15731317971839476517425036858349307639816996745860983935994757828019183162205824795846300260977221838528320293289806697901785164747516687) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2363748997197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (30423998520427668957426158812263223039382735667238728850152546694332989990626161069567793221404291600792993796721586326582351587682969640120951230641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (71914695993383914217688369378662858045344087871310070005549075129205322373137226658304672181302648467486608936984091345662100509623700303590894449217406809513277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (164725741645 : Int) * (399151401574855579213060465566201174928362192279998208282120082971653437396639813733541243018879975327215967812376045897826523681640625 : Int) * (71914695993383914217688369378662858045344087871310070005549075129205322373137226658304672181302648467486608936984091345662100509623700303590894449217406809513277 : Int) = (65750510653059306269637430660621473385344841868500798358543412060454547987075071348192237668480182673014951850980092370152034007010407823486328125 : Int) * 2363748997197 * 30423998520427668957426158812263223039382735667238728850152546694332989990626161069567793221404291600792993796721586326582351587682969640120951230641 := rfl
  have hBridge31 : (q11EdgeS003G002082P00LogY * q11EdgeS003G002082P00LogP6) = N3.frac (65750510653059306269637430660621473385344841868500798358543412060454547987075071348192237668480182673014951850980092370152034007010407823486328125) (71914695993383914217688369378662858045344087871310070005549075129205322373137226658304672181302648467486608936984091345662100509623700303590894449217406809513277) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2363748997197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2363748997197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5587309321749823113856809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (164725741645 : Int) * (164725741645 : Int) * (5587309321749823113856809 : Int) = (27134569960495287306025 : Int) * 2363748997197 * 2363748997197 := rfl
  have hBridge36 : (q11EdgeS003G002082P00LogY * q11EdgeS003G002082P00LogY) = N3.frac (27134569960495287306025) (5587309321749823113856809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G002082P00LogY ^ 2) = (q11EdgeS003G002082P00LogY * q11EdgeS003G002082P00LogY) := pow_two q11EdgeS003G002082P00LogY
  have hBridge38 : (q11EdgeS003G002082P00LogY ^ 2) = N3.frac (27134569960495287306025) (5587309321749823113856809) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5587309321749823113856809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5587309321749823113856809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5587309321749823113856809 - (27134569960495287306025 : Int) * 1) * (5587309321749823113856809 : Int) = (5560174751789327826550784 : Int) * 1 * 5587309321749823113856809 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G002082P00LogY ^ 2)) = N3.frac (5560174751789327826550784) (5587309321749823113856809) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (71914695993383914217688369378662858045344087871310070005549075129205322373137226658304672181302648467486608936984091345662100509623700303590894449217406809513277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5587309321749823113856809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (71565444817683998220601726036350251105006750194840701361595298186384946976288971300032361541431270749987346869920393053901153256073558890748567605787141657853952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5560174751789327826550784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (65750510653059306269637430660621473385344841868500798358543412060454547987075071348192237668480182673014951850980092370152034007010407823486328125 : Int) * 5587309321749823113856809 * (71565444817683998220601726036350251105006750194840701361595298186384946976288971300032361541431270749987346869920393053901153256073558890748567605787141657853952 : Int) = (65750510653059306269637430660621473385344841868500798358543412060454547987075071348192237668480182673014951850980092370152034007010407823486328125 : Int) * 71914695993383914217688369378662858045344087871310070005549075129205322373137226658304672181302648467486608936984091345662100509623700303590894449217406809513277 * (5560174751789327826550784 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G002082P00LogY * q11EdgeS003G002082P00LogP6) / ((1 : Rat) - (q11EdgeS003G002082P00LogY ^ 2))) = N3.frac (65750510653059306269637430660621473385344841868500798358543412060454547987075071348192237668480182673014951850980092370152034007010407823486328125) (71565444817683998220601726036350251105006750194840701361595298186384946976288971300032361541431270749987346869920393053901153256073558890748567605787141657853952) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (71565444817683998220601726036350251105006750194840701361595298186384946976288971300032361541431270749987346869920393053901153256073558890748567605787141657853952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (35782722408841999110300863018175125552503375097420350680797649093192473488144485650016180770715635374993673434960196526950576628036779445374283802893570828926976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (65750510653059306269637430660621473385344841868500798358543412060454547987075071348192237668480182673014951850980092370152034007010407823486328125 : Int) * (35782722408841999110300863018175125552503375097420350680797649093192473488144485650016180770715635374993673434960196526950576628036779445374283802893570828926976 : Int) = (65750510653059306269637430660621473385344841868500798358543412060454547987075071348192237668480182673014951850980092370152034007010407823486328125 : Int) * 1 * 71565444817683998220601726036350251105006750194840701361595298186384946976288971300032361541431270749987346869920393053901153256073558890748567605787141657853952 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G002082P00LogY * q11EdgeS003G002082P00LogP6) / ((1 : Rat) - (q11EdgeS003G002082P00LogY ^ 2)))) = N3.frac (65750510653059306269637430660621473385344841868500798358543412060454547987075071348192237668480182673014951850980092370152034007010407823486328125) (35782722408841999110300863018175125552503375097420350680797649093192473488144485650016180770715635374993673434960196526950576628036779445374283802893570828926976) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS003G002082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G002082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G002082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G002082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((632118684711 : Int) * 1099511627776 - (1264237369421 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G002082P00LogUp - q11EdgeS003G002082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1264237369421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1264237369421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1264237369421 : Int) = (1 : Int) * 1099511627776 * (1264237369421 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G002082P00LogUp - q11EdgeS003G002082P00LogDown) / q11EdgeS003G002082P00LogDown) = N3.frac (1) (1264237369421) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (15731317971839476517425036858349307639816996745860983935994757828019183162205824795846300260977221838528320293289806697901785164747516687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (35782722408841999110300863018175125552503375097420350680797649093192473488144485650016180770715635374993673434960196526950576628036779445374283802893570828926976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (393609946497261990213309493199926381077537126071623857488774140025117208369589342150177988477871989124930407784562161796456342908404573899117121831829279118196736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((2196138614734781457631087348773155018813860773396262837182906044169493805963624004385007583143463972070284310707383060469044458284116840 : Int) * 35782722408841999110300863018175125552503375097420350680797649093192473488144485650016180770715635374993673434960196526950576628036779445374283802893570828926976 - (65750510653059306269637430660621473385344841868500798358543412060454547987075071348192237668480182673014951850980092370152034007010407823486328125 : Int) * 15731317971839476517425036858349307639816996745860983935994757828019183162205824795846300260977221838528320293289806697901785164747516687) * (393609946497261990213309493199926381077537126071623857488774140025117208369589342150177988477871989124930407784562161796456342908404573899117121831829279118196736 : Int) = (54949115146849924582465728833507283326466592694701342925190187424458432934378417459408914595524622370233799875389866450546501683959721932679096849028311473602145 : Int) * 15731317971839476517425036858349307639816996745860983935994757828019183162205824795846300260977221838528320293289806697901785164747516687 * 35782722408841999110300863018175125552503375097420350680797649093192473488144485650016180770715635374993673434960196526950576628036779445374283802893570828926976 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G002082P00LogY * q11EdgeS003G002082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G002082P00LogY * q11EdgeS003G002082P00LogP6) / ((1 : Rat) - (q11EdgeS003G002082P00LogY ^ 2))))) = N3.frac (54949115146849924582465728833507283326466592694701342925190187424458432934378417459408914595524622370233799875389866450546501683959721932679096849028311473602145) (393609946497261990213309493199926381077537126071623857488774140025117208369589342150177988477871989124930407784562161796456342908404573899117121831829279118196736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G002082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (393609946497261990213309493199926381077537126071623857488774140025117208369589342150177988477871989124930407784562161796456342908404573899117121831829279118196736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (187687848328238482576994654273951712168472826991855553383242673885878185448450728488053316344200129091706470386773186586597606138422285985525666156687392768000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((54949115146849924582465728833507283326466592694701342925190187424458432934378417459408914595524622370233799875389866450546501683959721932679096849028311473602145 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 393609946497261990213309493199926381077537126071623857488774140025117208369589342150177988477871989124930407784562161796456342908404573899117121831829279118196736) * (187687848328238482576994654273951712168472826991855553383242673885878185448450728488053316344200129091706470386773186586597606138422285985525666156687392768000000000000000000000 : Int) = (286392385700562507448000067280594443241262198947223478534833077538256728228030012503963883202341715515058299635019931282719940266647961776345289930078729368456037787020881895637 : Int) * 393609946497261990213309493199926381077537126071623857488774140025117208369589342150177988477871989124930407784562161796456342908404573899117121831829279118196736 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G002082P00LogY * q11EdgeS003G002082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G002082P00LogY * q11EdgeS003G002082P00LogP6) / ((1 : Rat) - (q11EdgeS003G002082P00LogY ^ 2))))) + ((q11EdgeS003G002082P00LogK : Rat) * L2.lo)) = N3.frac (286392385700562507448000067280594443241262198947223478534833077538256728228030012503963883202341715515058299635019931282719940266647961776345289930078729368456037787020881895637) (187687848328238482576994654273951712168472826991855553383242673885878185448450728488053316344200129091706470386773186586597606138422285985525666156687392768000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (15731317971839476517425036858349307639816996745860983935994757828019183162205824795846300260977221838528320293289806697901785164747516687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (35782722408841999110300863018175125552503375097420350680797649093192473488144485650016180770715635374993673434960196526950576628036779445374283802893570828926976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (393609946497261990213309493199926381077537126071623857488774140025117208369589342150177988477871989124930407784562161796456342908404573899117121831829279118196736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((2196138614734781457631087348773155018813860773396262837182906044169493805963624004385007583143463972070284310707383060469044458284116840 : Int) * 35782722408841999110300863018175125552503375097420350680797649093192473488144485650016180770715635374993673434960196526950576628036779445374283802893570828926976 + (65750510653059306269637430660621473385344841868500798358543412060454547987075071348192237668480182673014951850980092370152034007010407823486328125 : Int) * 15731317971839476517425036858349307639816996745860983935994757828019183162205824795846300260977221838528320293289806697901785164747516687) * (393609946497261990213309493199926381077537126071623857488774140025117208369589342150177988477871989124930407784562161796456342908404573899117121831829279118196736 : Int) = (54949115146851371093700096138245215349941126367115820511711294442022320889443747459464630247094282599462506439408672779487223245991865277427251078000428172820895 : Int) * 15731317971839476517425036858349307639816996745860983935994757828019183162205824795846300260977221838528320293289806697901785164747516687 * 35782722408841999110300863018175125552503375097420350680797649093192473488144485650016180770715635374993673434960196526950576628036779445374283802893570828926976 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G002082P00LogY * q11EdgeS003G002082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G002082P00LogY * q11EdgeS003G002082P00LogP6) / ((1 : Rat) - (q11EdgeS003G002082P00LogY ^ 2))))) = N3.frac (54949115146851371093700096138245215349941126367115820511711294442022320889443747459464630247094282599462506439408672779487223245991865277427251078000428172820895) (393609946497261990213309493199926381077537126071623857488774140025117208369589342150177988477871989124930407784562161796456342908404573899117121831829279118196736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (393609946497261990213309493199926381077537126071623857488774140025117208369589342150177988477871989124930407784562161796456342908404573899117121831829279118196736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1264237369421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (393609946497261990213309493199926381077537126071623857488774140025117208369589342150177988477871989124930407784562161796456342908404573899117121831829279118196736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((54949115146851371093700096138245215349941126367115820511711294442022320889443747459464630247094282599462506439408672779487223245991865277427251078000428172820895 : Int) * 1264237369421 + (1 : Int) * 393609946497261990213309493199926381077537126071623857488774140025117208369589342150177988477871989124930407784562161796456342908404573899117121831829279118196736) * (393609946497261990213309493199926381077537126071623857488774140025117208369589342150177988477871989124930407784562161796456342908404573899117121831829279118196736 : Int) = (54949115147162712900245119321828910488216374365946060530161573939907663393834936685592384961446815912164684177739166299290326289657196104652071305282815841386911 : Int) * 393609946497261990213309493199926381077537126071623857488774140025117208369589342150177988477871989124930407784562161796456342908404573899117121831829279118196736 * 1264237369421 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G002082P00LogY * q11EdgeS003G002082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G002082P00LogY * q11EdgeS003G002082P00LogP6) / ((1 : Rat) - (q11EdgeS003G002082P00LogY ^ 2))))) + ((q11EdgeS003G002082P00LogUp - q11EdgeS003G002082P00LogDown) / q11EdgeS003G002082P00LogDown)) = N3.frac (54949115147162712900245119321828910488216374365946060530161573939907663393834936685592384961446815912164684177739166299290326289657196104652071305282815841386911) (393609946497261990213309493199926381077537126071623857488774140025117208369589342150177988477871989124930407784562161796456342908404573899117121831829279118196736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G002082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (393609946497261990213309493199926381077537126071623857488774140025117208369589342150177988477871989124930407784562161796456342908404573899117121831829279118196736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (187687848328238482576994654273951712168472826991855553383242673885878185448450728488053316344200129091706470386773186586597606138422285985525666156687392768000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((54949115147162712900245119321828910488216374365946060530161573939907663393834936685592384961446815912164684177739166299290326289657196104652071305282815841386911 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 393609946497261990213309493199926381077537126071623857488774140025117208369589342150177988477871989124930407784562161796456342908404573899117121831829279118196736) * (187687848328238482576994654273951712168472826991855553383242673885878185448450728488053316344200129091706470386773186586597606138422285985525666156687392768000000000000000000000 : Int) = (286392385700711656540944503535723375785100890972238627826408729073096586366321403641198430236920693207772628534072095277982889934228851714492780976064577564286859894175565274923 : Int) * 393609946497261990213309493199926381077537126071623857488774140025117208369589342150177988477871989124930407784562161796456342908404573899117121831829279118196736 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G002082P00LogY * q11EdgeS003G002082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G002082P00LogY * q11EdgeS003G002082P00LogP6) / ((1 : Rat) - (q11EdgeS003G002082P00LogY ^ 2))))) + ((q11EdgeS003G002082P00LogUp - q11EdgeS003G002082P00LogDown) / q11EdgeS003G002082P00LogDown)) + ((q11EdgeS003G002082P00LogK : Rat) * L2.hi)) = N3.frac (286392385700711656540944503535723375785100890972238627826408729073096586366321403641198430236920693207772628534072095277982889934228851714492780976064577564286859894175565274923) (187687848328238482576994654273951712168472826991855553383242673885878185448450728488053316344200129091706470386773186586597606138422285985525666156687392768000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (187687848328238482576994654273951712168472826991855553383242673885878185448450728488053316344200129091706470386773186586597606138422285985525666156687392768000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1677741851638 : Int) * 187687848328238482576994654273951712168472826991855553383242673885878185448450728488053316344200129091706470386773186586597606138422285985525666156687392768000000000000000000000 ≤ (286392385700562507448000067280594443241262198947223478534833077538256728228030012503963883202341715515058299635019931282719940266647961776345289930078729368456037787020881895637 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 106574121412264488636517940166624889274678720844593474544822613390054546058395746735789676591820535349251251139132626220746910541429378757387572829984421118694658774886422413312 rfl
  have hInt114 : (286392385700562507448000067280594443241262198947223478534833077538256728228030012503963883202341715515058299635019931282719940266647961776345289930078729368456037787020881895637 : Int) * 1099511627776 < ((1677741851638 : Int)+1) * 187687848328238482576994654273951712168472826991855553383242673885878185448450728488053316344200129091706470386773186586597606138422285985525666156687392768000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81113726915973993940476714107326822893794106147262078838420060495823639390054981752263639752379593742455219247640560365850695596992907228138093326702971649305341225113577586687 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G002082P00LogY * q11EdgeS003G002082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G002082P00LogY * q11EdgeS003G002082P00LogP6) / ((1 : Rat) - (q11EdgeS003G002082P00LogY ^ 2))))) + ((q11EdgeS003G002082P00LogK : Rat) * L2.lo))) = N3.frac (1677741851638) 1099511627776 := root129_rdn_cert (1677741851638 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (187687848328238482576994654273951712168472826991855553383242673885878185448450728488053316344200129091706470386773186586597606138422285985525666156687392768000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1677741851640 : Int)-1) * 187687848328238482576994654273951712168472826991855553383242673885878185448450728488053316344200129091706470386773186586597606138422285985525666156687392768000000000000000000000 < (286392385700711656540944503535723375785100890972238627826408729073096586366321403641198430236920693207772628534072095277982889934228851714492780976064577564286859894175565274923 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82877435048677029659005535922053925101362402492735784081105136621864745318201631339701881993944909813827598719224781779171696446254930714146727131277060100626876955528683061247 rfl
  have hInt118 : (286392385700711656540944503535723375785100890972238627826408729073096586366321403641198430236920693207772628534072095277982889934228851714492780976064577564286859894175565274923 : Int) * 1099511627776 ≤ (1677741851640 : Int) * 187687848328238482576994654273951712168472826991855553383242673885878185448450728488053316344200129091706470386773186586597606138422285985525666156687392768000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 104810413279561452917989118351897787067110424499119769302137537264013440130249097148351434350255219277878871667548404807425909692167355271378939025410332667373123044471316938752 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G002082P00LogY * q11EdgeS003G002082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G002082P00LogY * q11EdgeS003G002082P00LogP6) / ((1 : Rat) - (q11EdgeS003G002082P00LogY ^ 2))))) + ((q11EdgeS003G002082P00LogUp - q11EdgeS003G002082P00LogDown) / q11EdgeS003G002082P00LogDown)) + ((q11EdgeS003G002082P00LogK : Rat) * L2.hi))) = N3.frac (1677741851640) 1099511627776 := root129_rup_cert (1677741851640 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G002082P00LogPositive.lo = N3.frac (838870925819) (549755813888) := rfl
  have hBridge121 : q11EdgeS003G002082P00LogPositive.hi = N3.frac (209717731455) (137438953472) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1677741851638 : Int) * 549755813888 = (838870925819 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G002082P00LogY * q11EdgeS003G002082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G002082P00LogY * q11EdgeS003G002082P00LogP6) / ((1 : Rat) - (q11EdgeS003G002082P00LogY ^ 2))))) + ((q11EdgeS003G002082P00LogK : Rat) * L2.lo))) = q11EdgeS003G002082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1677741851640 : Int) * 137438953472 = (209717731455 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G002082P00LogY * q11EdgeS003G002082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G002082P00LogY * q11EdgeS003G002082P00LogP6) / ((1 : Rat) - (q11EdgeS003G002082P00LogY ^ 2))))) + ((q11EdgeS003G002082P00LogUp - q11EdgeS003G002082P00LogDown) / q11EdgeS003G002082P00LogDown)) + ((q11EdgeS003G002082P00LogK : Rat) * L2.hi))) = q11EdgeS003G002082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G002082P00LogValue : QI := ⟨((838870925819 : Rat) / 549755813888), ((209717731455 : Rat) / 137438953472)⟩
theorem q11EdgeS003G002082P00LogValue_exact : logI q11EdgeS003G002082P00LogArgument = q11EdgeS003G002082P00LogValue := by
  refine q11LogI082_exact q11EdgeS003G002082P00LogArgument q11EdgeS003G002082P00LogK q11EdgeS003G002082P00LogPositive q11EdgeS003G002082P00LogValue q11EdgeS003G002082P00LogK_exact q11EdgeS003G002082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082P00LogArgument = N3.frac (117032862254105839624539297170521605684671281) (25445971617497494354832848259288682025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25445971617497494354832848259288682025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25445971617497494354832848259288682024999999 rfl
  have hInt7 : (0 : Int) * 25445971617497494354832848259288682025000000 < (117032862254105839624539297170521605684671281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117032862254105839624539297170521605684671280 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G002082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G002082P00LogPositive.lo = N3.frac (838870925819) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G002082P00LogPositive.hi = N3.frac (209717731455) (137438953472) := rfl
  have hBridge11 : q11EdgeS003G002082P00LogValue.lo = N3.frac (838870925819) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G002082P00LogValue.hi = N3.frac (209717731455) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (838870925819 : Int) * 549755813888 = (838870925819 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G002082P00LogPositive.lo = q11EdgeS003G002082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (209717731455 : Int) * 137438953472 = (209717731455 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS003G002082P00LogPositive.hi = q11EdgeS003G002082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G002082P00AtanMagnitude : Rat := ((10764231109785653697159 : Rat) / 1078976769550000000000)
def q11EdgeS003G002082P00AtanReduced : Rat := ((1078976769550000000000 : Rat) / 10764231109785653697159)
def q11EdgeS003G002082P00AtanRatio : Rat := ((1078976769550000000000 : Rat) / 10764231109785653697159)
def q11EdgeS003G002082P00AtanDown : Rat := ((27553001513 : Rat) / 274877906944)
def q11EdgeS003G002082P00AtanUp : Rat := ((110212006053 : Rat) / 1099511627776)
def q11EdgeS003G002082P00AtanIndex : Nat := 0
theorem q11EdgeS003G002082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G002082P00AtanArgument = q11EdgeS003G002082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS003G002082P00AtanArgument = N3.frac (10764231109785653697159) (1078976769550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1078976769550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1078976769549999999999 rfl
  have hInt5 : (0 : Int) * 1078976769550000000000 ≤ (10764231109785653697159 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10764231109785653697159 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G002082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G002082P00AtanMagnitude = N3.frac (10764231109785653697159) (1078976769550000000000) := rfl
  have hInt8 : (1078976769550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1078976769550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10764231109785653697159 : Int) * 1078976769550000000000 = (10764231109785653697159 : Int) * 1078976769550000000000 := rfl
  have hBridge11 : q11EdgeS003G002082P00AtanArgument = q11EdgeS003G002082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G002082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS003G002082P00AtanMagnitude = q11EdgeS003G002082P00AtanReduced := by
  have hBridge1 : q11EdgeS003G002082P00AtanMagnitude = N3.frac (10764231109785653697159) (1078976769550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1078976769550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1078976769549999999999 rfl
  have hInt5 : (1 : Int) * 1078976769550000000000 < (10764231109785653697159 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9685254340235653697158 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G002082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1078976769550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10764231109785653697159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10764231109785653697159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1078976769550000000000 * (10764231109785653697159 : Int) = (1078976769550000000000 : Int) * 1 * (10764231109785653697159 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G002082P00AtanMagnitude) = N3.frac (1078976769550000000000) (10764231109785653697159) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G002082P00AtanReduced = N3.frac (1078976769550000000000) (10764231109785653697159) := rfl
  have hInt14 : (10764231109785653697159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (10764231109785653697159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1078976769550000000000 : Int) * 10764231109785653697159 = (1078976769550000000000 : Int) * 10764231109785653697159 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G002082P00AtanMagnitude) = q11EdgeS003G002082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G002082P00AtanIndex_exact : atIdx q11EdgeS003G002082P00AtanReduced = q11EdgeS003G002082P00AtanIndex := by
  have hBridge1 : q11EdgeS003G002082P00AtanReduced = N3.frac (1078976769550000000000) (10764231109785653697159) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (10764231109785653697159 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10764231109785653697158 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1078976769550000000000 : Int) * 8 < (1 : Int) * 10764231109785653697159 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2132416953385653697158 rfl
  have hBridge13 : q11EdgeS003G002082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G002082P00AtanIndex]
theorem q11EdgeS003G002082P00AtanRatio_exact : (q11EdgeS003G002082P00AtanReduced - (q11EdgeS003G002082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS003G002082P00AtanReduced * ((q11EdgeS003G002082P00AtanIndex : Rat) / 4)) = q11EdgeS003G002082P00AtanRatio := by
  have hBridge1 : q11EdgeS003G002082P00AtanReduced = N3.frac (1078976769550000000000) (10764231109785653697159) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G002082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G002082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G002082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G002082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (10764231109785653697159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10764231109785653697159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1078976769550000000000 : Int) * 1 - (0 : Int) * 10764231109785653697159) * (10764231109785653697159 : Int) = (1078976769550000000000 : Int) * 10764231109785653697159 * 1 := rfl
  have hBridge16 : (q11EdgeS003G002082P00AtanReduced - ((q11EdgeS003G002082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (1078976769550000000000) (10764231109785653697159) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (10764231109785653697159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1078976769550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 10764231109785653697159 * 1 := rfl
  have hBridge22 : (q11EdgeS003G002082P00AtanReduced * ((q11EdgeS003G002082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G002082P00AtanReduced * ((q11EdgeS003G002082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (10764231109785653697159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10764231109785653697159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1078976769550000000000 : Int) * 1 * (10764231109785653697159 : Int) = (1078976769550000000000 : Int) * 10764231109785653697159 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G002082P00AtanReduced - ((q11EdgeS003G002082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G002082P00AtanReduced * ((q11EdgeS003G002082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1078976769550000000000) (10764231109785653697159) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G002082P00AtanRatio = N3.frac (1078976769550000000000) (10764231109785653697159) := rfl
  have hInt35 : (10764231109785653697159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (10764231109785653697159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1078976769550000000000 : Int) * 10764231109785653697159 = (1078976769550000000000 : Int) * 10764231109785653697159 := rfl
  have hBridge38 : ((q11EdgeS003G002082P00AtanReduced - ((q11EdgeS003G002082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G002082P00AtanReduced * ((q11EdgeS003G002082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G002082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G002082P00AtanDown_exact : rdn q11EdgeS003G002082P00AtanRatio = q11EdgeS003G002082P00AtanDown := by
  have hBridge1 : q11EdgeS003G002082P00AtanRatio = N3.frac (1078976769550000000000) (10764231109785653697159) := rfl
  have hInt2 : 0 < (10764231109785653697159 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (110212006052 : Int) * 10764231109785653697159 ≤ (1078976769550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3587389326736116793732 rfl
  have hInt4 : (1078976769550000000000 : Int) * 1099511627776 < ((110212006052 : Int)+1) * 10764231109785653697159 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7176841783049536903426 rfl
  have hBridge5 : (rdn q11EdgeS003G002082P00AtanRatio) = N3.frac (110212006052) 1099511627776 := root129_rdn_cert (110212006052 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G002082P00AtanDown = N3.frac (27553001513) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (110212006052 : Int) * 274877906944 = (27553001513 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G002082P00AtanRatio) = q11EdgeS003G002082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G002082P00AtanUp_exact : rup q11EdgeS003G002082P00AtanRatio = q11EdgeS003G002082P00AtanUp := by
  have hBridge1 : q11EdgeS003G002082P00AtanRatio = N3.frac (1078976769550000000000) (10764231109785653697159) := rfl
  have hInt2 : 0 < (10764231109785653697159 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((110212006053 : Int)-1) * 10764231109785653697159 < (1078976769550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3587389326736116793731 rfl
  have hInt4 : (1078976769550000000000 : Int) * 1099511627776 ≤ (110212006053 : Int) * 10764231109785653697159 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7176841783049536903427 rfl
  have hBridge5 : (rup q11EdgeS003G002082P00AtanRatio) = N3.frac (110212006053) 1099511627776 := root129_rup_cert (110212006053 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G002082P00AtanUp = N3.frac (110212006053) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (110212006053 : Int) * 1099511627776 = (110212006053 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G002082P00AtanRatio) = q11EdgeS003G002082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G002082P00AtanH0 : Rat := ((8504589586543840729160205486646331557528722325817176115384850735934576057062229618748670434907764378095383213568061653 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS003G002082P00AtanH1 : Rat := ((37419101424263451510525659665491589522376688261665796064637675638168047261629323611127019081723 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS003G002082P00AtanH2 : Rat := ((296803145471327853710020752286566901314795399580589300957379468293043253 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS003G002082P00AtanH3 : Rat := ((560809590452451854242318721602126025881219803679 : Rat) / (693 * 2 ^ 152))
def q11EdgeS003G002082P00AtanH4 : Rat := ((824303989953679135007975 : Rat) / (99 * 2 ^ 76))
def q11EdgeS003G002082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G002082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G002082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G002082P00AtanP1 : Rat := ((759167892375380289169 : Rat) / (1 * 2 ^ 76))
def q11EdgeS003G002082P00AtanP2 : Rat := ((576335888813676989794470684992602058710561 : Rat) / (1 * 2 ^ 152))
def q11EdgeS003G002082P00AtanP3 : Rat := ((437535702010970673712524523972839608115973301931927103454213809 : Rat) / (1 * 2 ^ 228))
def q11EdgeS003G002082P00AtanP4 : Rat := ((332163056734651045578796643171350313133438147952571323994091958343891986373972934721 : Rat) / (1 * 2 ^ 304))
def q11EdgeS003G002082P00AtanP5 : Rat := ((252167527706208901915963229884747094903760143253766398477855841368083717741929432707158946142948540336849 : Rat) / (1 * 2 ^ 380))
def q11EdgeS003G002082P00AtanP6 : Rat := ((191437490534232926848565083259051090362519117854986026592881522980287719253510625974415756617889225731587945534240838286288481 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS003G002082P00AtanH6_exact : hsum (-q11EdgeS003G002082P00AtanDown ^ 2) 6 0 = q11EdgeS003G002082P00AtanH6 := by
  have hBridge1 : q11EdgeS003G002082P00AtanDown = N3.frac (27553001513) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27553001513 : Int) * (27553001513 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (759167892375380289169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G002082P00AtanDown * q11EdgeS003G002082P00AtanDown) = N3.frac (759167892375380289169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P00AtanDown ^ 2) = (q11EdgeS003G002082P00AtanDown * q11EdgeS003G002082P00AtanDown) := pow_two q11EdgeS003G002082P00AtanDown
  have hBridge8 : (q11EdgeS003G002082P00AtanDown ^ 2) = N3.frac (759167892375380289169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082P00AtanDown ^ 2)) = N3.frac (-759167892375380289169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (759167892375380289169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G002082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G002082P00AtanH5_exact : hsum (-q11EdgeS003G002082P00AtanDown ^ 2) 5 1 = q11EdgeS003G002082P00AtanH5 := by
  have hBridge1 : q11EdgeS003G002082P00AtanDown = N3.frac (27553001513) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27553001513 : Int) * (27553001513 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (759167892375380289169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G002082P00AtanDown * q11EdgeS003G002082P00AtanDown) = N3.frac (759167892375380289169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P00AtanDown ^ 2) = (q11EdgeS003G002082P00AtanDown * q11EdgeS003G002082P00AtanDown) := pow_two q11EdgeS003G002082P00AtanDown
  have hBridge8 : (q11EdgeS003G002082P00AtanDown ^ 2) = N3.frac (759167892375380289169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082P00AtanDown ^ 2)) = N3.frac (-759167892375380289169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (759167892375380289169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-759167892375380289169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G002082P00AtanDown ^ 2)) * q11EdgeS003G002082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G002082P00AtanDown ^ 2)) * q11EdgeS003G002082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G002082P00AtanDown ^ 2)) * q11EdgeS003G002082P00AtanH6)) = q11EdgeS003G002082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082P00AtanDown ^ 2) 5 0 q11EdgeS003G002082P00AtanH6 q11EdgeS003G002082P00AtanH5 q11EdgeS003G002082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a84152dd1885a4a9 : q11EdgeS003G002082P00AtanH4 = N3.frac (824303989953679135007975) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G002082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P00AtanH4_exact : hsum (-q11EdgeS003G002082P00AtanDown ^ 2) 4 2 = q11EdgeS003G002082P00AtanH4 := by
  have hBridge1 : q11EdgeS003G002082P00AtanDown = N3.frac (27553001513) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27553001513 : Int) * (27553001513 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (759167892375380289169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G002082P00AtanDown * q11EdgeS003G002082P00AtanDown) = N3.frac (759167892375380289169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P00AtanDown ^ 2) = (q11EdgeS003G002082P00AtanDown * q11EdgeS003G002082P00AtanDown) := pow_two q11EdgeS003G002082P00AtanDown
  have hBridge8 : (q11EdgeS003G002082P00AtanDown ^ 2) = N3.frac (759167892375380289169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082P00AtanDown ^ 2)) = N3.frac (-759167892375380289169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (759167892375380289169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082P00AtanH4 = N3.frac (824303989953679135007975) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_a84152dd1885a4a9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-759167892375380289169 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-759167892375380289169 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G002082P00AtanDown ^ 2)) * q11EdgeS003G002082P00AtanH5) = N3.frac (-759167892375380289169) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-759167892375380289169 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (824303989953679135007975 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G002082P00AtanDown ^ 2)) * q11EdgeS003G002082P00AtanH5)) = N3.frac (824303989953679135007975) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (824303989953679135007975 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (824303989953679135007975 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G002082P00AtanDown ^ 2)) * q11EdgeS003G002082P00AtanH5)) = q11EdgeS003G002082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082P00AtanDown ^ 2) 4 1 q11EdgeS003G002082P00AtanH5 q11EdgeS003G002082P00AtanH4 q11EdgeS003G002082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b03ec96c45a3942f : q11EdgeS003G002082P00AtanH3 = N3.frac (560809590452451854242318721602126025881219803679) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G002082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P00AtanH3_exact : hsum (-q11EdgeS003G002082P00AtanDown ^ 2) 3 3 = q11EdgeS003G002082P00AtanH3 := by
  have hBridge1 : q11EdgeS003G002082P00AtanDown = N3.frac (27553001513) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27553001513 : Int) * (27553001513 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (759167892375380289169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G002082P00AtanDown * q11EdgeS003G002082P00AtanDown) = N3.frac (759167892375380289169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P00AtanDown ^ 2) = (q11EdgeS003G002082P00AtanDown * q11EdgeS003G002082P00AtanDown) := pow_two q11EdgeS003G002082P00AtanDown
  have hBridge8 : (q11EdgeS003G002082P00AtanDown ^ 2) = N3.frac (759167892375380289169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082P00AtanDown ^ 2)) = N3.frac (-759167892375380289169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (759167892375380289169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082P00AtanH3 = N3.frac (560809590452451854242318721602126025881219803679) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_b03ec96c45a3942f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082P00AtanH4 = N3.frac (824303989953679135007975) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_a84152dd1885a4a9
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-759167892375380289169 : Int) * (824303989953679135007975 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-625785122729751236680360328553435446621122775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G002082P00AtanDown ^ 2)) * q11EdgeS003G002082P00AtanH4) = N3.frac (-625785122729751236680360328553435446621122775) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-625785122729751236680360328553435446621122775 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (560809590452451854242318721602126025881219803679 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G002082P00AtanDown ^ 2)) * q11EdgeS003G002082P00AtanH4)) = N3.frac (560809590452451854242318721602126025881219803679) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (560809590452451854242318721602126025881219803679 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (560809590452451854242318721602126025881219803679 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G002082P00AtanDown ^ 2)) * q11EdgeS003G002082P00AtanH4)) = q11EdgeS003G002082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082P00AtanDown ^ 2) 3 2 q11EdgeS003G002082P00AtanH4 q11EdgeS003G002082P00AtanH3 q11EdgeS003G002082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c9f7c8978a8d84bd : q11EdgeS003G002082P00AtanH2 = N3.frac (296803145471327853710020752286566901314795399580589300957379468293043253) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G002082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P00AtanH2_exact : hsum (-q11EdgeS003G002082P00AtanDown ^ 2) 2 4 = q11EdgeS003G002082P00AtanH2 := by
  have hBridge1 : q11EdgeS003G002082P00AtanDown = N3.frac (27553001513) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27553001513 : Int) * (27553001513 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (759167892375380289169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G002082P00AtanDown * q11EdgeS003G002082P00AtanDown) = N3.frac (759167892375380289169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P00AtanDown ^ 2) = (q11EdgeS003G002082P00AtanDown * q11EdgeS003G002082P00AtanDown) := pow_two q11EdgeS003G002082P00AtanDown
  have hBridge8 : (q11EdgeS003G002082P00AtanDown ^ 2) = N3.frac (759167892375380289169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082P00AtanDown ^ 2)) = N3.frac (-759167892375380289169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (759167892375380289169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082P00AtanH2 = N3.frac (296803145471327853710020752286566901314795399580589300957379468293043253) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_c9f7c8978a8d84bd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082P00AtanH3 = N3.frac (560809590452451854242318721602126025881219803679) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_b03ec96c45a3942f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-759167892375380289169 : Int) * (560809590452451854242318721602126025881219803679 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-425748634807688066649422199661352718898651555308113342619472430052751 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G002082P00AtanDown ^ 2)) * q11EdgeS003G002082P00AtanH3) = N3.frac (-425748634807688066649422199661352718898651555308113342619472430052751) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-425748634807688066649422199661352718898651555308113342619472430052751 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (296803145471327853710020752286566901314795399580589300957379468293043253 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G002082P00AtanDown ^ 2)) * q11EdgeS003G002082P00AtanH3)) = N3.frac (296803145471327853710020752286566901314795399580589300957379468293043253) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (296803145471327853710020752286566901314795399580589300957379468293043253 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (296803145471327853710020752286566901314795399580589300957379468293043253 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G002082P00AtanDown ^ 2)) * q11EdgeS003G002082P00AtanH3)) = q11EdgeS003G002082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082P00AtanDown ^ 2) 2 3 q11EdgeS003G002082P00AtanH3 q11EdgeS003G002082P00AtanH2 q11EdgeS003G002082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ecdb653b63a93305 : q11EdgeS003G002082P00AtanH1 = N3.frac (37419101424263451510525659665491589522376688261665796064637675638168047261629323611127019081723) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G002082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P00AtanH1_exact : hsum (-q11EdgeS003G002082P00AtanDown ^ 2) 1 5 = q11EdgeS003G002082P00AtanH1 := by
  have hBridge1 : q11EdgeS003G002082P00AtanDown = N3.frac (27553001513) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27553001513 : Int) * (27553001513 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (759167892375380289169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G002082P00AtanDown * q11EdgeS003G002082P00AtanDown) = N3.frac (759167892375380289169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P00AtanDown ^ 2) = (q11EdgeS003G002082P00AtanDown * q11EdgeS003G002082P00AtanDown) := pow_two q11EdgeS003G002082P00AtanDown
  have hBridge8 : (q11EdgeS003G002082P00AtanDown ^ 2) = N3.frac (759167892375380289169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082P00AtanDown ^ 2)) = N3.frac (-759167892375380289169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (759167892375380289169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082P00AtanH1 = N3.frac (37419101424263451510525659665491589522376688261665796064637675638168047261629323611127019081723) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_ecdb653b63a93305
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082P00AtanH2 = N3.frac (296803145471327853710020752286566901314795399580589300957379468293043253) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_c9f7c8978a8d84bd
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-759167892375380289169 : Int) * (296803145471327853710020752286566901314795399580589300957379468293043253 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-225323418397851363715216656313718893854447653280705847118199865900919157997138719142164426757 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G002082P00AtanDown ^ 2)) * q11EdgeS003G002082P00AtanH2) = N3.frac (-225323418397851363715216656313718893854447653280705847118199865900919157997138719142164426757) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-225323418397851363715216656313718893854447653280705847118199865900919157997138719142164426757 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37419101424263451510525659665491589522376688261665796064637675638168047261629323611127019081723 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G002082P00AtanDown ^ 2)) * q11EdgeS003G002082P00AtanH2)) = N3.frac (37419101424263451510525659665491589522376688261665796064637675638168047261629323611127019081723) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37419101424263451510525659665491589522376688261665796064637675638168047261629323611127019081723 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37419101424263451510525659665491589522376688261665796064637675638168047261629323611127019081723 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G002082P00AtanDown ^ 2)) * q11EdgeS003G002082P00AtanH2)) = q11EdgeS003G002082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082P00AtanDown ^ 2) 1 4 q11EdgeS003G002082P00AtanH2 q11EdgeS003G002082P00AtanH1 q11EdgeS003G002082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f3e2108016ca69ac : q11EdgeS003G002082P00AtanH0 = N3.frac (8504589586543840729160205486646331557528722325817176115384850735934576057062229618748670434907764378095383213568061653) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G002082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P00AtanH0_exact : hsum (-q11EdgeS003G002082P00AtanDown ^ 2) 0 6 = q11EdgeS003G002082P00AtanH0 := by
  have hBridge1 : q11EdgeS003G002082P00AtanDown = N3.frac (27553001513) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27553001513 : Int) * (27553001513 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (759167892375380289169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G002082P00AtanDown * q11EdgeS003G002082P00AtanDown) = N3.frac (759167892375380289169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P00AtanDown ^ 2) = (q11EdgeS003G002082P00AtanDown * q11EdgeS003G002082P00AtanDown) := pow_two q11EdgeS003G002082P00AtanDown
  have hBridge8 : (q11EdgeS003G002082P00AtanDown ^ 2) = N3.frac (759167892375380289169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082P00AtanDown ^ 2)) = N3.frac (-759167892375380289169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (759167892375380289169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082P00AtanH0 = N3.frac (8504589586543840729160205486646331557528722325817176115384850735934576057062229618748670434907764378095383213568061653) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_f3e2108016ca69ac
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082P00AtanH1 = N3.frac (37419101424263451510525659665491589522376688261665796064637675638168047261629323611127019081723) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_ecdb653b63a93305
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-759167892375380289169 : Int) * (37419101424263451510525659665491589522376688261665796064637675638168047261629323611127019081723 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-28407380362838675248974135041019807133858709942997178642701554422388064077635054285731600915750165366802160582758187 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G002082P00AtanDown ^ 2)) * q11EdgeS003G002082P00AtanH1) = N3.frac (-28407380362838675248974135041019807133858709942997178642701554422388064077635054285731600915750165366802160582758187) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-28407380362838675248974135041019807133858709942997178642701554422388064077635054285731600915750165366802160582758187 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8504589586543840729160205486646331557528722325817176115384850735934576057062229618748670434907764378095383213568061653 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G002082P00AtanDown ^ 2)) * q11EdgeS003G002082P00AtanH1)) = N3.frac (8504589586543840729160205486646331557528722325817176115384850735934576057062229618748670434907764378095383213568061653) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8504589586543840729160205486646331557528722325817176115384850735934576057062229618748670434907764378095383213568061653 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8504589586543840729160205486646331557528722325817176115384850735934576057062229618748670434907764378095383213568061653 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G002082P00AtanDown ^ 2)) * q11EdgeS003G002082P00AtanH1)) = q11EdgeS003G002082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082P00AtanDown ^ 2) 0 5 q11EdgeS003G002082P00AtanH1 q11EdgeS003G002082P00AtanH0 q11EdgeS003G002082P00AtanH1_exact hBridge33
theorem q11EdgeS003G002082P00AtanP0_exact : (q11EdgeS003G002082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G002082P00AtanP0 := by
  have hBridge1 : q11EdgeS003G002082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G002082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_dc80b52b8e9ddebb : q11EdgeS003G002082P00AtanP1 = N3.frac (759167892375380289169) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G002082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P00AtanP1_exact : (q11EdgeS003G002082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G002082P00AtanP1 := by
  have hBridge1 : q11EdgeS003G002082P00AtanP1 = N3.frac (759167892375380289169) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_dc80b52b8e9ddebb
  have hBridge2 : q11EdgeS003G002082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G002082P00AtanDown = N3.frac (27553001513) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27553001513 : Int) * (27553001513 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (759167892375380289169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G002082P00AtanDown * q11EdgeS003G002082P00AtanDown) = N3.frac (759167892375380289169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P00AtanDown ^ 2) = (q11EdgeS003G002082P00AtanDown * q11EdgeS003G002082P00AtanDown) := pow_two q11EdgeS003G002082P00AtanDown
  have hBridge10 : (q11EdgeS003G002082P00AtanDown ^ 2) = N3.frac (759167892375380289169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (759167892375380289169 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (759167892375380289169 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082P00AtanP0 * (q11EdgeS003G002082P00AtanDown ^ 2)) = N3.frac (759167892375380289169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (759167892375380289169 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (759167892375380289169 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082P00AtanP0 * (q11EdgeS003G002082P00AtanDown ^ 2)) = q11EdgeS003G002082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P00AtanDown ^ 2) 0 q11EdgeS003G002082P00AtanP0 q11EdgeS003G002082P00AtanP1 q11EdgeS003G002082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4923319b75fd7e8a : q11EdgeS003G002082P00AtanP2 = N3.frac (576335888813676989794470684992602058710561) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G002082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P00AtanP2_exact : (q11EdgeS003G002082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G002082P00AtanP2 := by
  have hBridge1 : q11EdgeS003G002082P00AtanP2 = N3.frac (576335888813676989794470684992602058710561) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_4923319b75fd7e8a
  have hBridge2 : q11EdgeS003G002082P00AtanP1 = N3.frac (759167892375380289169) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_dc80b52b8e9ddebb
  have hBridge3 : q11EdgeS003G002082P00AtanDown = N3.frac (27553001513) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27553001513 : Int) * (27553001513 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (759167892375380289169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G002082P00AtanDown * q11EdgeS003G002082P00AtanDown) = N3.frac (759167892375380289169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P00AtanDown ^ 2) = (q11EdgeS003G002082P00AtanDown * q11EdgeS003G002082P00AtanDown) := pow_two q11EdgeS003G002082P00AtanDown
  have hBridge10 : (q11EdgeS003G002082P00AtanDown ^ 2) = N3.frac (759167892375380289169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (759167892375380289169 : Int) * (759167892375380289169 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (576335888813676989794470684992602058710561 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082P00AtanP1 * (q11EdgeS003G002082P00AtanDown ^ 2)) = N3.frac (576335888813676989794470684992602058710561) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (576335888813676989794470684992602058710561 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (576335888813676989794470684992602058710561 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082P00AtanP1 * (q11EdgeS003G002082P00AtanDown ^ 2)) = q11EdgeS003G002082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P00AtanDown ^ 2) 1 q11EdgeS003G002082P00AtanP1 q11EdgeS003G002082P00AtanP2 q11EdgeS003G002082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2d1aad08068c57c3 : q11EdgeS003G002082P00AtanP3 = N3.frac (437535702010970673712524523972839608115973301931927103454213809) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G002082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P00AtanP3_exact : (q11EdgeS003G002082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G002082P00AtanP3 := by
  have hBridge1 : q11EdgeS003G002082P00AtanP3 = N3.frac (437535702010970673712524523972839608115973301931927103454213809) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_2d1aad08068c57c3
  have hBridge2 : q11EdgeS003G002082P00AtanP2 = N3.frac (576335888813676989794470684992602058710561) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_4923319b75fd7e8a
  have hBridge3 : q11EdgeS003G002082P00AtanDown = N3.frac (27553001513) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27553001513 : Int) * (27553001513 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (759167892375380289169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G002082P00AtanDown * q11EdgeS003G002082P00AtanDown) = N3.frac (759167892375380289169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P00AtanDown ^ 2) = (q11EdgeS003G002082P00AtanDown * q11EdgeS003G002082P00AtanDown) := pow_two q11EdgeS003G002082P00AtanDown
  have hBridge10 : (q11EdgeS003G002082P00AtanDown ^ 2) = N3.frac (759167892375380289169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (576335888813676989794470684992602058710561 : Int) * (759167892375380289169 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (437535702010970673712524523972839608115973301931927103454213809 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082P00AtanP2 * (q11EdgeS003G002082P00AtanDown ^ 2)) = N3.frac (437535702010970673712524523972839608115973301931927103454213809) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (437535702010970673712524523972839608115973301931927103454213809 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (437535702010970673712524523972839608115973301931927103454213809 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082P00AtanP2 * (q11EdgeS003G002082P00AtanDown ^ 2)) = q11EdgeS003G002082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P00AtanDown ^ 2) 2 q11EdgeS003G002082P00AtanP2 q11EdgeS003G002082P00AtanP3 q11EdgeS003G002082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1a86e3338f0a0dbd : q11EdgeS003G002082P00AtanP4 = N3.frac (332163056734651045578796643171350313133438147952571323994091958343891986373972934721) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G002082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P00AtanP4_exact : (q11EdgeS003G002082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G002082P00AtanP4 := by
  have hBridge1 : q11EdgeS003G002082P00AtanP4 = N3.frac (332163056734651045578796643171350313133438147952571323994091958343891986373972934721) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_1a86e3338f0a0dbd
  have hBridge2 : q11EdgeS003G002082P00AtanP3 = N3.frac (437535702010970673712524523972839608115973301931927103454213809) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_2d1aad08068c57c3
  have hBridge3 : q11EdgeS003G002082P00AtanDown = N3.frac (27553001513) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27553001513 : Int) * (27553001513 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (759167892375380289169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G002082P00AtanDown * q11EdgeS003G002082P00AtanDown) = N3.frac (759167892375380289169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P00AtanDown ^ 2) = (q11EdgeS003G002082P00AtanDown * q11EdgeS003G002082P00AtanDown) := pow_two q11EdgeS003G002082P00AtanDown
  have hBridge10 : (q11EdgeS003G002082P00AtanDown ^ 2) = N3.frac (759167892375380289169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (437535702010970673712524523972839608115973301931927103454213809 : Int) * (759167892375380289169 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (332163056734651045578796643171350313133438147952571323994091958343891986373972934721 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082P00AtanP3 * (q11EdgeS003G002082P00AtanDown ^ 2)) = N3.frac (332163056734651045578796643171350313133438147952571323994091958343891986373972934721) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (332163056734651045578796643171350313133438147952571323994091958343891986373972934721 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (332163056734651045578796643171350313133438147952571323994091958343891986373972934721 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082P00AtanP3 * (q11EdgeS003G002082P00AtanDown ^ 2)) = q11EdgeS003G002082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P00AtanDown ^ 2) 3 q11EdgeS003G002082P00AtanP3 q11EdgeS003G002082P00AtanP4 q11EdgeS003G002082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c5e706e096d8fa6f : q11EdgeS003G002082P00AtanP5 = N3.frac (252167527706208901915963229884747094903760143253766398477855841368083717741929432707158946142948540336849) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G002082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P00AtanP5_exact : (q11EdgeS003G002082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G002082P00AtanP5 := by
  have hBridge1 : q11EdgeS003G002082P00AtanP5 = N3.frac (252167527706208901915963229884747094903760143253766398477855841368083717741929432707158946142948540336849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_c5e706e096d8fa6f
  have hBridge2 : q11EdgeS003G002082P00AtanP4 = N3.frac (332163056734651045578796643171350313133438147952571323994091958343891986373972934721) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_1a86e3338f0a0dbd
  have hBridge3 : q11EdgeS003G002082P00AtanDown = N3.frac (27553001513) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27553001513 : Int) * (27553001513 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (759167892375380289169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G002082P00AtanDown * q11EdgeS003G002082P00AtanDown) = N3.frac (759167892375380289169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P00AtanDown ^ 2) = (q11EdgeS003G002082P00AtanDown * q11EdgeS003G002082P00AtanDown) := pow_two q11EdgeS003G002082P00AtanDown
  have hBridge10 : (q11EdgeS003G002082P00AtanDown ^ 2) = N3.frac (759167892375380289169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (332163056734651045578796643171350313133438147952571323994091958343891986373972934721 : Int) * (759167892375380289169 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (252167527706208901915963229884747094903760143253766398477855841368083717741929432707158946142948540336849 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082P00AtanP4 * (q11EdgeS003G002082P00AtanDown ^ 2)) = N3.frac (252167527706208901915963229884747094903760143253766398477855841368083717741929432707158946142948540336849) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (252167527706208901915963229884747094903760143253766398477855841368083717741929432707158946142948540336849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (252167527706208901915963229884747094903760143253766398477855841368083717741929432707158946142948540336849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082P00AtanP4 * (q11EdgeS003G002082P00AtanDown ^ 2)) = q11EdgeS003G002082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P00AtanDown ^ 2) 4 q11EdgeS003G002082P00AtanP4 q11EdgeS003G002082P00AtanP5 q11EdgeS003G002082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_44ac592b156822c2 : q11EdgeS003G002082P00AtanP6 = N3.frac (191437490534232926848565083259051090362519117854986026592881522980287719253510625974415756617889225731587945534240838286288481) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS003G002082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P00AtanP6_exact : (q11EdgeS003G002082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G002082P00AtanP6 := by
  have hBridge1 : q11EdgeS003G002082P00AtanP6 = N3.frac (191437490534232926848565083259051090362519117854986026592881522980287719253510625974415756617889225731587945534240838286288481) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_44ac592b156822c2
  have hBridge2 : q11EdgeS003G002082P00AtanP5 = N3.frac (252167527706208901915963229884747094903760143253766398477855841368083717741929432707158946142948540336849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_c5e706e096d8fa6f
  have hBridge3 : q11EdgeS003G002082P00AtanDown = N3.frac (27553001513) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27553001513 : Int) * (27553001513 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (759167892375380289169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G002082P00AtanDown * q11EdgeS003G002082P00AtanDown) = N3.frac (759167892375380289169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P00AtanDown ^ 2) = (q11EdgeS003G002082P00AtanDown * q11EdgeS003G002082P00AtanDown) := pow_two q11EdgeS003G002082P00AtanDown
  have hBridge10 : (q11EdgeS003G002082P00AtanDown ^ 2) = N3.frac (759167892375380289169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (252167527706208901915963229884747094903760143253766398477855841368083717741929432707158946142948540336849 : Int) * (759167892375380289169 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (191437490534232926848565083259051090362519117854986026592881522980287719253510625974415756617889225731587945534240838286288481 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082P00AtanP5 * (q11EdgeS003G002082P00AtanDown ^ 2)) = N3.frac (191437490534232926848565083259051090362519117854986026592881522980287719253510625974415756617889225731587945534240838286288481) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (191437490534232926848565083259051090362519117854986026592881522980287719253510625974415756617889225731587945534240838286288481 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (191437490534232926848565083259051090362519117854986026592881522980287719253510625974415756617889225731587945534240838286288481 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082P00AtanP5 * (q11EdgeS003G002082P00AtanDown ^ 2)) = q11EdgeS003G002082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P00AtanDown ^ 2) 5 q11EdgeS003G002082P00AtanP5 q11EdgeS003G002082P00AtanP6 q11EdgeS003G002082P00AtanP5_exact hBridge19
def q11EdgeS003G002082P00AtanSeries : QI := ⟨((230168188215348639487031543962562354760689283339745461581987059668339130054971216929530823478950800537265492264418123207935541415801000424060812913247407 : Rat) / (45045 * 2 ^ 494)), ((230168188217480581823370562231260637199155598998992347515466471655229213653650398210205703455880090348825976301586114735706532725757545525673855511984977 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS003G002082P00AtanShifted : QI := ⟨((230168188215348639487031543962562354760689283339745461581987059668339130054971216929530823478950800537265492264418123207935541415801000424060812913247407 : Rat) / (45045 * 2 ^ 494)), ((230168188217480581823370562231260637199155598998992347515466471655229213653650398210205703455880090348825976301586114735706532725757545525673855511984977 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS003G002082P00AtanPositive : QI := ⟨((64636160653438035268495670049146802362367024959142135184373846376178116163019356441686419980473085562152238421641892075841746944233428847917291810220214996765509008563 : Rat) / (859165191650390625 * 2 ^ 494)), ((64636160653478698841719900627348840957070569591237173097338868574134265329104731363348823341322322221727776903390846497591950284665431572176276639087159166063453291341 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS003G002082P00AtanValue : QI := ⟨((808631864621 : Rat) / 549755813888), ((404315932311 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_5a4e1b17d18f40b6 : q11EdgeS003G002082P00AtanSeries.lo = N3.frac (230168188215348639487031543962562354760689283339745461581987059668339130054971216929530823478950800537265492264418123207935541415801000424060812913247407) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G002082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_db0cdb888d4dd0a5 : q11EdgeS003G002082P00AtanSeries.hi = N3.frac (230168188217480581823370562231260637199155598998992347515466471655229213653650398210205703455880090348825976301586114735706532725757545525673855511984977) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G002082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P00AtanSeries_exact : atser q11EdgeS003G002082P00AtanRatio = q11EdgeS003G002082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G002082P00AtanRatio q11EdgeS003G002082P00AtanDown q11EdgeS003G002082P00AtanUp q11EdgeS003G002082P00AtanH0 q11EdgeS003G002082P00AtanP6 q11EdgeS003G002082P00AtanSeries
    q11EdgeS003G002082P00AtanDown_exact q11EdgeS003G002082P00AtanUp_exact q11EdgeS003G002082P00AtanH0_exact q11EdgeS003G002082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082P00AtanDown = N3.frac (27553001513) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G002082P00AtanUp = N3.frac (110212006053) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G002082P00AtanH0 = N3.frac (8504589586543840729160205486646331557528722325817176115384850735934576057062229618748670434907764378095383213568061653) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_f3e2108016ca69ac
  have hBridge7 : q11EdgeS003G002082P00AtanP6 = N3.frac (191437490534232926848565083259051090362519117854986026592881522980287719253510625974415756617889225731587945534240838286288481) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_44ac592b156822c2
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (27553001513 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27553001513 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G002082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (27553001513 : Int) * (8504589586543840729160205486646331557528722325817176115384850735934576057062229618748670434907764378095383213568061653 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (234326969745486488051382164992957274700488532784197532468586254904484537569249187020535529659751999925109597741755604853586280989 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G002082P00AtanDown * q11EdgeS003G002082P00AtanH0) = N3.frac (234326969745486488051382164992957274700488532784197532468586254904484537569249187020535529659751999925109597741755604853586280989) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (27553001513 : Int) * (191437490534232926848565083259051090362519117854986026592881522980287719253510625974415756617889225731587945534240838286288481 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (5274677466334643011752932060915605663702788972749855305307522837705611797767297508034654441383741599448841195197499410608494844147471753 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G002082P00AtanDown * q11EdgeS003G002082P00AtanP6) = N3.frac (5274677466334643011752932060915605663702788972749855305307522837705611797767297508034654441383741599448841195197499410608494844147471753) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (5274677466334643011752932060915605663702788972749855305307522837705611797767297508034654441383741599448841195197499410608494844147471753 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (5274677466334643011752932060915605663702788972749855305307522837705611797767297508034654441383741599448841195197499410608494844147471753 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G002082P00AtanDown * q11EdgeS003G002082P00AtanP6) / (13 : Rat)) = N3.frac (5274677466334643011752932060915605663702788972749855305307522837705611797767297508034654441383741599448841195197499410608494844147471753) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((234326969745486488051382164992957274700488532784197532468586254904484537569249187020535529659751999925109597741755604853586280989 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (5274677466334643011752932060915605663702788972749855305307522837705611797767297508034654441383741599448841195197499410608494844147471753 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (230168188215348639487031543962562354760689283339745461581987059668339130054971216929530823478950800537265492264418123207935541415801000424060812913247407 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G002082P00AtanDown * q11EdgeS003G002082P00AtanH0) - ((q11EdgeS003G002082P00AtanDown * q11EdgeS003G002082P00AtanP6) / (13 : Rat))) = N3.frac (230168188215348639487031543962562354760689283339745461581987059668339130054971216929530823478950800537265492264418123207935541415801000424060812913247407) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((234326969745486488051382164992957274700488532784197532468586254904484537569249187020535529659751999925109597741755604853586280989 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (5274677466334643011752932060915605663702788972749855305307522837705611797767297508034654441383741599448841195197499410608494844147471753 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (230168188215385193001873243038633802579871428486994921909568216165604911188236516819289350850681480692544281593702303677418260086716517293330754892495697 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G002082P00AtanDown * q11EdgeS003G002082P00AtanH0) + ((q11EdgeS003G002082P00AtanDown * q11EdgeS003G002082P00AtanP6) / (13 : Rat))) = N3.frac (230168188215385193001873243038633802579871428486994921909568216165604911188236516819289350850681480692544281593702303677418260086716517293330754892495697) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((110212006053 : Int) * 274877906944 - (27553001513 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS003G002082P00AtanUp - q11EdgeS003G002082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((230168188215385193001873243038633802579871428486994921909568216165604911188236516819289350850681480692544281593702303677418260086716517293330754892495697 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (230168188217480581823370562231260637199155598998992347515466471655229213653650398210205703455880090348825976301586114735706532725757545525673855511984977 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G002082P00AtanDown * q11EdgeS003G002082P00AtanH0) + ((q11EdgeS003G002082P00AtanDown * q11EdgeS003G002082P00AtanP6) / (13 : Rat))) + (q11EdgeS003G002082P00AtanUp - q11EdgeS003G002082P00AtanDown)) = N3.frac (230168188217480581823370562231260637199155598998992347515466471655229213653650398210205703455880090348825976301586114735706532725757545525673855511984977) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G002082P00AtanSeries.lo = N3.frac (230168188215348639487031543962562354760689283339745461581987059668339130054971216929530823478950800537265492264418123207935541415801000424060812913247407) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5a4e1b17d18f40b6
  have hBridge52 : q11EdgeS003G002082P00AtanSeries.hi = N3.frac (230168188217480581823370562231260637199155598998992347515466471655229213653650398210205703455880090348825976301586114735706532725757545525673855511984977) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_db0cdb888d4dd0a5
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (230168188215348639487031543962562354760689283339745461581987059668339130054971216929530823478950800537265492264418123207935541415801000424060812913247407 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (230168188215348639487031543962562354760689283339745461581987059668339130054971216929530823478950800537265492264418123207935541415801000424060812913247407 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G002082P00AtanDown * q11EdgeS003G002082P00AtanH0) - ((q11EdgeS003G002082P00AtanDown * q11EdgeS003G002082P00AtanP6) / (13 : Rat))) = q11EdgeS003G002082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (230168188217480581823370562231260637199155598998992347515466471655229213653650398210205703455880090348825976301586114735706532725757545525673855511984977 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (230168188217480581823370562231260637199155598998992347515466471655229213653650398210205703455880090348825976301586114735706532725757545525673855511984977 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G002082P00AtanDown * q11EdgeS003G002082P00AtanH0) + ((q11EdgeS003G002082P00AtanDown * q11EdgeS003G002082P00AtanP6) / (13 : Rat))) + (q11EdgeS003G002082P00AtanUp - q11EdgeS003G002082P00AtanDown)) = q11EdgeS003G002082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_12e69301bfd14751 : q11EdgeS003G002082P00AtanShifted.lo = N3.frac (230168188215348639487031543962562354760689283339745461581987059668339130054971216929530823478950800537265492264418123207935541415801000424060812913247407) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G002082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fda24064aa119658 : q11EdgeS003G002082P00AtanShifted.hi = N3.frac (230168188217480581823370562231260637199155598998992347515466471655229213653650398210205703455880090348825976301586114735706532725757545525673855511984977) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G002082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P00AtanShifted_exact : atanS q11EdgeS003G002082P00AtanReduced = q11EdgeS003G002082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G002082P00AtanReduced q11EdgeS003G002082P00AtanRatio q11EdgeS003G002082P00AtanIndex q11EdgeS003G002082P00AtanSeries q11EdgeS003G002082P00AtanShifted
    q11EdgeS003G002082P00AtanIndex_exact q11EdgeS003G002082P00AtanRatio_exact q11EdgeS003G002082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082P00AtanSeries.lo = N3.frac (230168188215348639487031543962562354760689283339745461581987059668339130054971216929530823478950800537265492264418123207935541415801000424060812913247407) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5a4e1b17d18f40b6
  have hBridge5 : q11EdgeS003G002082P00AtanSeries.hi = N3.frac (230168188217480581823370562231260637199155598998992347515466471655229213653650398210205703455880090348825976301586114735706532725757545525673855511984977) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_db0cdb888d4dd0a5
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (230168188215348639487031543962562354760689283339745461581987059668339130054971216929530823478950800537265492264418123207935541415801000424060812913247407 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (230168188215348639487031543962562354760689283339745461581987059668339130054971216929530823478950800537265492264418123207935541415801000424060812913247407 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G002082P00AtanSeries.lo) = N3.frac (230168188215348639487031543962562354760689283339745461581987059668339130054971216929530823478950800537265492264418123207935541415801000424060812913247407) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (230168188217480581823370562231260637199155598998992347515466471655229213653650398210205703455880090348825976301586114735706532725757545525673855511984977 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (230168188217480581823370562231260637199155598998992347515466471655229213653650398210205703455880090348825976301586114735706532725757545525673855511984977 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G002082P00AtanSeries.hi) = N3.frac (230168188217480581823370562231260637199155598998992347515466471655229213653650398210205703455880090348825976301586114735706532725757545525673855511984977) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G002082P00AtanShifted.lo = N3.frac (230168188215348639487031543962562354760689283339745461581987059668339130054971216929530823478950800537265492264418123207935541415801000424060812913247407) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_12e69301bfd14751
  have hBridge17 : q11EdgeS003G002082P00AtanShifted.hi = N3.frac (230168188217480581823370562231260637199155598998992347515466471655229213653650398210205703455880090348825976301586114735706532725757545525673855511984977) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fda24064aa119658
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (230168188215348639487031543962562354760689283339745461581987059668339130054971216929530823478950800537265492264418123207935541415801000424060812913247407 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (230168188215348639487031543962562354760689283339745461581987059668339130054971216929530823478950800537265492264418123207935541415801000424060812913247407 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G002082P00AtanSeries.lo) = q11EdgeS003G002082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (230168188217480581823370562231260637199155598998992347515466471655229213653650398210205703455880090348825976301586114735706532725757545525673855511984977 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (230168188217480581823370562231260637199155598998992347515466471655229213653650398210205703455880090348825976301586114735706532725757545525673855511984977 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G002082P00AtanSeries.hi) = q11EdgeS003G002082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G002082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_043a35bb5c7fdd3f : q11EdgeS003G002082P00AtanPositive.lo = N3.frac (64636160653438035268495670049146802362367024959142135184373846376178116163019356441686419980473085562152238421641892075841746944233428847917291810220214996765509008563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G002082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f943c0000b1b9ddf : q11EdgeS003G002082P00AtanPositive.hi = N3.frac (64636160653478698841719900627348840957070569591237173097338868574134265329104731363348823341322322221727776903390846497591950284665431572176276639087159166063453291341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G002082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P00AtanPositive_exact : atanP q11EdgeS003G002082P00AtanMagnitude = q11EdgeS003G002082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G002082P00AtanMagnitude q11EdgeS003G002082P00AtanReduced q11EdgeS003G002082P00AtanShifted q11EdgeS003G002082P00AtanPositive
    q11EdgeS003G002082P00AtanReduced_exact q11EdgeS003G002082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082P00AtanMagnitude = N3.frac (10764231109785653697159) (1078976769550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1078976769550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1078976769549999999999 rfl
  have hInt7 : (1 : Int) * 1078976769550000000000 < (10764231109785653697159 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9685254340235653697158 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G002082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G002082P00AtanShifted.lo = N3.frac (230168188215348639487031543962562354760689283339745461581987059668339130054971216929530823478950800537265492264418123207935541415801000424060812913247407) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_12e69301bfd14751
  have hBridge24 : q11EdgeS003G002082P00AtanShifted.hi = N3.frac (230168188217480581823370562231260637199155598998992347515466471655229213653650398210205703455880090348825976301586114735706532725757545525673855511984977) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fda24064aa119658
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (230168188217480581823370562231260637199155598998992347515466471655229213653650398210205703455880090348825976301586114735706532725757545525673855511984977 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (64636160653438035268495670049146802362367024959142135184373846376178116163019356441686419980473085562152238421641892075841746944233428847917291810220214996765509008563 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G002082P00AtanShifted.hi) = N3.frac (64636160653438035268495670049146802362367024959142135184373846376178116163019356441686419980473085562152238421641892075841746944233428847917291810220214996765509008563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (230168188215348639487031543962562354760689283339745461581987059668339130054971216929530823478950800537265492264418123207935541415801000424060812913247407 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (64636160653478698841719900627348840957070569591237173097338868574134265329104731363348823341322322221727776903390846497591950284665431572176276639087159166063453291341 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G002082P00AtanShifted.lo) = N3.frac (64636160653478698841719900627348840957070569591237173097338868574134265329104731363348823341322322221727776903390846497591950284665431572176276639087159166063453291341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G002082P00AtanPositive.lo = N3.frac (64636160653438035268495670049146802362367024959142135184373846376178116163019356441686419980473085562152238421641892075841746944233428847917291810220214996765509008563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_043a35bb5c7fdd3f
  have hBridge46 : q11EdgeS003G002082P00AtanPositive.hi = N3.frac (64636160653478698841719900627348840957070569591237173097338868574134265329104731363348823341322322221727776903390846497591950284665431572176276639087159166063453291341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f943c0000b1b9ddf
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (64636160653438035268495670049146802362367024959142135184373846376178116163019356441686419980473085562152238421641892075841746944233428847917291810220214996765509008563 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (64636160653438035268495670049146802362367024959142135184373846376178116163019356441686419980473085562152238421641892075841746944233428847917291810220214996765509008563 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G002082P00AtanShifted.hi) = q11EdgeS003G002082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (64636160653478698841719900627348840957070569591237173097338868574134265329104731363348823341322322221727776903390846497591950284665431572176276639087159166063453291341 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (64636160653478698841719900627348840957070569591237173097338868574134265329104731363348823341322322221727776903390846497591950284665431572176276639087159166063453291341 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G002082P00AtanShifted.lo) = q11EdgeS003G002082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G002082P00AtanValue_exact : atanI q11EdgeS003G002082P00AtanArgument = q11EdgeS003G002082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G002082P00AtanArgument q11EdgeS003G002082P00AtanMagnitude q11EdgeS003G002082P00AtanPositive q11EdgeS003G002082P00AtanValue
    q11EdgeS003G002082P00AtanMagnitude_exact q11EdgeS003G002082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082P00AtanArgument = N3.frac (10764231109785653697159) (1078976769550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1078976769550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1078976769549999999999 rfl
  have hInt7 : (0 : Int) * 1078976769550000000000 ≤ (10764231109785653697159 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10764231109785653697159 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G002082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G002082P00AtanPositive.lo = N3.frac (64636160653438035268495670049146802362367024959142135184373846376178116163019356441686419980473085562152238421641892075841746944233428847917291810220214996765509008563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_043a35bb5c7fdd3f
  have hBridge10 : q11EdgeS003G002082P00AtanPositive.hi = N3.frac (64636160653478698841719900627348840957070569591237173097338868574134265329104731363348823341322322221727776903390846497591950284665431572176276639087159166063453291341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f943c0000b1b9ddf
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1617263729242 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (64636160653438035268495670049146802362367024959142135184373846376178116163019356441686419980473085562152238421641892075841746944233428847917291810220214996765509008563 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4575308527397595401703515477838197778486138662582467357859872410703957501168206859404077465530533810651581140760013222244712074973504982699957759131384978296052645888 rfl
  have hInt13 : (64636160653438035268495670049146802362367024959142135184373846376178116163019356441686419980473085562152238421641892075841746944233428847917291810220214996765509008563 : Int) * 1099511627776 < ((1617263729242 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 39368180050409863992853999277172169797278112380024915607905979228772564366061900127570668913374152389627920144353662192856992320174476520931867546468615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS003G002082P00AtanPositive.lo) = N3.frac (1617263729242) 1099511627776 := root129_rdn_cert (1617263729242 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1617263729244 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (64636160653478698841719900627348840957070569591237173097338868574134265329104731363348823341322322221727776903390846497591950284665431572176276639087159166063453291341 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5341891536552467691223119386897720794604076436580455818832890642422989538215703100066640383578940909892623500245231504526998073488416059850709757226226466087675887615 rfl
  have hInt17 : (64636160653478698841719900627348840957070569591237173097338868574134265329104731363348823341322322221727776903390846497591950284665431572176276639087159166063453291341 : Int) * 1099511627776 ≤ (1617263729244 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 38601597041254991703334395368112646781160174606026927146932960997053532329014403886908105995325745290386877784868443910574706321659565443781115548373773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS003G002082P00AtanPositive.hi) = N3.frac (1617263729244) 1099511627776 := root129_rup_cert (1617263729244 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G002082P00AtanValue.lo = N3.frac (808631864621) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G002082P00AtanValue.hi = N3.frac (404315932311) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1617263729242 : Int) * 549755813888 = (808631864621 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G002082P00AtanPositive.lo) = q11EdgeS003G002082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1617263729244 : Int) * 274877906944 = (404315932311 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G002082P00AtanPositive.hi) = q11EdgeS003G002082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G002082P00 : EV := ⟨⟨((-210254292489 : Rat) / 1099511627776), ((-210254292485 : Rat) / 1099511627776)⟩, ⟨((838870925819 : Rat) / 1099511627776), ((209717731455 : Rat) / 274877906944)⟩, ⟨((808631864621 : Rat) / 549755813888), ((404315932311 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS003G002082P00AtU_exact : edge q11EdgeS003G002082P00U q11EdgeS003G002082Y = q11EdgeS003G002082P00 := by
  refine q11Edge082_exact q11EdgeS003G002082P00U q11EdgeS003G002082Y q11EdgeS003G002082P00LogArgument q11EdgeS003G002082P00AtanArgument q11EdgeS003G002082P00LogValue q11EdgeS003G002082P00AtanValue q11EdgeS003G002082P00
    q11EdgeS003G002082P00LogArgument_exact q11EdgeS003G002082P00AtanArgument_exact q11EdgeS003G002082P00LogValue_exact q11EdgeS003G002082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082P00U = N3.frac (10764231109785653697159) (5044400025523104205000) := rfl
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
  have hInt18 : (0 : Int) * 5044400025523104205000 ≤ (10764231109785653697159 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10764231109785653697159 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G002082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1008880005104620841 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008880005104620840 rfl
  have hInt22 : (0 : Int) * 1008880005104620841 ≤ (215795353910000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 215795353910000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G002082P00LogValue.lo = N3.frac (838870925819) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G002082P00LogValue.hi = N3.frac (209717731455) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (838870925819 : Int) * (1099511627776 : Int) = (838870925819 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P00LogValue.lo) = N3.frac (838870925819) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (209717731455 : Int) * (274877906944 : Int) = (209717731455 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P00LogValue.hi) = N3.frac (209717731455) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G002082P00AtanValue.lo = N3.frac (808631864621) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G002082P00AtanValue.hi = N3.frac (404315932311) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((838870925819 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-260640701957 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P00LogValue.lo) - (1 : Rat)) = N3.frac (-260640701957) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5546376483216204250336020398080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (10764231109785653697159 : Int) * (-260640701957 : Int) * (5546376483216204250336020398080000 : Int) = (-2805596752481909911435634056640163 : Int) * 5044400025523104205000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G002082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P00LogValue.lo) - (1 : Rat))) = N3.frac (-2805596752481909911435634056640163) (5546376483216204250336020398080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1008880005104620841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4333106627512659570575015936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (215795353910000000 : Int) * (808631864621 : Int) * (4333106627512659570575015936 : Int) = (1363273432881186742328984375 : Int) * 1008880005104620841 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G002082Y * q11EdgeS003G002082P00AtanValue.lo) = N3.frac (1363273432881186742328984375) (4333106627512659570575015936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5546376483216204250336020398080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4333106627512659570575015936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5546376483216204250336020398080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2805596752481909911435634056640163 : Int) * 4333106627512659570575015936 + (1363273432881186742328984375 : Int) * 5546376483216204250336020398080000) * (5546376483216204250336020398080000 : Int) = (-1060606758393990881254534056640163 : Int) * 5546376483216204250336020398080000 * 4333106627512659570575015936 := rfl
  have hBridge57 : ((q11EdgeS003G002082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082P00AtanValue.lo)) = N3.frac (-1060606758393990881254534056640163) (5546376483216204250336020398080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((209717731455 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-65160175489 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P00LogValue.hi) - (1 : Rat)) = N3.frac (-65160175489) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1386594120804051062584005099520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (10764231109785653697159 : Int) * (-65160175489 : Int) * (1386594120804051062584005099520000 : Int) = (-701399188117786420081462100735751 : Int) * 5044400025523104205000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS003G002082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P00LogValue.hi) - (1 : Rat))) = N3.frac (-701399188117786420081462100735751) (1386594120804051062584005099520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1008880005104620841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2166553313756329785287507968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (215795353910000000 : Int) * (404315932311 : Int) * (2166553313756329785287507968 : Int) = (681636716441436321765703125 : Int) * 1008880005104620841 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS003G002082Y * q11EdgeS003G002082P00AtanValue.hi) = N3.frac (681636716441436321765703125) (2166553313756329785287507968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1386594120804051062584005099520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2166553313756329785287507968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1386594120804051062584005099520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-701399188117786420081462100735751 : Int) * 2166553313756329785287507968 + (681636716441436321765703125 : Int) * 1386594120804051062584005099520000) * (1386594120804051062584005099520000 : Int) = (-265151689595267174151412100735751 : Int) * 1386594120804051062584005099520000 * 2166553313756329785287507968 := rfl
  have hBridge77 : ((q11EdgeS003G002082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082P00AtanValue.hi)) = N3.frac (-265151689595267174151412100735751) (1386594120804051062584005099520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5546376483216204250336020398080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-210254292489 : Int) * 5546376483216204250336020398080000 ≤ (-1060606758393990881254534056640163 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4247342489441143713328332393152512 rfl
  have hInt80 : (-1060606758393990881254534056640163 : Int) * 1099511627776 < ((-210254292489 : Int)+1) * 5546376483216204250336020398080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1299033993775060537007688004927487 rfl
  have hBridge81 : (rdn ((q11EdgeS003G002082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082P00AtanValue.lo))) = N3.frac (-210254292489) 1099511627776 := root129_rdn_cert (-210254292489 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1386594120804051062584005099520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-210254292485 : Int)-1) * 1386594120804051062584005099520000 < (-265151689595267174151412100735751 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 454076329377708770844348958900223 rfl
  have hInt84 : (-265151689595267174151412100735751 : Int) * 1099511627776 ≤ (-210254292485 : Int) * 1386594120804051062584005099520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 932517791426342291739656140619776 rfl
  have hBridge85 : (rup ((q11EdgeS003G002082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082P00AtanValue.hi))) = N3.frac (-210254292485) 1099511627776 := root129_rup_cert (-210254292485 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G002082P00.g.lo = N3.frac (-210254292489) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-210254292489 : Int) * 1099511627776 = (-210254292489 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G002082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082P00AtanValue.lo))) = q11EdgeS003G002082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G002082P00.g.hi = N3.frac (-210254292485) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-210254292485 : Int) * 1099511627776 = (-210254292485 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G002082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082P00AtanValue.hi))) = q11EdgeS003G002082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G002082P00.l.lo = N3.frac (838870925819) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (838870925819 : Int) * 1099511627776 = (838870925819 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P00LogValue.lo) = q11EdgeS003G002082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G002082P00.l.hi = N3.frac (209717731455) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (209717731455 : Int) * 274877906944 = (209717731455 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P00LogValue.hi) = q11EdgeS003G002082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G002082P00.a.lo = N3.frac (808631864621) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (808631864621 : Int) * 549755813888 = (808631864621 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G002082P00AtanValue.lo = q11EdgeS003G002082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G002082P00.a.hi = N3.frac (404315932311) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (404315932311 : Int) * 274877906944 = (404315932311 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS003G002082P00AtanValue.hi = q11EdgeS003G002082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G002082P00_exact : edge (q11EdgeS003G002082X - pinnedEdge 0) q11EdgeS003G002082Y = q11EdgeS003G002082P00 := by
  rw [q11EdgeS003G002082P00U_exact]
  exact q11EdgeS003G002082P00AtU_exact

end Li2Lean.P0.Q11Data
end
