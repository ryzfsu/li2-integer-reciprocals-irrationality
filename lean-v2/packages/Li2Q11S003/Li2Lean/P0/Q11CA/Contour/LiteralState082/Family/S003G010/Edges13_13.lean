/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G010.Coordinates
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
def q11EdgeS003G010082F04U : Rat := ((2173592970997054227709 : Rat) / 316027281943320205000)
def q11EdgeS003G010082F04LogArgument : Rat := ((4730286847079977735808396594452390423388681 : Rat) / 99873242932482800886878219161242025000000)
def q11EdgeS003G010082F04AtanArgument : Rat := ((2173592970997054227709 : Rat) / 76029228012500000000)
theorem q11EdgeS003G010082F04U_exact : q11EdgeS003G010082X + frequencyEdge 4 = q11EdgeS003G010082F04U := by
  have hBridge1 : q11EdgeS003G010082X = N3.frac (751470202252113305209) (316027281943320205000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751470202252113305209 : Int) * 2 + (9 : Int) * 316027281943320205000) * (316027281943320205000 : Int) = (2173592970997054227709 : Int) * 316027281943320205000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G010082X + frequencyEdge 4) = N3.frac (2173592970997054227709) (316027281943320205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G010082F04U = N3.frac (2173592970997054227709) (316027281943320205000) := rfl
  have hInt9 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2173592970997054227709 : Int) * 316027281943320205000 = (2173592970997054227709 : Int) * 316027281943320205000 := rfl
  have hBridge12 : (q11EdgeS003G010082X + frequencyEdge 4) = q11EdgeS003G010082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G010082F04LogArgument_exact : q11EdgeS003G010082F04U ^ 2 + q11EdgeS003G010082Y ^ 2 = q11EdgeS003G010082F04LogArgument := by
  have hBridge1 : q11EdgeS003G010082F04U = N3.frac (2173592970997054227709) (316027281943320205000) := rfl
  have hInt2 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (99873242932482800886878219161242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2173592970997054227709 : Int) * (2173592970997054227709 : Int) * (99873242932482800886878219161242025000000 : Int) = (4724506403567801021108240344452390423388681 : Int) * 316027281943320205000 * 316027281943320205000 := rfl
  have hBridge6 : (q11EdgeS003G010082F04U * q11EdgeS003G010082F04U) = N3.frac (4724506403567801021108240344452390423388681) (99873242932482800886878219161242025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082F04U ^ 2) = (q11EdgeS003G010082F04U * q11EdgeS003G010082F04U) := pow_two q11EdgeS003G010082F04U
  have hBridge8 : (q11EdgeS003G010082F04U ^ 2) = N3.frac (4724506403567801021108240344452390423388681) (99873242932482800886878219161242025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082Y = N3.frac (15205845602500000) (63205456388664041) := rfl
  have hInt10 : (63205456388664041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (63205456388664041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3994929717299312035475128766449681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15205845602500000 : Int) * (15205845602500000 : Int) * (3994929717299312035475128766449681 : Int) = (231217740487068588006250000000000 : Int) * 63205456388664041 * 63205456388664041 := rfl
  have hBridge14 : (q11EdgeS003G010082Y * q11EdgeS003G010082Y) = N3.frac (231217740487068588006250000000000) (3994929717299312035475128766449681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G010082Y ^ 2) = (q11EdgeS003G010082Y * q11EdgeS003G010082Y) := pow_two q11EdgeS003G010082Y
  have hBridge16 : (q11EdgeS003G010082Y ^ 2) = N3.frac (231217740487068588006250000000000) (3994929717299312035475128766449681) := hBridge15.trans hBridge14
  have hInt17 : (99873242932482800886878219161242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3994929717299312035475128766449681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (99873242932482800886878219161242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4724506403567801021108240344452390423388681 : Int) * 3994929717299312035475128766449681 + (231217740487068588006250000000000 : Int) * 99873242932482800886878219161242025000000) * (99873242932482800886878219161242025000000 : Int) = (4730286847079977735808396594452390423388681 : Int) * 99873242932482800886878219161242025000000 * 3994929717299312035475128766449681 := rfl
  have hBridge21 : ((q11EdgeS003G010082F04U ^ 2) + (q11EdgeS003G010082Y ^ 2)) = N3.frac (4730286847079977735808396594452390423388681) (99873242932482800886878219161242025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G010082F04LogArgument = N3.frac (4730286847079977735808396594452390423388681) (99873242932482800886878219161242025000000) := rfl
  have hInt23 : (99873242932482800886878219161242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (99873242932482800886878219161242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4730286847079977735808396594452390423388681 : Int) * 99873242932482800886878219161242025000000 = (4730286847079977735808396594452390423388681 : Int) * 99873242932482800886878219161242025000000 := rfl
  have hBridge26 : ((q11EdgeS003G010082F04U ^ 2) + (q11EdgeS003G010082Y ^ 2)) = q11EdgeS003G010082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G010082F04AtanArgument_exact : q11EdgeS003G010082F04U / q11EdgeS003G010082Y = q11EdgeS003G010082F04AtanArgument := by
  have hBridge1 : q11EdgeS003G010082F04U = N3.frac (2173592970997054227709) (316027281943320205000) := rfl
  have hBridge2 : q11EdgeS003G010082Y = N3.frac (15205845602500000) (63205456388664041) := rfl
  have hInt3 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (63205456388664041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (76029228012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15205845602500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2173592970997054227709 : Int) * 63205456388664041 * (76029228012500000000 : Int) = (2173592970997054227709 : Int) * 316027281943320205000 * (15205845602500000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G010082F04U / q11EdgeS003G010082Y) = N3.frac (2173592970997054227709) (76029228012500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G010082F04AtanArgument = N3.frac (2173592970997054227709) (76029228012500000000) := rfl
  have hInt10 : (76029228012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (76029228012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2173592970997054227709 : Int) * 76029228012500000000 = (2173592970997054227709 : Int) * 76029228012500000000 := rfl
  have hBridge13 : (q11EdgeS003G010082F04U / q11EdgeS003G010082Y) = q11EdgeS003G010082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G010082F04LogK : Int := 6
def q11EdgeS003G010082F04LogDown : Rat := ((813688500037 : Rat) / 1099511627776)
def q11EdgeS003G010082F04LogUp : Rat := ((406844250019 : Rat) / 549755813888)
def q11EdgeS003G010082F04LogY : Rat := ((-285823127739 : Rat) / 1913200127813)
theorem q11EdgeS003G010082F04LogK_exact : logRed q11EdgeS003G010082F04LogArgument = q11EdgeS003G010082F04LogK := by
  have hBridge1 : q11EdgeS003G010082F04LogArgument = N3.frac (4730286847079977735808396594452390423388681) (99873242932482800886878219161242025000000) := rfl
  have hInt2 : (99873242932482800886878219161242025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-18942591836442870768505938958601354318279 : Int) * 4730286847079977735808396594452390423388681 + (897176164331672840495768876743442064283832 : Int) * 99873242932482800886878219161242025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G010082F04LogArgument.num = (4730286847079977735808396594452390423388681 : Int) ∧ q11EdgeS003G010082F04LogArgument.den = (99873242932482800886878219161242025000000 : Nat) := N3.canonical hInt2 (-18942591836442870768505938958601354318279) (897176164331672840495768876743442064283832) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4730286847079977735808396594452390423388681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4730286847079977735808396594452390423388681 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4730286847079977735808396594452390423388681 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 99873242932482800886878219161242025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (99873242932482800886878219161242025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 99873242932482800886878219161242025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (99873242932482800886878219161242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3195943773839449628380103013159744800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4730286847079977735808396594452390423388681 : Int) * 1 * (3195943773839449628380103013159744800000000 : Int) = (4730286847079977735808396594452390423388681 : Int) * 99873242932482800886878219161242025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS003G010082F04LogArgument / pow2z (5 : Int)) = N3.frac (4730286847079977735808396594452390423388681) (3195943773839449628380103013159744800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3195943773839449628380103013159744800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3195943773839449628380103013159744799999999 rfl
  have hInt41 : (4 : Int) * 3195943773839449628380103013159744800000000 < (4730286847079977735808396594452390423388681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1407085445882134693904777730718192070166042 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G010082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 136 = 5 := rfl
  have he : (Nat.log2 q11EdgeS003G010082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G010082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4730286847079977735808396594452390423388681 : Int) - (Nat.log2 99873242932482800886878219161242025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G010082F04LogArgument (5) he hBridge42
theorem q11EdgeS003G010082F04LogDown_exact : rdn (q11EdgeS003G010082F04LogArgument / pow2z q11EdgeS003G010082F04LogK) = q11EdgeS003G010082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G010082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS003G010082F04LogK]
  have hBridge8 : pow2z q11EdgeS003G010082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082F04LogArgument = N3.frac (4730286847079977735808396594452390423388681) (99873242932482800886878219161242025000000) := rfl
  have hInt10 : (99873242932482800886878219161242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6391887547678899256760206026319489600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4730286847079977735808396594452390423388681 : Int) * 1 * (6391887547678899256760206026319489600000000 : Int) = (4730286847079977735808396594452390423388681 : Int) * 99873242932482800886878219161242025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082F04LogArgument / pow2z q11EdgeS003G010082F04LogK) = N3.frac (4730286847079977735808396594452390423388681) (6391887547678899256760206026319489600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6391887547678899256760206026319489600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (813688500037 : Int) * 6391887547678899256760206026319489600000000 ≤ (4730286847079977735808396594452390423388681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4287255608082849067929089390941353043603456 rfl
  have hInt18 : (4730286847079977735808396594452390423388681 : Int) * 1099511627776 < ((813688500037 : Int)+1) * 6391887547678899256760206026319489600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2104631939596050188831116635378136556396543 rfl
  have hBridge19 : (rdn (q11EdgeS003G010082F04LogArgument / pow2z q11EdgeS003G010082F04LogK)) = N3.frac (813688500037) 1099511627776 := root129_rdn_cert (813688500037 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G010082F04LogDown = N3.frac (813688500037) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (813688500037 : Int) * 1099511627776 = (813688500037 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G010082F04LogArgument / pow2z q11EdgeS003G010082F04LogK)) = q11EdgeS003G010082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G010082F04LogUp_exact : rup (q11EdgeS003G010082F04LogArgument / pow2z q11EdgeS003G010082F04LogK) = q11EdgeS003G010082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G010082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS003G010082F04LogK]
  have hBridge8 : pow2z q11EdgeS003G010082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082F04LogArgument = N3.frac (4730286847079977735808396594452390423388681) (99873242932482800886878219161242025000000) := rfl
  have hInt10 : (99873242932482800886878219161242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6391887547678899256760206026319489600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4730286847079977735808396594452390423388681 : Int) * 1 * (6391887547678899256760206026319489600000000 : Int) = (4730286847079977735808396594452390423388681 : Int) * 99873242932482800886878219161242025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082F04LogArgument / pow2z q11EdgeS003G010082F04LogK) = N3.frac (4730286847079977735808396594452390423388681) (6391887547678899256760206026319489600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6391887547678899256760206026319489600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((813688500038 : Int)-1) * 6391887547678899256760206026319489600000000 < (4730286847079977735808396594452390423388681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4287255608082849067929089390941353043603455 rfl
  have hInt18 : (4730286847079977735808396594452390423388681 : Int) * 1099511627776 ≤ (813688500038 : Int) * 6391887547678899256760206026319489600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2104631939596050188831116635378136556396544 rfl
  have hBridge19 : (rup (q11EdgeS003G010082F04LogArgument / pow2z q11EdgeS003G010082F04LogK)) = N3.frac (813688500038) 1099511627776 := root129_rup_cert (813688500038 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G010082F04LogUp = N3.frac (406844250019) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (813688500038 : Int) * 549755813888 = (406844250019 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G010082F04LogArgument / pow2z q11EdgeS003G010082F04LogK)) = q11EdgeS003G010082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G010082F04LogY_exact : logCoordinate q11EdgeS003G010082F04LogDown = q11EdgeS003G010082F04LogY := by
  have hBridge1 : q11EdgeS003G010082F04LogDown = N3.frac (813688500037) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((813688500037 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-285823127739 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G010082F04LogDown - (1 : Rat)) = N3.frac (-285823127739) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((813688500037 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1913200127813 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G010082F04LogDown + (1 : Rat)) = N3.frac (1913200127813) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1913200127813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1913200127813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-285823127739 : Int) * 1099511627776 * (1913200127813 : Int) = (-285823127739 : Int) * 1099511627776 * (1913200127813 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G010082F04LogDown - (1 : Rat)) / (q11EdgeS003G010082F04LogDown + (1 : Rat))) = N3.frac (-285823127739) (1913200127813) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G010082F04LogDown = ((q11EdgeS003G010082F04LogDown - (1 : Rat)) / (q11EdgeS003G010082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G010082F04LogDown = N3.frac (-285823127739) (1913200127813) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G010082F04LogY = N3.frac (-285823127739) (1913200127813) := rfl
  have hInt23 : (1913200127813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1913200127813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-285823127739 : Int) * 1913200127813 = (-285823127739 : Int) * 1913200127813 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G010082F04LogDown = q11EdgeS003G010082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G010082F04LogH0 : Rat := ((254875109284318537581807787525480574941731832643250399631762745398112302737754650307898452119297163024913098473728076579826348 : Rat) / 252967507494522861348893881008801470014181315699983389317808683969460730720959968367169751002968340950606536405959405429551865)
def q11EdgeS003G010082F04LogH1 : Rat := ((70050984172490517988965673134418964006493838430749038007171640501301135195941031437379539486939415169 : Rat) / 207331454267762355022290289760479097292324015980643556123112513492949165942257091245188927643906206755)
def q11EdgeS003G010082F04LogH2 : Rat := ((3837448331243858033307890785944869101505567124092907825595922925699298326368 : Rat) / 18880919334281588000060912359977442592656954239367595738633324653373746195465)
def q11EdgeS003G010082F04LogH3 : Rat := ((149983644319093180581215138367486041486551376374855 : Rat) / 1031649875316805381289876973921458431500612170911997)
def q11EdgeS003G010082F04LogH4 : Rat := ((40998935762855017299061748 : Rat) / 362373138177304274080133931)
def q11EdgeS003G010082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G010082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G010082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G010082F04LogP1 : Rat := ((81694860350504711252121 : Rat) / 3660334729063679536162969)
def q11EdgeS003G010082F04LogP2 : Rat := ((6674050207688466753018452206052717547626998641 : Rat) / 13398050328789680276491908752226732876631326894961)
def q11EdgeS003G010082F04LogP3 : Rat := ((545235599689366255930501260102632807060516389634532355286364275367561 : Rat) / 49041348920211916883275097038902448292615465556798949970476167930840899209)
def q11EdgeS003G010082F04LogP4 : Rat := ((44542946174746466200464824111263262873078948555099514539109400865998708962044834549815846881 : Rat) / 179507752612781259759558692433315235750929883965925156816547630729826117698923888523973097527191521)
def q11EdgeS003G010082F04LogP5 : Rat := ((3638929767345960579039983507082721729270936189157428768653067536862726741869826539121463841870455905779277522484601 : Rat) / 657058461024734704802321768854029792244626794025930881344957620699898001872623294460181171436281405066510484171323130985849)
def q11EdgeS003G010082F04LogP6 : Rat := ((297281859168622848440534148660264963834682548642882276000668348000934695248443541130235191158530448020407700070156442079098303701651088721 : Rat) / 2405053903913970546029510801228764592223915763065731145489580042568775830039809977541411909401318890729744998822761623301968450832083446219696825681)
theorem q11EdgeS003G010082F04LogH6_exact : hsum (q11EdgeS003G010082F04LogY ^ 2) 6 0 = q11EdgeS003G010082F04LogH6 := by
  have hBridge1 : q11EdgeS003G010082F04LogY = N3.frac (-285823127739) (1913200127813) := rfl
  have hInt2 : (1913200127813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1913200127813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3660334729063679536162969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-285823127739 : Int) * (-285823127739 : Int) * (3660334729063679536162969 : Int) = (81694860350504711252121 : Int) * 1913200127813 * 1913200127813 := rfl
  have hBridge6 : (q11EdgeS003G010082F04LogY * q11EdgeS003G010082F04LogY) = N3.frac (81694860350504711252121) (3660334729063679536162969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082F04LogY ^ 2) = (q11EdgeS003G010082F04LogY * q11EdgeS003G010082F04LogY) := pow_two q11EdgeS003G010082F04LogY
  have hBridge8 : (q11EdgeS003G010082F04LogY ^ 2) = N3.frac (81694860350504711252121) (3660334729063679536162969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G010082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G010082F04LogH5_exact : hsum (q11EdgeS003G010082F04LogY ^ 2) 5 1 = q11EdgeS003G010082F04LogH5 := by
  have hBridge1 : q11EdgeS003G010082F04LogY = N3.frac (-285823127739) (1913200127813) := rfl
  have hInt2 : (1913200127813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1913200127813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3660334729063679536162969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-285823127739 : Int) * (-285823127739 : Int) * (3660334729063679536162969 : Int) = (81694860350504711252121 : Int) * 1913200127813 * 1913200127813 := rfl
  have hBridge6 : (q11EdgeS003G010082F04LogY * q11EdgeS003G010082F04LogY) = N3.frac (81694860350504711252121) (3660334729063679536162969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082F04LogY ^ 2) = (q11EdgeS003G010082F04LogY * q11EdgeS003G010082F04LogY) := pow_two q11EdgeS003G010082F04LogY
  have hBridge8 : (q11EdgeS003G010082F04LogY ^ 2) = N3.frac (81694860350504711252121) (3660334729063679536162969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G010082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3660334729063679536162969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (81694860350504711252121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3660334729063679536162969 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G010082F04LogY ^ 2) * q11EdgeS003G010082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G010082F04LogY ^ 2) * q11EdgeS003G010082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G010082F04LogY ^ 2) * q11EdgeS003G010082F04LogH6)) = q11EdgeS003G010082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G010082F04LogY ^ 2) 5 0 q11EdgeS003G010082F04LogH6 q11EdgeS003G010082F04LogH5 q11EdgeS003G010082F04LogH6_exact hBridge32
theorem q11EdgeS003G010082F04LogH4_exact : hsum (q11EdgeS003G010082F04LogY ^ 2) 4 2 = q11EdgeS003G010082F04LogH4 := by
  have hBridge1 : q11EdgeS003G010082F04LogY = N3.frac (-285823127739) (1913200127813) := rfl
  have hInt2 : (1913200127813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1913200127813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3660334729063679536162969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-285823127739 : Int) * (-285823127739 : Int) * (3660334729063679536162969 : Int) = (81694860350504711252121 : Int) * 1913200127813 * 1913200127813 := rfl
  have hBridge6 : (q11EdgeS003G010082F04LogY * q11EdgeS003G010082F04LogY) = N3.frac (81694860350504711252121) (3660334729063679536162969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082F04LogY ^ 2) = (q11EdgeS003G010082F04LogY * q11EdgeS003G010082F04LogY) := pow_two q11EdgeS003G010082F04LogY
  have hBridge8 : (q11EdgeS003G010082F04LogY ^ 2) = N3.frac (81694860350504711252121) (3660334729063679536162969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082F04LogH4 = N3.frac (40998935762855017299061748) (362373138177304274080133931) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G010082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3660334729063679536162969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40263682019700474897792659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (81694860350504711252121 : Int) * (1 : Int) * (40263682019700474897792659 : Int) = (81694860350504711252121 : Int) * 3660334729063679536162969 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G010082F04LogY ^ 2) * q11EdgeS003G010082F04LogH5) = N3.frac (81694860350504711252121) (40263682019700474897792659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40263682019700474897792659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (362373138177304274080133931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40263682019700474897792659 + (81694860350504711252121 : Int) * 9) * (362373138177304274080133931 : Int) = (40998935762855017299061748 : Int) * 9 * 40263682019700474897792659 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G010082F04LogY ^ 2) * q11EdgeS003G010082F04LogH5)) = N3.frac (40998935762855017299061748) (362373138177304274080133931) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (362373138177304274080133931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (362373138177304274080133931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40998935762855017299061748 : Int) * 362373138177304274080133931 = (40998935762855017299061748 : Int) * 362373138177304274080133931 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G010082F04LogY ^ 2) * q11EdgeS003G010082F04LogH5)) = q11EdgeS003G010082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G010082F04LogY ^ 2) 4 1 q11EdgeS003G010082F04LogH5 q11EdgeS003G010082F04LogH4 q11EdgeS003G010082F04LogH5_exact hBridge32
theorem q11EdgeS003G010082F04LogH3_exact : hsum (q11EdgeS003G010082F04LogY ^ 2) 3 3 = q11EdgeS003G010082F04LogH3 := by
  have hBridge1 : q11EdgeS003G010082F04LogY = N3.frac (-285823127739) (1913200127813) := rfl
  have hInt2 : (1913200127813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1913200127813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3660334729063679536162969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-285823127739 : Int) * (-285823127739 : Int) * (3660334729063679536162969 : Int) = (81694860350504711252121 : Int) * 1913200127813 * 1913200127813 := rfl
  have hBridge6 : (q11EdgeS003G010082F04LogY * q11EdgeS003G010082F04LogY) = N3.frac (81694860350504711252121) (3660334729063679536162969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082F04LogY ^ 2) = (q11EdgeS003G010082F04LogY * q11EdgeS003G010082F04LogY) := pow_two q11EdgeS003G010082F04LogY
  have hBridge8 : (q11EdgeS003G010082F04LogY ^ 2) = N3.frac (81694860350504711252121) (3660334729063679536162969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082F04LogH3 = N3.frac (149983644319093180581215138367486041486551376374855) (1031649875316805381289876973921458431500612170911997) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G010082F04LogH4 = N3.frac (40998935762855017299061748) (362373138177304274080133931) := rfl
  have hInt19 : (3660334729063679536162969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (362373138177304274080133931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (147378553616686483041410996274494061642944595844571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (81694860350504711252121 : Int) * (40998935762855017299061748 : Int) * (147378553616686483041410996274494061642944595844571 : Int) = (372155814629528219972020298998854263372397218612 : Int) * 3660334729063679536162969 * 362373138177304274080133931 := rfl
  have hBridge23 : ((q11EdgeS003G010082F04LogY ^ 2) * q11EdgeS003G010082F04LogH4) = N3.frac (372155814629528219972020298998854263372397218612) (147378553616686483041410996274494061642944595844571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (147378553616686483041410996274494061642944595844571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1031649875316805381289876973921458431500612170911997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 147378553616686483041410996274494061642944595844571 + (372155814629528219972020298998854263372397218612 : Int) * 7) * (1031649875316805381289876973921458431500612170911997 : Int) = (149983644319093180581215138367486041486551376374855 : Int) * 7 * 147378553616686483041410996274494061642944595844571 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G010082F04LogY ^ 2) * q11EdgeS003G010082F04LogH4)) = N3.frac (149983644319093180581215138367486041486551376374855) (1031649875316805381289876973921458431500612170911997) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1031649875316805381289876973921458431500612170911997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1031649875316805381289876973921458431500612170911997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (149983644319093180581215138367486041486551376374855 : Int) * 1031649875316805381289876973921458431500612170911997 = (149983644319093180581215138367486041486551376374855 : Int) * 1031649875316805381289876973921458431500612170911997 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G010082F04LogY ^ 2) * q11EdgeS003G010082F04LogH4)) = q11EdgeS003G010082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G010082F04LogY ^ 2) 3 2 q11EdgeS003G010082F04LogH4 q11EdgeS003G010082F04LogH3 q11EdgeS003G010082F04LogH4_exact hBridge32
theorem q11EdgeS003G010082F04LogH2_exact : hsum (q11EdgeS003G010082F04LogY ^ 2) 2 4 = q11EdgeS003G010082F04LogH2 := by
  have hBridge1 : q11EdgeS003G010082F04LogY = N3.frac (-285823127739) (1913200127813) := rfl
  have hInt2 : (1913200127813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1913200127813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3660334729063679536162969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-285823127739 : Int) * (-285823127739 : Int) * (3660334729063679536162969 : Int) = (81694860350504711252121 : Int) * 1913200127813 * 1913200127813 := rfl
  have hBridge6 : (q11EdgeS003G010082F04LogY * q11EdgeS003G010082F04LogY) = N3.frac (81694860350504711252121) (3660334729063679536162969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082F04LogY ^ 2) = (q11EdgeS003G010082F04LogY * q11EdgeS003G010082F04LogY) := pow_two q11EdgeS003G010082F04LogY
  have hBridge8 : (q11EdgeS003G010082F04LogY ^ 2) = N3.frac (81694860350504711252121) (3660334729063679536162969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082F04LogH2 = N3.frac (3837448331243858033307890785944869101505567124092907825595922925699298326368) (18880919334281588000060912359977442592656954239367595738633324653373746195465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G010082F04LogH3 = N3.frac (149983644319093180581215138367486041486551376374855) (1031649875316805381289876973921458431500612170911997) := rfl
  have hInt19 : (3660334729063679536162969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1031649875316805381289876973921458431500612170911997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3776183866856317600012182471995488518531390847873519147726664930674749239093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (81694860350504711252121 : Int) * (149983644319093180581215138367486041486551376374855 : Int) * (3776183866856317600012182471995488518531390847873519147726664930674749239093 : Int) = (12252892877508086659141662789876116594835255243877735573851599004909817455 : Int) * 3660334729063679536162969 * 1031649875316805381289876973921458431500612170911997 := rfl
  have hBridge23 : ((q11EdgeS003G010082F04LogY ^ 2) * q11EdgeS003G010082F04LogH3) = N3.frac (12252892877508086659141662789876116594835255243877735573851599004909817455) (3776183866856317600012182471995488518531390847873519147726664930674749239093) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3776183866856317600012182471995488518531390847873519147726664930674749239093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18880919334281588000060912359977442592656954239367595738633324653373746195465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3776183866856317600012182471995488518531390847873519147726664930674749239093 + (12252892877508086659141662789876116594835255243877735573851599004909817455 : Int) * 5) * (18880919334281588000060912359977442592656954239367595738633324653373746195465 : Int) = (3837448331243858033307890785944869101505567124092907825595922925699298326368 : Int) * 5 * 3776183866856317600012182471995488518531390847873519147726664930674749239093 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G010082F04LogY ^ 2) * q11EdgeS003G010082F04LogH3)) = N3.frac (3837448331243858033307890785944869101505567124092907825595922925699298326368) (18880919334281588000060912359977442592656954239367595738633324653373746195465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18880919334281588000060912359977442592656954239367595738633324653373746195465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18880919334281588000060912359977442592656954239367595738633324653373746195465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3837448331243858033307890785944869101505567124092907825595922925699298326368 : Int) * 18880919334281588000060912359977442592656954239367595738633324653373746195465 = (3837448331243858033307890785944869101505567124092907825595922925699298326368 : Int) * 18880919334281588000060912359977442592656954239367595738633324653373746195465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G010082F04LogY ^ 2) * q11EdgeS003G010082F04LogH3)) = q11EdgeS003G010082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G010082F04LogY ^ 2) 2 3 q11EdgeS003G010082F04LogH3 q11EdgeS003G010082F04LogH2 q11EdgeS003G010082F04LogH3_exact hBridge32
theorem q11EdgeS003G010082F04LogH1_exact : hsum (q11EdgeS003G010082F04LogY ^ 2) 1 5 = q11EdgeS003G010082F04LogH1 := by
  have hBridge1 : q11EdgeS003G010082F04LogY = N3.frac (-285823127739) (1913200127813) := rfl
  have hInt2 : (1913200127813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1913200127813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3660334729063679536162969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-285823127739 : Int) * (-285823127739 : Int) * (3660334729063679536162969 : Int) = (81694860350504711252121 : Int) * 1913200127813 * 1913200127813 := rfl
  have hBridge6 : (q11EdgeS003G010082F04LogY * q11EdgeS003G010082F04LogY) = N3.frac (81694860350504711252121) (3660334729063679536162969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082F04LogY ^ 2) = (q11EdgeS003G010082F04LogY * q11EdgeS003G010082F04LogY) := pow_two q11EdgeS003G010082F04LogY
  have hBridge8 : (q11EdgeS003G010082F04LogY ^ 2) = N3.frac (81694860350504711252121) (3660334729063679536162969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082F04LogH1 = N3.frac (70050984172490517988965673134418964006493838430749038007171640501301135195941031437379539486939415169) (207331454267762355022290289760479097292324015980643556123112513492949165942257091245188927643906206755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G010082F04LogH2 = N3.frac (3837448331243858033307890785944869101505567124092907825595922925699298326368) (18880919334281588000060912359977442592656954239367595738633324653373746195465) := rfl
  have hInt19 : (3660334729063679536162969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18880919334281588000060912359977442592656954239367595738633324653373746195465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (69110484755920785007430096586826365764108005326881185374370837830983055314085697081729642547968735585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (81694860350504711252121 : Int) * (3837448331243858033307890785944869101505567124092907825595922925699298326368 : Int) * (69110484755920785007430096586826365764108005326881185374370837830983055314085697081729642547968735585 : Int) = (313499805523244327178525515864199414128611034622617544266934223439359960618444785216632312990226528 : Int) * 3660334729063679536162969 * 18880919334281588000060912359977442592656954239367595738633324653373746195465 := rfl
  have hBridge23 : ((q11EdgeS003G010082F04LogY ^ 2) * q11EdgeS003G010082F04LogH2) = N3.frac (313499805523244327178525515864199414128611034622617544266934223439359960618444785216632312990226528) (69110484755920785007430096586826365764108005326881185374370837830983055314085697081729642547968735585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (69110484755920785007430096586826365764108005326881185374370837830983055314085697081729642547968735585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (207331454267762355022290289760479097292324015980643556123112513492949165942257091245188927643906206755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 69110484755920785007430096586826365764108005326881185374370837830983055314085697081729642547968735585 + (313499805523244327178525515864199414128611034622617544266934223439359960618444785216632312990226528 : Int) * 3) * (207331454267762355022290289760479097292324015980643556123112513492949165942257091245188927643906206755 : Int) = (70050984172490517988965673134418964006493838430749038007171640501301135195941031437379539486939415169 : Int) * 3 * 69110484755920785007430096586826365764108005326881185374370837830983055314085697081729642547968735585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G010082F04LogY ^ 2) * q11EdgeS003G010082F04LogH2)) = N3.frac (70050984172490517988965673134418964006493838430749038007171640501301135195941031437379539486939415169) (207331454267762355022290289760479097292324015980643556123112513492949165942257091245188927643906206755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (207331454267762355022290289760479097292324015980643556123112513492949165942257091245188927643906206755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (207331454267762355022290289760479097292324015980643556123112513492949165942257091245188927643906206755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (70050984172490517988965673134418964006493838430749038007171640501301135195941031437379539486939415169 : Int) * 207331454267762355022290289760479097292324015980643556123112513492949165942257091245188927643906206755 = (70050984172490517988965673134418964006493838430749038007171640501301135195941031437379539486939415169 : Int) * 207331454267762355022290289760479097292324015980643556123112513492949165942257091245188927643906206755 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G010082F04LogY ^ 2) * q11EdgeS003G010082F04LogH2)) = q11EdgeS003G010082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G010082F04LogY ^ 2) 1 4 q11EdgeS003G010082F04LogH2 q11EdgeS003G010082F04LogH1 q11EdgeS003G010082F04LogH2_exact hBridge32
theorem q11EdgeS003G010082F04LogH0_exact : hsum (q11EdgeS003G010082F04LogY ^ 2) 0 6 = q11EdgeS003G010082F04LogH0 := by
  have hBridge1 : q11EdgeS003G010082F04LogY = N3.frac (-285823127739) (1913200127813) := rfl
  have hInt2 : (1913200127813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1913200127813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3660334729063679536162969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-285823127739 : Int) * (-285823127739 : Int) * (3660334729063679536162969 : Int) = (81694860350504711252121 : Int) * 1913200127813 * 1913200127813 := rfl
  have hBridge6 : (q11EdgeS003G010082F04LogY * q11EdgeS003G010082F04LogY) = N3.frac (81694860350504711252121) (3660334729063679536162969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082F04LogY ^ 2) = (q11EdgeS003G010082F04LogY * q11EdgeS003G010082F04LogY) := pow_two q11EdgeS003G010082F04LogY
  have hBridge8 : (q11EdgeS003G010082F04LogY ^ 2) = N3.frac (81694860350504711252121) (3660334729063679536162969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082F04LogH0 = N3.frac (254875109284318537581807787525480574941731832643250399631762745398112302737754650307898452119297163024913098473728076579826348) (252967507494522861348893881008801470014181315699983389317808683969460730720959968367169751002968340950606536405959405429551865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G010082F04LogH1 = N3.frac (70050984172490517988965673134418964006493838430749038007171640501301135195941031437379539486939415169) (207331454267762355022290289760479097292324015980643556123112513492949165942257091245188927643906206755) := rfl
  have hInt19 : (3660334729063679536162969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (207331454267762355022290289760479097292324015980643556123112513492949165942257091245188927643906206755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (252967507494522861348893881008801470014181315699983389317808683969460730720959968367169751002968340950606536405959405429551865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (81694860350504711252121 : Int) * (70050984172490517988965673134418964006493838430749038007171640501301135195941031437379539486939415169 : Int) * (252967507494522861348893881008801470014181315699983389317808683969460730720959968367169751002968340950606536405959405429551865 : Int) = (1907601789795676232913906516679104927550516943267010313954061428651572016794681940728701116328822074306562067768671150274483 : Int) * 3660334729063679536162969 * 207331454267762355022290289760479097292324015980643556123112513492949165942257091245188927643906206755 := rfl
  have hBridge23 : ((q11EdgeS003G010082F04LogY ^ 2) * q11EdgeS003G010082F04LogH1) = N3.frac (1907601789795676232913906516679104927550516943267010313954061428651572016794681940728701116328822074306562067768671150274483) (252967507494522861348893881008801470014181315699983389317808683969460730720959968367169751002968340950606536405959405429551865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (252967507494522861348893881008801470014181315699983389317808683969460730720959968367169751002968340950606536405959405429551865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (252967507494522861348893881008801470014181315699983389317808683969460730720959968367169751002968340950606536405959405429551865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 252967507494522861348893881008801470014181315699983389317808683969460730720959968367169751002968340950606536405959405429551865 + (1907601789795676232913906516679104927550516943267010313954061428651572016794681940728701116328822074306562067768671150274483 : Int) * 1) * (252967507494522861348893881008801470014181315699983389317808683969460730720959968367169751002968340950606536405959405429551865 : Int) = (254875109284318537581807787525480574941731832643250399631762745398112302737754650307898452119297163024913098473728076579826348 : Int) * 1 * 252967507494522861348893881008801470014181315699983389317808683969460730720959968367169751002968340950606536405959405429551865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G010082F04LogY ^ 2) * q11EdgeS003G010082F04LogH1)) = N3.frac (254875109284318537581807787525480574941731832643250399631762745398112302737754650307898452119297163024913098473728076579826348) (252967507494522861348893881008801470014181315699983389317808683969460730720959968367169751002968340950606536405959405429551865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (252967507494522861348893881008801470014181315699983389317808683969460730720959968367169751002968340950606536405959405429551865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (252967507494522861348893881008801470014181315699983389317808683969460730720959968367169751002968340950606536405959405429551865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (254875109284318537581807787525480574941731832643250399631762745398112302737754650307898452119297163024913098473728076579826348 : Int) * 252967507494522861348893881008801470014181315699983389317808683969460730720959968367169751002968340950606536405959405429551865 = (254875109284318537581807787525480574941731832643250399631762745398112302737754650307898452119297163024913098473728076579826348 : Int) * 252967507494522861348893881008801470014181315699983389317808683969460730720959968367169751002968340950606536405959405429551865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G010082F04LogY ^ 2) * q11EdgeS003G010082F04LogH1)) = q11EdgeS003G010082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G010082F04LogY ^ 2) 0 5 q11EdgeS003G010082F04LogH1 q11EdgeS003G010082F04LogH0 q11EdgeS003G010082F04LogH1_exact hBridge32
theorem q11EdgeS003G010082F04LogP0_exact : (q11EdgeS003G010082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G010082F04LogP0 := by
  have hBridge1 : q11EdgeS003G010082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G010082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G010082F04LogP1_exact : (q11EdgeS003G010082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G010082F04LogP1 := by
  have hBridge1 : q11EdgeS003G010082F04LogP1 = N3.frac (81694860350504711252121) (3660334729063679536162969) := rfl
  have hBridge2 : q11EdgeS003G010082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G010082F04LogY = N3.frac (-285823127739) (1913200127813) := rfl
  have hInt4 : (1913200127813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1913200127813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3660334729063679536162969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-285823127739 : Int) * (-285823127739 : Int) * (3660334729063679536162969 : Int) = (81694860350504711252121 : Int) * 1913200127813 * 1913200127813 := rfl
  have hBridge8 : (q11EdgeS003G010082F04LogY * q11EdgeS003G010082F04LogY) = N3.frac (81694860350504711252121) (3660334729063679536162969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082F04LogY ^ 2) = (q11EdgeS003G010082F04LogY * q11EdgeS003G010082F04LogY) := pow_two q11EdgeS003G010082F04LogY
  have hBridge10 : (q11EdgeS003G010082F04LogY ^ 2) = N3.frac (81694860350504711252121) (3660334729063679536162969) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3660334729063679536162969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3660334729063679536162969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (81694860350504711252121 : Int) * (3660334729063679536162969 : Int) = (81694860350504711252121 : Int) * 1 * 3660334729063679536162969 := rfl
  have hBridge15 : (q11EdgeS003G010082F04LogP0 * (q11EdgeS003G010082F04LogY ^ 2)) = N3.frac (81694860350504711252121) (3660334729063679536162969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3660334729063679536162969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3660334729063679536162969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (81694860350504711252121 : Int) * 3660334729063679536162969 = (81694860350504711252121 : Int) * 3660334729063679536162969 := rfl
  have hBridge19 : (q11EdgeS003G010082F04LogP0 * (q11EdgeS003G010082F04LogY ^ 2)) = q11EdgeS003G010082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082F04LogY ^ 2) 0 q11EdgeS003G010082F04LogP0 q11EdgeS003G010082F04LogP1 q11EdgeS003G010082F04LogP0_exact hBridge19
theorem q11EdgeS003G010082F04LogP2_exact : (q11EdgeS003G010082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G010082F04LogP2 := by
  have hBridge1 : q11EdgeS003G010082F04LogP2 = N3.frac (6674050207688466753018452206052717547626998641) (13398050328789680276491908752226732876631326894961) := rfl
  have hBridge2 : q11EdgeS003G010082F04LogP1 = N3.frac (81694860350504711252121) (3660334729063679536162969) := rfl
  have hBridge3 : q11EdgeS003G010082F04LogY = N3.frac (-285823127739) (1913200127813) := rfl
  have hInt4 : (1913200127813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1913200127813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3660334729063679536162969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-285823127739 : Int) * (-285823127739 : Int) * (3660334729063679536162969 : Int) = (81694860350504711252121 : Int) * 1913200127813 * 1913200127813 := rfl
  have hBridge8 : (q11EdgeS003G010082F04LogY * q11EdgeS003G010082F04LogY) = N3.frac (81694860350504711252121) (3660334729063679536162969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082F04LogY ^ 2) = (q11EdgeS003G010082F04LogY * q11EdgeS003G010082F04LogY) := pow_two q11EdgeS003G010082F04LogY
  have hBridge10 : (q11EdgeS003G010082F04LogY ^ 2) = N3.frac (81694860350504711252121) (3660334729063679536162969) := hBridge9.trans hBridge8
  have hInt11 : (3660334729063679536162969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3660334729063679536162969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13398050328789680276491908752226732876631326894961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (81694860350504711252121 : Int) * (81694860350504711252121 : Int) * (13398050328789680276491908752226732876631326894961 : Int) = (6674050207688466753018452206052717547626998641 : Int) * 3660334729063679536162969 * 3660334729063679536162969 := rfl
  have hBridge15 : (q11EdgeS003G010082F04LogP1 * (q11EdgeS003G010082F04LogY ^ 2)) = N3.frac (6674050207688466753018452206052717547626998641) (13398050328789680276491908752226732876631326894961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13398050328789680276491908752226732876631326894961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13398050328789680276491908752226732876631326894961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6674050207688466753018452206052717547626998641 : Int) * 13398050328789680276491908752226732876631326894961 = (6674050207688466753018452206052717547626998641 : Int) * 13398050328789680276491908752226732876631326894961 := rfl
  have hBridge19 : (q11EdgeS003G010082F04LogP1 * (q11EdgeS003G010082F04LogY ^ 2)) = q11EdgeS003G010082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082F04LogY ^ 2) 1 q11EdgeS003G010082F04LogP1 q11EdgeS003G010082F04LogP2 q11EdgeS003G010082F04LogP1_exact hBridge19
theorem q11EdgeS003G010082F04LogP3_exact : (q11EdgeS003G010082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G010082F04LogP3 := by
  have hBridge1 : q11EdgeS003G010082F04LogP3 = N3.frac (545235599689366255930501260102632807060516389634532355286364275367561) (49041348920211916883275097038902448292615465556798949970476167930840899209) := rfl
  have hBridge2 : q11EdgeS003G010082F04LogP2 = N3.frac (6674050207688466753018452206052717547626998641) (13398050328789680276491908752226732876631326894961) := rfl
  have hBridge3 : q11EdgeS003G010082F04LogY = N3.frac (-285823127739) (1913200127813) := rfl
  have hInt4 : (1913200127813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1913200127813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3660334729063679536162969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-285823127739 : Int) * (-285823127739 : Int) * (3660334729063679536162969 : Int) = (81694860350504711252121 : Int) * 1913200127813 * 1913200127813 := rfl
  have hBridge8 : (q11EdgeS003G010082F04LogY * q11EdgeS003G010082F04LogY) = N3.frac (81694860350504711252121) (3660334729063679536162969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082F04LogY ^ 2) = (q11EdgeS003G010082F04LogY * q11EdgeS003G010082F04LogY) := pow_two q11EdgeS003G010082F04LogY
  have hBridge10 : (q11EdgeS003G010082F04LogY ^ 2) = N3.frac (81694860350504711252121) (3660334729063679536162969) := hBridge9.trans hBridge8
  have hInt11 : (13398050328789680276491908752226732876631326894961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3660334729063679536162969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (49041348920211916883275097038902448292615465556798949970476167930840899209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6674050207688466753018452206052717547626998641 : Int) * (81694860350504711252121 : Int) * (49041348920211916883275097038902448292615465556798949970476167930840899209 : Int) = (545235599689366255930501260102632807060516389634532355286364275367561 : Int) * 13398050328789680276491908752226732876631326894961 * 3660334729063679536162969 := rfl
  have hBridge15 : (q11EdgeS003G010082F04LogP2 * (q11EdgeS003G010082F04LogY ^ 2)) = N3.frac (545235599689366255930501260102632807060516389634532355286364275367561) (49041348920211916883275097038902448292615465556798949970476167930840899209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49041348920211916883275097038902448292615465556798949970476167930840899209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (49041348920211916883275097038902448292615465556798949970476167930840899209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (545235599689366255930501260102632807060516389634532355286364275367561 : Int) * 49041348920211916883275097038902448292615465556798949970476167930840899209 = (545235599689366255930501260102632807060516389634532355286364275367561 : Int) * 49041348920211916883275097038902448292615465556798949970476167930840899209 := rfl
  have hBridge19 : (q11EdgeS003G010082F04LogP2 * (q11EdgeS003G010082F04LogY ^ 2)) = q11EdgeS003G010082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082F04LogY ^ 2) 2 q11EdgeS003G010082F04LogP2 q11EdgeS003G010082F04LogP3 q11EdgeS003G010082F04LogP2_exact hBridge19
theorem q11EdgeS003G010082F04LogP4_exact : (q11EdgeS003G010082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G010082F04LogP4 := by
  have hBridge1 : q11EdgeS003G010082F04LogP4 = N3.frac (44542946174746466200464824111263262873078948555099514539109400865998708962044834549815846881) (179507752612781259759558692433315235750929883965925156816547630729826117698923888523973097527191521) := rfl
  have hBridge2 : q11EdgeS003G010082F04LogP3 = N3.frac (545235599689366255930501260102632807060516389634532355286364275367561) (49041348920211916883275097038902448292615465556798949970476167930840899209) := rfl
  have hBridge3 : q11EdgeS003G010082F04LogY = N3.frac (-285823127739) (1913200127813) := rfl
  have hInt4 : (1913200127813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1913200127813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3660334729063679536162969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-285823127739 : Int) * (-285823127739 : Int) * (3660334729063679536162969 : Int) = (81694860350504711252121 : Int) * 1913200127813 * 1913200127813 := rfl
  have hBridge8 : (q11EdgeS003G010082F04LogY * q11EdgeS003G010082F04LogY) = N3.frac (81694860350504711252121) (3660334729063679536162969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082F04LogY ^ 2) = (q11EdgeS003G010082F04LogY * q11EdgeS003G010082F04LogY) := pow_two q11EdgeS003G010082F04LogY
  have hBridge10 : (q11EdgeS003G010082F04LogY ^ 2) = N3.frac (81694860350504711252121) (3660334729063679536162969) := hBridge9.trans hBridge8
  have hInt11 : (49041348920211916883275097038902448292615465556798949970476167930840899209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3660334729063679536162969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (179507752612781259759558692433315235750929883965925156816547630729826117698923888523973097527191521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (545235599689366255930501260102632807060516389634532355286364275367561 : Int) * (81694860350504711252121 : Int) * (179507752612781259759558692433315235750929883965925156816547630729826117698923888523973097527191521 : Int) = (44542946174746466200464824111263262873078948555099514539109400865998708962044834549815846881 : Int) * 49041348920211916883275097038902448292615465556798949970476167930840899209 * 3660334729063679536162969 := rfl
  have hBridge15 : (q11EdgeS003G010082F04LogP3 * (q11EdgeS003G010082F04LogY ^ 2)) = N3.frac (44542946174746466200464824111263262873078948555099514539109400865998708962044834549815846881) (179507752612781259759558692433315235750929883965925156816547630729826117698923888523973097527191521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (179507752612781259759558692433315235750929883965925156816547630729826117698923888523973097527191521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (179507752612781259759558692433315235750929883965925156816547630729826117698923888523973097527191521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (44542946174746466200464824111263262873078948555099514539109400865998708962044834549815846881 : Int) * 179507752612781259759558692433315235750929883965925156816547630729826117698923888523973097527191521 = (44542946174746466200464824111263262873078948555099514539109400865998708962044834549815846881 : Int) * 179507752612781259759558692433315235750929883965925156816547630729826117698923888523973097527191521 := rfl
  have hBridge19 : (q11EdgeS003G010082F04LogP3 * (q11EdgeS003G010082F04LogY ^ 2)) = q11EdgeS003G010082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082F04LogY ^ 2) 3 q11EdgeS003G010082F04LogP3 q11EdgeS003G010082F04LogP4 q11EdgeS003G010082F04LogP3_exact hBridge19
theorem q11EdgeS003G010082F04LogP5_exact : (q11EdgeS003G010082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G010082F04LogP5 := by
  have hBridge1 : q11EdgeS003G010082F04LogP5 = N3.frac (3638929767345960579039983507082721729270936189157428768653067536862726741869826539121463841870455905779277522484601) (657058461024734704802321768854029792244626794025930881344957620699898001872623294460181171436281405066510484171323130985849) := rfl
  have hBridge2 : q11EdgeS003G010082F04LogP4 = N3.frac (44542946174746466200464824111263262873078948555099514539109400865998708962044834549815846881) (179507752612781259759558692433315235750929883965925156816547630729826117698923888523973097527191521) := rfl
  have hBridge3 : q11EdgeS003G010082F04LogY = N3.frac (-285823127739) (1913200127813) := rfl
  have hInt4 : (1913200127813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1913200127813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3660334729063679536162969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-285823127739 : Int) * (-285823127739 : Int) * (3660334729063679536162969 : Int) = (81694860350504711252121 : Int) * 1913200127813 * 1913200127813 := rfl
  have hBridge8 : (q11EdgeS003G010082F04LogY * q11EdgeS003G010082F04LogY) = N3.frac (81694860350504711252121) (3660334729063679536162969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082F04LogY ^ 2) = (q11EdgeS003G010082F04LogY * q11EdgeS003G010082F04LogY) := pow_two q11EdgeS003G010082F04LogY
  have hBridge10 : (q11EdgeS003G010082F04LogY ^ 2) = N3.frac (81694860350504711252121) (3660334729063679536162969) := hBridge9.trans hBridge8
  have hInt11 : (179507752612781259759558692433315235750929883965925156816547630729826117698923888523973097527191521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3660334729063679536162969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (657058461024734704802321768854029792244626794025930881344957620699898001872623294460181171436281405066510484171323130985849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (44542946174746466200464824111263262873078948555099514539109400865998708962044834549815846881 : Int) * (81694860350504711252121 : Int) * (657058461024734704802321768854029792244626794025930881344957620699898001872623294460181171436281405066510484171323130985849 : Int) = (3638929767345960579039983507082721729270936189157428768653067536862726741869826539121463841870455905779277522484601 : Int) * 179507752612781259759558692433315235750929883965925156816547630729826117698923888523973097527191521 * 3660334729063679536162969 := rfl
  have hBridge15 : (q11EdgeS003G010082F04LogP4 * (q11EdgeS003G010082F04LogY ^ 2)) = N3.frac (3638929767345960579039983507082721729270936189157428768653067536862726741869826539121463841870455905779277522484601) (657058461024734704802321768854029792244626794025930881344957620699898001872623294460181171436281405066510484171323130985849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (657058461024734704802321768854029792244626794025930881344957620699898001872623294460181171436281405066510484171323130985849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (657058461024734704802321768854029792244626794025930881344957620699898001872623294460181171436281405066510484171323130985849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3638929767345960579039983507082721729270936189157428768653067536862726741869826539121463841870455905779277522484601 : Int) * 657058461024734704802321768854029792244626794025930881344957620699898001872623294460181171436281405066510484171323130985849 = (3638929767345960579039983507082721729270936189157428768653067536862726741869826539121463841870455905779277522484601 : Int) * 657058461024734704802321768854029792244626794025930881344957620699898001872623294460181171436281405066510484171323130985849 := rfl
  have hBridge19 : (q11EdgeS003G010082F04LogP4 * (q11EdgeS003G010082F04LogY ^ 2)) = q11EdgeS003G010082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082F04LogY ^ 2) 4 q11EdgeS003G010082F04LogP4 q11EdgeS003G010082F04LogP5 q11EdgeS003G010082F04LogP4_exact hBridge19
theorem q11EdgeS003G010082F04LogP6_exact : (q11EdgeS003G010082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G010082F04LogP6 := by
  have hBridge1 : q11EdgeS003G010082F04LogP6 = N3.frac (297281859168622848440534148660264963834682548642882276000668348000934695248443541130235191158530448020407700070156442079098303701651088721) (2405053903913970546029510801228764592223915763065731145489580042568775830039809977541411909401318890729744998822761623301968450832083446219696825681) := rfl
  have hBridge2 : q11EdgeS003G010082F04LogP5 = N3.frac (3638929767345960579039983507082721729270936189157428768653067536862726741869826539121463841870455905779277522484601) (657058461024734704802321768854029792244626794025930881344957620699898001872623294460181171436281405066510484171323130985849) := rfl
  have hBridge3 : q11EdgeS003G010082F04LogY = N3.frac (-285823127739) (1913200127813) := rfl
  have hInt4 : (1913200127813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1913200127813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3660334729063679536162969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-285823127739 : Int) * (-285823127739 : Int) * (3660334729063679536162969 : Int) = (81694860350504711252121 : Int) * 1913200127813 * 1913200127813 := rfl
  have hBridge8 : (q11EdgeS003G010082F04LogY * q11EdgeS003G010082F04LogY) = N3.frac (81694860350504711252121) (3660334729063679536162969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082F04LogY ^ 2) = (q11EdgeS003G010082F04LogY * q11EdgeS003G010082F04LogY) := pow_two q11EdgeS003G010082F04LogY
  have hBridge10 : (q11EdgeS003G010082F04LogY ^ 2) = N3.frac (81694860350504711252121) (3660334729063679536162969) := hBridge9.trans hBridge8
  have hInt11 : (657058461024734704802321768854029792244626794025930881344957620699898001872623294460181171436281405066510484171323130985849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3660334729063679536162969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2405053903913970546029510801228764592223915763065731145489580042568775830039809977541411909401318890729744998822761623301968450832083446219696825681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3638929767345960579039983507082721729270936189157428768653067536862726741869826539121463841870455905779277522484601 : Int) * (81694860350504711252121 : Int) * (2405053903913970546029510801228764592223915763065731145489580042568775830039809977541411909401318890729744998822761623301968450832083446219696825681 : Int) = (297281859168622848440534148660264963834682548642882276000668348000934695248443541130235191158530448020407700070156442079098303701651088721 : Int) * 657058461024734704802321768854029792244626794025930881344957620699898001872623294460181171436281405066510484171323130985849 * 3660334729063679536162969 := rfl
  have hBridge15 : (q11EdgeS003G010082F04LogP5 * (q11EdgeS003G010082F04LogY ^ 2)) = N3.frac (297281859168622848440534148660264963834682548642882276000668348000934695248443541130235191158530448020407700070156442079098303701651088721) (2405053903913970546029510801228764592223915763065731145489580042568775830039809977541411909401318890729744998822761623301968450832083446219696825681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2405053903913970546029510801228764592223915763065731145489580042568775830039809977541411909401318890729744998822761623301968450832083446219696825681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2405053903913970546029510801228764592223915763065731145489580042568775830039809977541411909401318890729744998822761623301968450832083446219696825681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (297281859168622848440534148660264963834682548642882276000668348000934695248443541130235191158530448020407700070156442079098303701651088721 : Int) * 2405053903913970546029510801228764592223915763065731145489580042568775830039809977541411909401318890729744998822761623301968450832083446219696825681 = (297281859168622848440534148660264963834682548642882276000668348000934695248443541130235191158530448020407700070156442079098303701651088721 : Int) * 2405053903913970546029510801228764592223915763065731145489580042568775830039809977541411909401318890729744998822761623301968450832083446219696825681 := rfl
  have hBridge19 : (q11EdgeS003G010082F04LogP5 * (q11EdgeS003G010082F04LogY ^ 2)) = q11EdgeS003G010082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082F04LogY ^ 2) 5 q11EdgeS003G010082F04LogP5 q11EdgeS003G010082F04LogP6 q11EdgeS003G010082F04LogP5_exact hBridge19
def q11EdgeS003G010082F04LogPositive : QI := ⟨((2120869591119 : Rat) / 549755813888), ((1060434795581 : Rat) / 274877906944)⟩
theorem q11EdgeS003G010082F04LogPositive_exact : logPos q11EdgeS003G010082F04LogArgument q11EdgeS003G010082F04LogK = q11EdgeS003G010082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G010082F04LogArgument q11EdgeS003G010082F04LogK q11EdgeS003G010082F04LogDown q11EdgeS003G010082F04LogUp q11EdgeS003G010082F04LogY q11EdgeS003G010082F04LogH0 q11EdgeS003G010082F04LogP6 q11EdgeS003G010082F04LogPositive
    q11EdgeS003G010082F04LogDown_exact q11EdgeS003G010082F04LogUp_exact q11EdgeS003G010082F04LogY_exact q11EdgeS003G010082F04LogH0_exact q11EdgeS003G010082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082F04LogDown = N3.frac (813688500037) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G010082F04LogUp = N3.frac (406844250019) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G010082F04LogY = N3.frac (-285823127739) (1913200127813) := rfl
  have hBridge7 : q11EdgeS003G010082F04LogH0 = N3.frac (254875109284318537581807787525480574941731832643250399631762745398112302737754650307898452119297163024913098473728076579826348) (252967507494522861348893881008801470014181315699983389317808683969460730720959968367169751002968340950606536405959405429551865) := rfl
  have hBridge8 : q11EdgeS003G010082F04LogP6 = N3.frac (297281859168622848440534148660264963834682548642882276000668348000934695248443541130235191158530448020407700070156442079098303701651088721) (2405053903913970546029510801228764592223915763065731145489580042568775830039809977541411909401318890729744998822761623301968450832083446219696825681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (813688500037 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 813688500036 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G010082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1913200127813 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1913200127812 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-285823127739 : Int) * 1 < (0 : Int) * 1913200127813 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 285823127738 rfl
  have hBridge16 : q11EdgeS003G010082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G010082F04LogY) = N3.frac (285823127739) (1913200127813) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-285823127739) (1913200127813))
  have hInt18 : (1913200127813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (252967507494522861348893881008801470014181315699983389317808683969460730720959968367169751002968340950606536405959405429551865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (483977467671057173730154250732212585809073980119764724004808513047453594204024987118125604531946414849092987371754772122708114285312521245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-285823127739 : Int) * (254875109284318537581807787525480574941731832643250399631762745398112302737754650307898452119297163024913098473728076579826348 : Int) * (483977467671057173730154250732212585809073980119764724004808513047453594204024987118125604531946414849092987371754772122708114285312521245 : Int) = (-72849200918463362236810719416440405088933780083474328990112121739665987114880686832995734960734248294170044184430665967826480494841867172 : Int) * 1913200127813 * 252967507494522861348893881008801470014181315699983389317808683969460730720959968367169751002968340950606536405959405429551865 := rfl
  have hBridge22 : (q11EdgeS003G010082F04LogY * q11EdgeS003G010082F04LogH0) = N3.frac (-72849200918463362236810719416440405088933780083474328990112121739665987114880686832995734960734248294170044184430665967826480494841867172) (483977467671057173730154250732212585809073980119764724004808513047453594204024987118125604531946414849092987371754772122708114285312521245) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (483977467671057173730154250732212585809073980119764724004808513047453594204024987118125604531946414849092987371754772122708114285312521245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (483977467671057173730154250732212585809073980119764724004808513047453594204024987118125604531946414849092987371754772122708114285312521245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-72849200918463362236810719416440405088933780083474328990112121739665987114880686832995734960734248294170044184430665967826480494841867172 : Int) * (483977467671057173730154250732212585809073980119764724004808513047453594204024987118125604531946414849092987371754772122708114285312521245 : Int) = (-145698401836926724473621438832880810177867560166948657980224243479331974229761373665991469921468496588340088368861331935652960989683734344 : Int) * 1 * 483977467671057173730154250732212585809073980119764724004808513047453594204024987118125604531946414849092987371754772122708114285312521245 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G010082F04LogY * q11EdgeS003G010082F04LogH0)) = N3.frac (-145698401836926724473621438832880810177867560166948657980224243479331974229761373665991469921468496588340088368861331935652960989683734344) (483977467671057173730154250732212585809073980119764724004808513047453594204024987118125604531946414849092987371754772122708114285312521245) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1913200127813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2405053903913970546029510801228764592223915763065731145489580042568775830039809977541411909401318890729744998822761623301968450832083446219696825681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4601349436365363069619977464580736455294884463812702252270959435902275898875109613910461924567083678054919512588605072234957399226435655508605478570999580765653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (285823127739 : Int) * (297281859168622848440534148660264963834682548642882276000668348000934695248443541130235191158530448020407700070156442079098303701651088721 : Int) * (4601349436365363069619977464580736455294884463812702252270959435902275898875109613910461924567083678054919512588605072234957399226435655508605478570999580765653 : Int) = (84970030807640696750532828917914528471706685379268621866478083280045262691392914597396713477617731644057889736011524006087869200855235676710805131819 : Int) * 1913200127813 * 2405053903913970546029510801228764592223915763065731145489580042568775830039809977541411909401318890729744998822761623301968450832083446219696825681 := rfl
  have hBridge32 : ((-q11EdgeS003G010082F04LogY) * q11EdgeS003G010082F04LogP6) = N3.frac (84970030807640696750532828917914528471706685379268621866478083280045262691392914597396713477617731644057889736011524006087869200855235676710805131819) (4601349436365363069619977464580736455294884463812702252270959435902275898875109613910461924567083678054919512588605072234957399226435655508605478570999580765653) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1913200127813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1913200127813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3660334729063679536162969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-285823127739 : Int) * (-285823127739 : Int) * (3660334729063679536162969 : Int) = (81694860350504711252121 : Int) * 1913200127813 * 1913200127813 := rfl
  have hBridge37 : (q11EdgeS003G010082F04LogY * q11EdgeS003G010082F04LogY) = N3.frac (81694860350504711252121) (3660334729063679536162969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G010082F04LogY ^ 2) = (q11EdgeS003G010082F04LogY * q11EdgeS003G010082F04LogY) := pow_two q11EdgeS003G010082F04LogY
  have hBridge39 : (q11EdgeS003G010082F04LogY ^ 2) = N3.frac (81694860350504711252121) (3660334729063679536162969) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3660334729063679536162969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3660334729063679536162969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3660334729063679536162969 - (81694860350504711252121 : Int) * 1) * (3660334729063679536162969 : Int) = (3578639868713174824910848 : Int) * 1 * 3660334729063679536162969 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G010082F04LogY ^ 2)) = N3.frac (3578639868713174824910848) (3660334729063679536162969) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4601349436365363069619977464580736455294884463812702252270959435902275898875109613910461924567083678054919512588605072234957399226435655508605478570999580765653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3660334729063679536162969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4498652107445420408792815775849743940946192993256974178798806470402807672402776078327222507695439393525107339407608754645533318051637069751111894193370065534976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3578639868713174824910848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (84970030807640696750532828917914528471706685379268621866478083280045262691392914597396713477617731644057889736011524006087869200855235676710805131819 : Int) * 3660334729063679536162969 * (4498652107445420408792815775849743940946192993256974178798806470402807672402776078327222507695439393525107339407608754645533318051637069751111894193370065534976 : Int) = (84970030807640696750532828917914528471706685379268621866478083280045262691392914597396713477617731644057889736011524006087869200855235676710805131819 : Int) * 4601349436365363069619977464580736455294884463812702252270959435902275898875109613910461924567083678054919512588605072234957399226435655508605478570999580765653 * (3578639868713174824910848 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G010082F04LogY) * q11EdgeS003G010082F04LogP6) / ((1 : Rat) - (q11EdgeS003G010082F04LogY ^ 2))) = N3.frac (84970030807640696750532828917914528471706685379268621866478083280045262691392914597396713477617731644057889736011524006087869200855235676710805131819) (4498652107445420408792815775849743940946192993256974178798806470402807672402776078327222507695439393525107339407608754645533318051637069751111894193370065534976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4498652107445420408792815775849743940946192993256974178798806470402807672402776078327222507695439393525107339407608754645533318051637069751111894193370065534976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2249326053722710204396407887924871970473096496628487089399403235201403836201388039163611253847719696762553669703804377322766659025818534875555947096685032767488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (84970030807640696750532828917914528471706685379268621866478083280045262691392914597396713477617731644057889736011524006087869200855235676710805131819 : Int) * (2249326053722710204396407887924871970473096496628487089399403235201403836201388039163611253847719696762553669703804377322766659025818534875555947096685032767488 : Int) = (84970030807640696750532828917914528471706685379268621866478083280045262691392914597396713477617731644057889736011524006087869200855235676710805131819 : Int) * 1 * 4498652107445420408792815775849743940946192993256974178798806470402807672402776078327222507695439393525107339407608754645533318051637069751111894193370065534976 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G010082F04LogY) * q11EdgeS003G010082F04LogP6) / ((1 : Rat) - (q11EdgeS003G010082F04LogY ^ 2)))) = N3.frac (84970030807640696750532828917914528471706685379268621866478083280045262691392914597396713477617731644057889736011524006087869200855235676710805131819) (2249326053722710204396407887924871970473096496628487089399403235201403836201388039163611253847719696762553669703804377322766659025818534875555947096685032767488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS003G010082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS003G010082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G010082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G010082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((406844250019 : Int) * 1099511627776 - (813688500037 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G010082F04LogUp - q11EdgeS003G010082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (813688500037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (813688500037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (813688500037 : Int) = (1 : Int) * 1099511627776 * (813688500037 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G010082F04LogUp - q11EdgeS003G010082F04LogDown) / q11EdgeS003G010082F04LogDown) = N3.frac (1) (813688500037) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (483977467671057173730154250732212585809073980119764724004808513047453594204024987118125604531946414849092987371754772122708114285312521245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2249326053722710204396407887924871970473096496628487089399403235201403836201388039163611253847719696762553669703804377322766659025818534875555947096685032767488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (123712932954749061241802433835867958376020307314566789916967177936077210991076342153998618961624583321940451833709240752752166246420019418155577090317676802211840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-145698401836926724473621438832880810177867560166948657980224243479331974229761373665991469921468496588340088368861331935652960989683734344 : Int) * 2249326053722710204396407887924871970473096496628487089399403235201403836201388039163611253847719696762553669703804377322766659025818534875555947096685032767488 - (84970030807640696750532828917914528471706685379268621866478083280045262691392914597396713477617731644057889736011524006087869200855235676710805131819 : Int) * 483977467671057173730154250732212585809073980119764724004808513047453594204024987118125604531946414849092987371754772122708114285312521245) * (123712932954749061241802433835867958376020307314566789916967177936077210991076342153998618961624583321940451833709240752752166246420019418155577090317676802211840 : Int) = (-37243007834774697624119780227750959305504777606441091228959071667678002332806036877391436252739774957320504629738471962881549327773863854931424952217408961947453 : Int) * 483977467671057173730154250732212585809073980119764724004808513047453594204024987118125604531946414849092987371754772122708114285312521245 * 2249326053722710204396407887924871970473096496628487089399403235201403836201388039163611253847719696762553669703804377322766659025818534875555947096685032767488 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G010082F04LogY * q11EdgeS003G010082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G010082F04LogY) * q11EdgeS003G010082F04LogP6) / ((1 : Rat) - (q11EdgeS003G010082F04LogY ^ 2))))) = N3.frac (-37243007834774697624119780227750959305504777606441091228959071667678002332806036877391436252739774957320504629738471962881549327773863854931424952217408961947453) (123712932954749061241802433835867958376020307314566789916967177936077210991076342153998618961624583321940451833709240752752166246420019418155577090317676802211840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G010082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (123712932954749061241802433835867958376020307314566789916967177936077210991076342153998618961624583321940451833709240752752166246420019418155577090317676802211840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (11798184676623254894428485282503887021638899547058753005692212861640664195163377967262136360323389370149655516978191447520462631837846700492437085181968384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-37243007834774697624119780227750959305504777606441091228959071667678002332806036877391436252739774957320504629738471962881549327773863854931424952217408961947453 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 123712932954749061241802433835867958376020307314566789916967177936077210991076342153998618961624583321940451833709240752752166246420019418155577090317676802211840) * (11798184676623254894428485282503887021638899547058753005692212861640664195163377967262136360323389370149655516978191447520462631837846700492437085181968384000000000000000000000 : Int) = (45515500662187618060463465260968004828712738141461522651730871844695526614901703799130247906671884124936408673497746201003697716949578458358701407069592136704696989317118754643 : Int) * 123712932954749061241802433835867958376020307314566789916967177936077210991076342153998618961624583321940451833709240752752166246420019418155577090317676802211840 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G010082F04LogY * q11EdgeS003G010082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G010082F04LogY) * q11EdgeS003G010082F04LogP6) / ((1 : Rat) - (q11EdgeS003G010082F04LogY ^ 2))))) + ((q11EdgeS003G010082F04LogK : Rat) * L2.lo)) = N3.frac (45515500662187618060463465260968004828712738141461522651730871844695526614901703799130247906671884124936408673497746201003697716949578458358701407069592136704696989317118754643) (11798184676623254894428485282503887021638899547058753005692212861640664195163377967262136360323389370149655516978191447520462631837846700492437085181968384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (483977467671057173730154250732212585809073980119764724004808513047453594204024987118125604531946414849092987371754772122708114285312521245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2249326053722710204396407887924871970473096496628487089399403235201403836201388039163611253847719696762553669703804377322766659025818534875555947096685032767488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (123712932954749061241802433835867958376020307314566789916967177936077210991076342153998618961624583321940451833709240752752166246420019418155577090317676802211840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-145698401836926724473621438832880810177867560166948657980224243479331974229761373665991469921468496588340088368861331935652960989683734344 : Int) * 2249326053722710204396407887924871970473096496628487089399403235201403836201388039163611253847719696762553669703804377322766659025818534875555947096685032767488 + (84970030807640696750532828917914528471706685379268621866478083280045262691392914597396713477617731644057889736011524006087869200855235676710805131819 : Int) * 483977467671057173730154250732212585809073980119764724004808513047453594204024987118125604531946414849092987371754772122708114285312521245) * (123712932954749061241802433835867958376020307314566789916967177936077210991076342153998618961624583321940451833709240752752166246420019418155577090317676802211840 : Int) = (-37243007825427994235279303585192348124534179474553355837239523262365413172001057981338215647026136474782554148892104091920281687104198242837349027779220397447363 : Int) * 483977467671057173730154250732212585809073980119764724004808513047453594204024987118125604531946414849092987371754772122708114285312521245 * 2249326053722710204396407887924871970473096496628487089399403235201403836201388039163611253847719696762553669703804377322766659025818534875555947096685032767488 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G010082F04LogY * q11EdgeS003G010082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G010082F04LogY) * q11EdgeS003G010082F04LogP6) / ((1 : Rat) - (q11EdgeS003G010082F04LogY ^ 2))))) = N3.frac (-37243007825427994235279303585192348124534179474553355837239523262365413172001057981338215647026136474782554148892104091920281687104198242837349027779220397447363) (123712932954749061241802433835867958376020307314566789916967177936077210991076342153998618961624583321940451833709240752752166246420019418155577090317676802211840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (123712932954749061241802433835867958376020307314566789916967177936077210991076342153998618961624583321940451833709240752752166246420019418155577090317676802211840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (813688500037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (123712932954749061241802433835867958376020307314566789916967177936077210991076342153998618961624583321940451833709240752752166246420019418155577090317676802211840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-37243007825427994235279303585192348124534179474553355837239523262365413172001057981338215647026136474782554148892104091920281687104198242837349027779220397447363 : Int) * 813688500037 + (1 : Int) * 123712932954749061241802433835867958376020307314566789916967177936077210991076342153998618961624583321940451833709240752752166246420019418155577090317676802211840) * (123712932954749061241802433835867958376020307314566789916967177936077210991076342153998618961624583321940451833709240752752166246420019418155577090317676802211840 : Int) = (-37243007825275954562911900588389261288534710703095924691573040526616650203477632885425332997701214270601712878839437346793908915235016886965586910886944816847043 : Int) * 123712932954749061241802433835867958376020307314566789916967177936077210991076342153998618961624583321940451833709240752752166246420019418155577090317676802211840 * 813688500037 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G010082F04LogY * q11EdgeS003G010082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G010082F04LogY) * q11EdgeS003G010082F04LogP6) / ((1 : Rat) - (q11EdgeS003G010082F04LogY ^ 2))))) + ((q11EdgeS003G010082F04LogUp - q11EdgeS003G010082F04LogDown) / q11EdgeS003G010082F04LogDown)) = N3.frac (-37243007825275954562911900588389261288534710703095924691573040526616650203477632885425332997701214270601712878839437346793908915235016886965586910886944816847043) (123712932954749061241802433835867958376020307314566789916967177936077210991076342153998618961624583321940451833709240752752166246420019418155577090317676802211840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G010082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (123712932954749061241802433835867958376020307314566789916967177936077210991076342153998618961624583321940451833709240752752166246420019418155577090317676802211840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (11798184676623254894428485282503887021638899547058753005692212861640664195163377967262136360323389370149655516978191447520462631837846700492437085181968384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-37243007825275954562911900588389261288534710703095924691573040526616650203477632885425332997701214270601712878839437346793908915235016886965586910886944816847043 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 123712932954749061241802433835867958376020307314566789916967177936077210991076342153998618961624583321940451833709240752752166246420019418155577090317676802211840) * (11798184676623254894428485282503887021638899547058753005692212861640664195163377967262136360323389370149655516978191447520462631837846700492437085181968384000000000000000000000 : Int) = (45515500663093488790095857880777173871721626529748148922753873800199825098638715428195052605709914629129026420296145374360639237978202269363564291477492399690817543529870721197 : Int) * 123712932954749061241802433835867958376020307314566789916967177936077210991076342153998618961624583321940451833709240752752166246420019418155577090317676802211840 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G010082F04LogY * q11EdgeS003G010082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G010082F04LogY) * q11EdgeS003G010082F04LogP6) / ((1 : Rat) - (q11EdgeS003G010082F04LogY ^ 2))))) + ((q11EdgeS003G010082F04LogUp - q11EdgeS003G010082F04LogDown) / q11EdgeS003G010082F04LogDown)) + ((q11EdgeS003G010082F04LogK : Rat) * L2.hi)) = N3.frac (45515500663093488790095857880777173871721626529748148922753873800199825098638715428195052605709914629129026420296145374360639237978202269363564291477492399690817543529870721197) (11798184676623254894428485282503887021638899547058753005692212861640664195163377967262136360323389370149655516978191447520462631837846700492437085181968384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (11798184676623254894428485282503887021638899547058753005692212861640664195163377967262136360323389370149655516978191447520462631837846700492437085181968384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4241739182238 : Int) * 11798184676623254894428485282503887021638899547058753005692212861640664195163377967262136360323389370149655516978191447520462631837846700492437085181968384000000000000000000000 ≤ (45515500662187618060463465260968004828712738141461522651730871844695526614901703799130247906671884124936408673497746201003697716949578458358701407069592136704696989317118754643 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8686135665446493483503482450043601353176153971195302972529557256630148757301188084240508778622372820592921447243105014980789701403823777201923769260939956911724579822887763968 rfl
  have hInt115 : (45515500662187618060463465260968004828712738141461522651730871844695526614901703799130247906671884124936408673497746201003697716949578458358701407069592136704696989317118754643 : Int) * 1099511627776 < ((4241739182238 : Int)+1) * 11798184676623254894428485282503887021638899547058753005692212861640664195163377967262136360323389370149655516978191447520462631837846700492437085181968384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3112049011176761410925002832460285668462745575863450033162655605010515437862189883021627581701016549556734069735086432539672930434022923290513315921028427088275420177112236031 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G010082F04LogY * q11EdgeS003G010082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G010082F04LogY) * q11EdgeS003G010082F04LogP6) / ((1 : Rat) - (q11EdgeS003G010082F04LogY ^ 2))))) + ((q11EdgeS003G010082F04LogK : Rat) * L2.lo))) = N3.frac (4241739182238) 1099511627776 := root129_rdn_cert (4241739182238 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (11798184676623254894428485282503887021638899547058753005692212861640664195163377967262136360323389370149655516978191447520462631837846700492437085181968384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4241739182324 : Int)-1) * 11798184676623254894428485282503887021638899547058753005692212861640664195163377967262136360323389370149655516978191447520462631837846700492437085181968384000000000000000000000 < (45515500663093488790095857880777173871721626529748148922753873800199825098638715428195052605709914629129026420296145374360639237978202269363564291477492399690817543529870721197 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1855838645214634960990790405864229155203275375067118323253812835824011939298988097797619145101407782725490112800414030764966322296226522361719638921520374745893542156537167871 rfl
  have hInt119 : (45515500663093488790095857880777173871721626529748148922753873800199825098638715428195052605709914629129026420296145374360639237978202269363564291477492399690817543529870721197 : Int) * 1099511627776 ≤ (4241739182324 : Int) * 11798184676623254894428485282503887021638899547058753005692212861640664195163377967262136360323389370149655516978191447520462631837846700492437085181968384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9942346031408619933437694876639657866435624171991634682438400025816652255864389869464517215221981587424165404177777416755496309541620178130717446260448009254106457843462832128 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G010082F04LogY * q11EdgeS003G010082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G010082F04LogY) * q11EdgeS003G010082F04LogP6) / ((1 : Rat) - (q11EdgeS003G010082F04LogY ^ 2))))) + ((q11EdgeS003G010082F04LogUp - q11EdgeS003G010082F04LogDown) / q11EdgeS003G010082F04LogDown)) + ((q11EdgeS003G010082F04LogK : Rat) * L2.hi))) = N3.frac (4241739182324) 1099511627776 := root129_rup_cert (4241739182324 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G010082F04LogPositive.lo = N3.frac (2120869591119) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G010082F04LogPositive.hi = N3.frac (1060434795581) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4241739182238 : Int) * 549755813888 = (2120869591119 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G010082F04LogY * q11EdgeS003G010082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G010082F04LogY) * q11EdgeS003G010082F04LogP6) / ((1 : Rat) - (q11EdgeS003G010082F04LogY ^ 2))))) + ((q11EdgeS003G010082F04LogK : Rat) * L2.lo))) = q11EdgeS003G010082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4241739182324 : Int) * 274877906944 = (1060434795581 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G010082F04LogY * q11EdgeS003G010082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G010082F04LogY) * q11EdgeS003G010082F04LogP6) / ((1 : Rat) - (q11EdgeS003G010082F04LogY ^ 2))))) + ((q11EdgeS003G010082F04LogUp - q11EdgeS003G010082F04LogDown) / q11EdgeS003G010082F04LogDown)) + ((q11EdgeS003G010082F04LogK : Rat) * L2.hi))) = q11EdgeS003G010082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G010082F04LogValue : QI := ⟨((2120869591119 : Rat) / 549755813888), ((1060434795581 : Rat) / 274877906944)⟩
theorem q11EdgeS003G010082F04LogValue_exact : logI q11EdgeS003G010082F04LogArgument = q11EdgeS003G010082F04LogValue := by
  refine q11LogI082_exact q11EdgeS003G010082F04LogArgument q11EdgeS003G010082F04LogK q11EdgeS003G010082F04LogPositive q11EdgeS003G010082F04LogValue q11EdgeS003G010082F04LogK_exact q11EdgeS003G010082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082F04LogArgument = N3.frac (4730286847079977735808396594452390423388681) (99873242932482800886878219161242025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (99873242932482800886878219161242025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99873242932482800886878219161242024999999 rfl
  have hInt7 : (0 : Int) * 99873242932482800886878219161242025000000 < (4730286847079977735808396594452390423388681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4730286847079977735808396594452390423388680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G010082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G010082F04LogPositive.lo = N3.frac (2120869591119) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G010082F04LogPositive.hi = N3.frac (1060434795581) (274877906944) := rfl
  have hBridge11 : q11EdgeS003G010082F04LogValue.lo = N3.frac (2120869591119) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G010082F04LogValue.hi = N3.frac (1060434795581) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2120869591119 : Int) * 549755813888 = (2120869591119 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G010082F04LogPositive.lo = q11EdgeS003G010082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1060434795581 : Int) * 274877906944 = (1060434795581 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS003G010082F04LogPositive.hi = q11EdgeS003G010082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G010082F04AtanMagnitude : Rat := ((2173592970997054227709 : Rat) / 76029228012500000000)
def q11EdgeS003G010082F04AtanReduced : Rat := ((76029228012500000000 : Rat) / 2173592970997054227709)
def q11EdgeS003G010082F04AtanRatio : Rat := ((76029228012500000000 : Rat) / 2173592970997054227709)
def q11EdgeS003G010082F04AtanDown : Rat := ((38459371817 : Rat) / 1099511627776)
def q11EdgeS003G010082F04AtanUp : Rat := ((19229685909 : Rat) / 549755813888)
def q11EdgeS003G010082F04AtanIndex : Nat := 0
theorem q11EdgeS003G010082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G010082F04AtanArgument = q11EdgeS003G010082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS003G010082F04AtanArgument = N3.frac (2173592970997054227709) (76029228012500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (76029228012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76029228012499999999 rfl
  have hInt5 : (0 : Int) * 76029228012500000000 ≤ (2173592970997054227709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2173592970997054227709 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G010082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G010082F04AtanMagnitude = N3.frac (2173592970997054227709) (76029228012500000000) := rfl
  have hInt8 : (76029228012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (76029228012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2173592970997054227709 : Int) * 76029228012500000000 = (2173592970997054227709 : Int) * 76029228012500000000 := rfl
  have hBridge11 : q11EdgeS003G010082F04AtanArgument = q11EdgeS003G010082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G010082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS003G010082F04AtanMagnitude = q11EdgeS003G010082F04AtanReduced := by
  have hBridge1 : q11EdgeS003G010082F04AtanMagnitude = N3.frac (2173592970997054227709) (76029228012500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (76029228012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76029228012499999999 rfl
  have hInt5 : (1 : Int) * 76029228012500000000 < (2173592970997054227709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2097563742984554227708 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G010082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (76029228012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2173592970997054227709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2173592970997054227709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 76029228012500000000 * (2173592970997054227709 : Int) = (76029228012500000000 : Int) * 1 * (2173592970997054227709 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G010082F04AtanMagnitude) = N3.frac (76029228012500000000) (2173592970997054227709) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G010082F04AtanReduced = N3.frac (76029228012500000000) (2173592970997054227709) := rfl
  have hInt14 : (2173592970997054227709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2173592970997054227709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (76029228012500000000 : Int) * 2173592970997054227709 = (76029228012500000000 : Int) * 2173592970997054227709 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G010082F04AtanMagnitude) = q11EdgeS003G010082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G010082F04AtanIndex_exact : atIdx q11EdgeS003G010082F04AtanReduced = q11EdgeS003G010082F04AtanIndex := by
  have hBridge1 : q11EdgeS003G010082F04AtanReduced = N3.frac (76029228012500000000) (2173592970997054227709) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2173592970997054227709 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2173592970997054227708 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (76029228012500000000 : Int) * 8 < (1 : Int) * 2173592970997054227709 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1565359146897054227708 rfl
  have hBridge13 : q11EdgeS003G010082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G010082F04AtanIndex]
theorem q11EdgeS003G010082F04AtanRatio_exact : (q11EdgeS003G010082F04AtanReduced - (q11EdgeS003G010082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS003G010082F04AtanReduced * ((q11EdgeS003G010082F04AtanIndex : Rat) / 4)) = q11EdgeS003G010082F04AtanRatio := by
  have hBridge1 : q11EdgeS003G010082F04AtanReduced = N3.frac (76029228012500000000) (2173592970997054227709) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G010082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G010082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G010082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G010082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2173592970997054227709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2173592970997054227709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((76029228012500000000 : Int) * 1 - (0 : Int) * 2173592970997054227709) * (2173592970997054227709 : Int) = (76029228012500000000 : Int) * 2173592970997054227709 * 1 := rfl
  have hBridge16 : (q11EdgeS003G010082F04AtanReduced - ((q11EdgeS003G010082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (76029228012500000000) (2173592970997054227709) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2173592970997054227709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (76029228012500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2173592970997054227709 * 1 := rfl
  have hBridge22 : (q11EdgeS003G010082F04AtanReduced * ((q11EdgeS003G010082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G010082F04AtanReduced * ((q11EdgeS003G010082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2173592970997054227709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2173592970997054227709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (76029228012500000000 : Int) * 1 * (2173592970997054227709 : Int) = (76029228012500000000 : Int) * 2173592970997054227709 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G010082F04AtanReduced - ((q11EdgeS003G010082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G010082F04AtanReduced * ((q11EdgeS003G010082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (76029228012500000000) (2173592970997054227709) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G010082F04AtanRatio = N3.frac (76029228012500000000) (2173592970997054227709) := rfl
  have hInt35 : (2173592970997054227709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2173592970997054227709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (76029228012500000000 : Int) * 2173592970997054227709 = (76029228012500000000 : Int) * 2173592970997054227709 := rfl
  have hBridge38 : ((q11EdgeS003G010082F04AtanReduced - ((q11EdgeS003G010082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G010082F04AtanReduced * ((q11EdgeS003G010082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G010082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G010082F04AtanDown_exact : rdn q11EdgeS003G010082F04AtanRatio = q11EdgeS003G010082F04AtanDown := by
  have hBridge1 : q11EdgeS003G010082F04AtanRatio = N3.frac (76029228012500000000) (2173592970997054227709) := rfl
  have hInt2 : 0 < (2173592970997054227709 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (38459371817 : Int) * 2173592970997054227709 ≤ (76029228012500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 183126520027784922747 rfl
  have hInt4 : (76029228012500000000 : Int) * 1099511627776 < ((38459371817 : Int)+1) * 2173592970997054227709 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1990466450969269304961 rfl
  have hBridge5 : (rdn q11EdgeS003G010082F04AtanRatio) = N3.frac (38459371817) 1099511627776 := root129_rdn_cert (38459371817 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G010082F04AtanDown = N3.frac (38459371817) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (38459371817 : Int) * 1099511627776 = (38459371817 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G010082F04AtanRatio) = q11EdgeS003G010082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G010082F04AtanUp_exact : rup q11EdgeS003G010082F04AtanRatio = q11EdgeS003G010082F04AtanUp := by
  have hBridge1 : q11EdgeS003G010082F04AtanRatio = N3.frac (76029228012500000000) (2173592970997054227709) := rfl
  have hInt2 : 0 < (2173592970997054227709 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((38459371818 : Int)-1) * 2173592970997054227709 < (76029228012500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 183126520027784922746 rfl
  have hInt4 : (76029228012500000000 : Int) * 1099511627776 ≤ (38459371818 : Int) * 2173592970997054227709 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1990466450969269304962 rfl
  have hBridge5 : (rup q11EdgeS003G010082F04AtanRatio) = N3.frac (38459371818) 1099511627776 := root129_rup_cert (38459371818 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G010082F04AtanUp = N3.frac (19229685909) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (38459371818 : Int) * 549755813888 = (19229685909 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G010082F04AtanRatio) = q11EdgeS003G010082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G010082F04AtanH0 : Rat := ((8943849410720949422380712547029509054579192829060603379158449422255967946159288874820865592067631113167305964170697212654293 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G010082F04AtanH1 : Rat := ((2465255532191070853363546727659829991521746992085219279152623392502765220059396769545624052593993723 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G010082F04AtanH2 : Rat := ((1223355971313864104197340867189560675723901622825600040840468165293088309813 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G010082F04AtanH3 : Rat := ((144551112352549154139807106256998455784719374796319 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G010082F04AtanH4 : Rat := ((13284871906235896636834535 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G010082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G010082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G010082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G010082F04AtanP1 : Rat := ((1479123280558253881489 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G010082F04AtanP2 : Rat := ((2187805679089411024833129324037534456857121 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G010082F04AtanP3 : Rat := ((3236034313278708060614680926126584622601783744542949210139733169 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G010082F04AtanP4 : Rat := ((4786493689455878936798255056303208656407731641797315109941377602083967077657008408641 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G010082F04AtanP5 : Rat := ((7079814248319359749141296326033491061693683511099710561033284794856575036927230948773969494427749297546449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G010082F04AtanP6 : Rat := ((10471918076717199663995260880036088697732375134819406674511523630543661469438175079685275922011710859994969599458218338518782561 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G010082F04AtanH6_exact : hsum (-q11EdgeS003G010082F04AtanDown ^ 2) 6 0 = q11EdgeS003G010082F04AtanH6 := by
  have hBridge1 : q11EdgeS003G010082F04AtanDown = N3.frac (38459371817) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38459371817 : Int) * (38459371817 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1479123280558253881489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G010082F04AtanDown * q11EdgeS003G010082F04AtanDown) = N3.frac (1479123280558253881489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082F04AtanDown ^ 2) = (q11EdgeS003G010082F04AtanDown * q11EdgeS003G010082F04AtanDown) := pow_two q11EdgeS003G010082F04AtanDown
  have hBridge8 : (q11EdgeS003G010082F04AtanDown ^ 2) = N3.frac (1479123280558253881489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082F04AtanDown ^ 2)) = N3.frac (-1479123280558253881489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1479123280558253881489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G010082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G010082F04AtanH5_exact : hsum (-q11EdgeS003G010082F04AtanDown ^ 2) 5 1 = q11EdgeS003G010082F04AtanH5 := by
  have hBridge1 : q11EdgeS003G010082F04AtanDown = N3.frac (38459371817) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38459371817 : Int) * (38459371817 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1479123280558253881489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G010082F04AtanDown * q11EdgeS003G010082F04AtanDown) = N3.frac (1479123280558253881489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082F04AtanDown ^ 2) = (q11EdgeS003G010082F04AtanDown * q11EdgeS003G010082F04AtanDown) := pow_two q11EdgeS003G010082F04AtanDown
  have hBridge8 : (q11EdgeS003G010082F04AtanDown ^ 2) = N3.frac (1479123280558253881489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082F04AtanDown ^ 2)) = N3.frac (-1479123280558253881489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1479123280558253881489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G010082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1479123280558253881489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G010082F04AtanDown ^ 2)) * q11EdgeS003G010082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G010082F04AtanDown ^ 2)) * q11EdgeS003G010082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G010082F04AtanDown ^ 2)) * q11EdgeS003G010082F04AtanH6)) = q11EdgeS003G010082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G010082F04AtanDown ^ 2) 5 0 q11EdgeS003G010082F04AtanH6 q11EdgeS003G010082F04AtanH5 q11EdgeS003G010082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b961cdabd5a4c88b : q11EdgeS003G010082F04AtanH4 = N3.frac (13284871906235896636834535) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G010082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082F04AtanH4_exact : hsum (-q11EdgeS003G010082F04AtanDown ^ 2) 4 2 = q11EdgeS003G010082F04AtanH4 := by
  have hBridge1 : q11EdgeS003G010082F04AtanDown = N3.frac (38459371817) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38459371817 : Int) * (38459371817 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1479123280558253881489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G010082F04AtanDown * q11EdgeS003G010082F04AtanDown) = N3.frac (1479123280558253881489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082F04AtanDown ^ 2) = (q11EdgeS003G010082F04AtanDown * q11EdgeS003G010082F04AtanDown) := pow_two q11EdgeS003G010082F04AtanDown
  have hBridge8 : (q11EdgeS003G010082F04AtanDown ^ 2) = N3.frac (1479123280558253881489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082F04AtanDown ^ 2)) = N3.frac (-1479123280558253881489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1479123280558253881489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082F04AtanH4 = N3.frac (13284871906235896636834535) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b961cdabd5a4c88b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G010082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1479123280558253881489 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1479123280558253881489 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G010082F04AtanDown ^ 2)) * q11EdgeS003G010082F04AtanH5) = N3.frac (-1479123280558253881489) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1479123280558253881489 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13284871906235896636834535 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G010082F04AtanDown ^ 2)) * q11EdgeS003G010082F04AtanH5)) = N3.frac (13284871906235896636834535) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13284871906235896636834535 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13284871906235896636834535 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G010082F04AtanDown ^ 2)) * q11EdgeS003G010082F04AtanH5)) = q11EdgeS003G010082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G010082F04AtanDown ^ 2) 4 1 q11EdgeS003G010082F04AtanH5 q11EdgeS003G010082F04AtanH4 q11EdgeS003G010082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_43b02dacfd20a9fa : q11EdgeS003G010082F04AtanH3 = N3.frac (144551112352549154139807106256998455784719374796319) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G010082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082F04AtanH3_exact : hsum (-q11EdgeS003G010082F04AtanDown ^ 2) 3 3 = q11EdgeS003G010082F04AtanH3 := by
  have hBridge1 : q11EdgeS003G010082F04AtanDown = N3.frac (38459371817) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38459371817 : Int) * (38459371817 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1479123280558253881489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G010082F04AtanDown * q11EdgeS003G010082F04AtanDown) = N3.frac (1479123280558253881489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082F04AtanDown ^ 2) = (q11EdgeS003G010082F04AtanDown * q11EdgeS003G010082F04AtanDown) := pow_two q11EdgeS003G010082F04AtanDown
  have hBridge8 : (q11EdgeS003G010082F04AtanDown ^ 2) = N3.frac (1479123280558253881489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082F04AtanDown ^ 2)) = N3.frac (-1479123280558253881489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1479123280558253881489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082F04AtanH3 = N3.frac (144551112352549154139807106256998455784719374796319) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_43b02dacfd20a9fa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G010082F04AtanH4 = N3.frac (13284871906235896636834535) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b961cdabd5a4c88b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1479123280558253881489 : Int) * (13284871906235896636834535 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-19649963315747823193956025987651880173992422615 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G010082F04AtanDown ^ 2)) * q11EdgeS003G010082F04AtanH4) = N3.frac (-19649963315747823193956025987651880173992422615) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-19649963315747823193956025987651880173992422615 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144551112352549154139807106256998455784719374796319 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G010082F04AtanDown ^ 2)) * q11EdgeS003G010082F04AtanH4)) = N3.frac (144551112352549154139807106256998455784719374796319) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144551112352549154139807106256998455784719374796319 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144551112352549154139807106256998455784719374796319 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G010082F04AtanDown ^ 2)) * q11EdgeS003G010082F04AtanH4)) = q11EdgeS003G010082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G010082F04AtanDown ^ 2) 3 2 q11EdgeS003G010082F04AtanH4 q11EdgeS003G010082F04AtanH3 q11EdgeS003G010082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6530df0bd688a8a1 : q11EdgeS003G010082F04AtanH2 = N3.frac (1223355971313864104197340867189560675723901622825600040840468165293088309813) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G010082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082F04AtanH2_exact : hsum (-q11EdgeS003G010082F04AtanDown ^ 2) 2 4 = q11EdgeS003G010082F04AtanH2 := by
  have hBridge1 : q11EdgeS003G010082F04AtanDown = N3.frac (38459371817) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38459371817 : Int) * (38459371817 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1479123280558253881489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G010082F04AtanDown * q11EdgeS003G010082F04AtanDown) = N3.frac (1479123280558253881489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082F04AtanDown ^ 2) = (q11EdgeS003G010082F04AtanDown * q11EdgeS003G010082F04AtanDown) := pow_two q11EdgeS003G010082F04AtanDown
  have hBridge8 : (q11EdgeS003G010082F04AtanDown ^ 2) = N3.frac (1479123280558253881489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082F04AtanDown ^ 2)) = N3.frac (-1479123280558253881489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1479123280558253881489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082F04AtanH2 = N3.frac (1223355971313864104197340867189560675723901622825600040840468165293088309813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6530df0bd688a8a1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G010082F04AtanH3 = N3.frac (144551112352549154139807106256998455784719374796319) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_43b02dacfd20a9fa
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1479123280558253881489 : Int) * (144551112352549154139807106256998455784719374796319 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-213808915511247240776860165056371148908943541840779427560986440539438991 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G010082F04AtanDown ^ 2)) * q11EdgeS003G010082F04AtanH3) = N3.frac (-213808915511247240776860165056371148908943541840779427560986440539438991) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-213808915511247240776860165056371148908943541840779427560986440539438991 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223355971313864104197340867189560675723901622825600040840468165293088309813 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G010082F04AtanDown ^ 2)) * q11EdgeS003G010082F04AtanH3)) = N3.frac (1223355971313864104197340867189560675723901622825600040840468165293088309813) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223355971313864104197340867189560675723901622825600040840468165293088309813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223355971313864104197340867189560675723901622825600040840468165293088309813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G010082F04AtanDown ^ 2)) * q11EdgeS003G010082F04AtanH3)) = q11EdgeS003G010082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G010082F04AtanDown ^ 2) 2 3 q11EdgeS003G010082F04AtanH3 q11EdgeS003G010082F04AtanH2 q11EdgeS003G010082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0c60225bf449c7f2 : q11EdgeS003G010082F04AtanH1 = N3.frac (2465255532191070853363546727659829991521746992085219279152623392502765220059396769545624052593993723) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G010082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082F04AtanH1_exact : hsum (-q11EdgeS003G010082F04AtanDown ^ 2) 1 5 = q11EdgeS003G010082F04AtanH1 := by
  have hBridge1 : q11EdgeS003G010082F04AtanDown = N3.frac (38459371817) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38459371817 : Int) * (38459371817 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1479123280558253881489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G010082F04AtanDown * q11EdgeS003G010082F04AtanDown) = N3.frac (1479123280558253881489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082F04AtanDown ^ 2) = (q11EdgeS003G010082F04AtanDown * q11EdgeS003G010082F04AtanDown) := pow_two q11EdgeS003G010082F04AtanDown
  have hBridge8 : (q11EdgeS003G010082F04AtanDown ^ 2) = N3.frac (1479123280558253881489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082F04AtanDown ^ 2)) = N3.frac (-1479123280558253881489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1479123280558253881489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082F04AtanH1 = N3.frac (2465255532191070853363546727659829991521746992085219279152623392502765220059396769545624052593993723) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0c60225bf449c7f2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G010082F04AtanH2 = N3.frac (1223355971313864104197340867189560675723901622825600040840468165293088309813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6530df0bd688a8a1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1479123280558253881489 : Int) * (1223355971313864104197340867189560675723901622825600040840468165293088309813 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-1809494297580291802703342966002700844376731236714670136209664531898563217243065730897157817751557 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G010082F04AtanDown ^ 2)) * q11EdgeS003G010082F04AtanH2) = N3.frac (-1809494297580291802703342966002700844376731236714670136209664531898563217243065730897157817751557) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-1809494297580291802703342966002700844376731236714670136209664531898563217243065730897157817751557 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2465255532191070853363546727659829991521746992085219279152623392502765220059396769545624052593993723 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G010082F04AtanDown ^ 2)) * q11EdgeS003G010082F04AtanH2)) = N3.frac (2465255532191070853363546727659829991521746992085219279152623392502765220059396769545624052593993723) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2465255532191070853363546727659829991521746992085219279152623392502765220059396769545624052593993723 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2465255532191070853363546727659829991521746992085219279152623392502765220059396769545624052593993723 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G010082F04AtanDown ^ 2)) * q11EdgeS003G010082F04AtanH2)) = q11EdgeS003G010082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G010082F04AtanDown ^ 2) 1 4 q11EdgeS003G010082F04AtanH2 q11EdgeS003G010082F04AtanH1 q11EdgeS003G010082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_81dcdc33124be505 : q11EdgeS003G010082F04AtanH0 = N3.frac (8943849410720949422380712547029509054579192829060603379158449422255967946159288874820865592067631113167305964170697212654293) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G010082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082F04AtanH0_exact : hsum (-q11EdgeS003G010082F04AtanDown ^ 2) 0 6 = q11EdgeS003G010082F04AtanH0 := by
  have hBridge1 : q11EdgeS003G010082F04AtanDown = N3.frac (38459371817) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38459371817 : Int) * (38459371817 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1479123280558253881489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G010082F04AtanDown * q11EdgeS003G010082F04AtanDown) = N3.frac (1479123280558253881489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082F04AtanDown ^ 2) = (q11EdgeS003G010082F04AtanDown * q11EdgeS003G010082F04AtanDown) := pow_two q11EdgeS003G010082F04AtanDown
  have hBridge8 : (q11EdgeS003G010082F04AtanDown ^ 2) = N3.frac (1479123280558253881489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082F04AtanDown ^ 2)) = N3.frac (-1479123280558253881489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1479123280558253881489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082F04AtanH0 = N3.frac (8943849410720949422380712547029509054579192829060603379158449422255967946159288874820865592067631113167305964170697212654293) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_81dcdc33124be505
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G010082F04AtanH1 = N3.frac (2465255532191070853363546727659829991521746992085219279152623392502765220059396769545624052593993723) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0c60225bf449c7f2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1479123280558253881489 : Int) * (2465255532191070853363546727659829991521746992085219279152623392502765220059396769545624052593993723 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-3646416850188840777047383960927089973237743092656092799785248157376064129065864570855557048046472758098526714872851893547 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G010082F04AtanDown ^ 2)) * q11EdgeS003G010082F04AtanH1) = N3.frac (-3646416850188840777047383960927089973237743092656092799785248157376064129065864570855557048046472758098526714872851893547) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-3646416850188840777047383960927089973237743092656092799785248157376064129065864570855557048046472758098526714872851893547 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8943849410720949422380712547029509054579192829060603379158449422255967946159288874820865592067631113167305964170697212654293 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G010082F04AtanDown ^ 2)) * q11EdgeS003G010082F04AtanH1)) = N3.frac (8943849410720949422380712547029509054579192829060603379158449422255967946159288874820865592067631113167305964170697212654293) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8943849410720949422380712547029509054579192829060603379158449422255967946159288874820865592067631113167305964170697212654293 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8943849410720949422380712547029509054579192829060603379158449422255967946159288874820865592067631113167305964170697212654293 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G010082F04AtanDown ^ 2)) * q11EdgeS003G010082F04AtanH1)) = q11EdgeS003G010082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G010082F04AtanDown ^ 2) 0 5 q11EdgeS003G010082F04AtanH1 q11EdgeS003G010082F04AtanH0 q11EdgeS003G010082F04AtanH1_exact hBridge33
theorem q11EdgeS003G010082F04AtanP0_exact : (q11EdgeS003G010082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G010082F04AtanP0 := by
  have hBridge1 : q11EdgeS003G010082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G010082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b796fd61f0ac52ef : q11EdgeS003G010082F04AtanP1 = N3.frac (1479123280558253881489) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G010082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082F04AtanP1_exact : (q11EdgeS003G010082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G010082F04AtanP1 := by
  have hBridge1 : q11EdgeS003G010082F04AtanP1 = N3.frac (1479123280558253881489) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b796fd61f0ac52ef
  have hBridge2 : q11EdgeS003G010082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G010082F04AtanDown = N3.frac (38459371817) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38459371817 : Int) * (38459371817 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1479123280558253881489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G010082F04AtanDown * q11EdgeS003G010082F04AtanDown) = N3.frac (1479123280558253881489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082F04AtanDown ^ 2) = (q11EdgeS003G010082F04AtanDown * q11EdgeS003G010082F04AtanDown) := pow_two q11EdgeS003G010082F04AtanDown
  have hBridge10 : (q11EdgeS003G010082F04AtanDown ^ 2) = N3.frac (1479123280558253881489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1479123280558253881489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1479123280558253881489 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082F04AtanP0 * (q11EdgeS003G010082F04AtanDown ^ 2)) = N3.frac (1479123280558253881489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1479123280558253881489 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1479123280558253881489 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G010082F04AtanP0 * (q11EdgeS003G010082F04AtanDown ^ 2)) = q11EdgeS003G010082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082F04AtanDown ^ 2) 0 q11EdgeS003G010082F04AtanP0 q11EdgeS003G010082F04AtanP1 q11EdgeS003G010082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2d6bb31175d2fbea : q11EdgeS003G010082F04AtanP2 = N3.frac (2187805679089411024833129324037534456857121) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G010082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082F04AtanP2_exact : (q11EdgeS003G010082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G010082F04AtanP2 := by
  have hBridge1 : q11EdgeS003G010082F04AtanP2 = N3.frac (2187805679089411024833129324037534456857121) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2d6bb31175d2fbea
  have hBridge2 : q11EdgeS003G010082F04AtanP1 = N3.frac (1479123280558253881489) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b796fd61f0ac52ef
  have hBridge3 : q11EdgeS003G010082F04AtanDown = N3.frac (38459371817) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38459371817 : Int) * (38459371817 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1479123280558253881489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G010082F04AtanDown * q11EdgeS003G010082F04AtanDown) = N3.frac (1479123280558253881489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082F04AtanDown ^ 2) = (q11EdgeS003G010082F04AtanDown * q11EdgeS003G010082F04AtanDown) := pow_two q11EdgeS003G010082F04AtanDown
  have hBridge10 : (q11EdgeS003G010082F04AtanDown ^ 2) = N3.frac (1479123280558253881489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1479123280558253881489 : Int) * (1479123280558253881489 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (2187805679089411024833129324037534456857121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082F04AtanP1 * (q11EdgeS003G010082F04AtanDown ^ 2)) = N3.frac (2187805679089411024833129324037534456857121) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2187805679089411024833129324037534456857121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (2187805679089411024833129324037534456857121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G010082F04AtanP1 * (q11EdgeS003G010082F04AtanDown ^ 2)) = q11EdgeS003G010082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082F04AtanDown ^ 2) 1 q11EdgeS003G010082F04AtanP1 q11EdgeS003G010082F04AtanP2 q11EdgeS003G010082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_eb08fdfd837a8fe0 : q11EdgeS003G010082F04AtanP3 = N3.frac (3236034313278708060614680926126584622601783744542949210139733169) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G010082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082F04AtanP3_exact : (q11EdgeS003G010082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G010082F04AtanP3 := by
  have hBridge1 : q11EdgeS003G010082F04AtanP3 = N3.frac (3236034313278708060614680926126584622601783744542949210139733169) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_eb08fdfd837a8fe0
  have hBridge2 : q11EdgeS003G010082F04AtanP2 = N3.frac (2187805679089411024833129324037534456857121) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2d6bb31175d2fbea
  have hBridge3 : q11EdgeS003G010082F04AtanDown = N3.frac (38459371817) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38459371817 : Int) * (38459371817 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1479123280558253881489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G010082F04AtanDown * q11EdgeS003G010082F04AtanDown) = N3.frac (1479123280558253881489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082F04AtanDown ^ 2) = (q11EdgeS003G010082F04AtanDown * q11EdgeS003G010082F04AtanDown) := pow_two q11EdgeS003G010082F04AtanDown
  have hBridge10 : (q11EdgeS003G010082F04AtanDown ^ 2) = N3.frac (1479123280558253881489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2187805679089411024833129324037534456857121 : Int) * (1479123280558253881489 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3236034313278708060614680926126584622601783744542949210139733169 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082F04AtanP2 * (q11EdgeS003G010082F04AtanDown ^ 2)) = N3.frac (3236034313278708060614680926126584622601783744542949210139733169) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3236034313278708060614680926126584622601783744542949210139733169 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3236034313278708060614680926126584622601783744542949210139733169 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G010082F04AtanP2 * (q11EdgeS003G010082F04AtanDown ^ 2)) = q11EdgeS003G010082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082F04AtanDown ^ 2) 2 q11EdgeS003G010082F04AtanP2 q11EdgeS003G010082F04AtanP3 q11EdgeS003G010082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2de9939646136d54 : q11EdgeS003G010082F04AtanP4 = N3.frac (4786493689455878936798255056303208656407731641797315109941377602083967077657008408641) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G010082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082F04AtanP4_exact : (q11EdgeS003G010082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G010082F04AtanP4 := by
  have hBridge1 : q11EdgeS003G010082F04AtanP4 = N3.frac (4786493689455878936798255056303208656407731641797315109941377602083967077657008408641) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2de9939646136d54
  have hBridge2 : q11EdgeS003G010082F04AtanP3 = N3.frac (3236034313278708060614680926126584622601783744542949210139733169) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_eb08fdfd837a8fe0
  have hBridge3 : q11EdgeS003G010082F04AtanDown = N3.frac (38459371817) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38459371817 : Int) * (38459371817 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1479123280558253881489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G010082F04AtanDown * q11EdgeS003G010082F04AtanDown) = N3.frac (1479123280558253881489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082F04AtanDown ^ 2) = (q11EdgeS003G010082F04AtanDown * q11EdgeS003G010082F04AtanDown) := pow_two q11EdgeS003G010082F04AtanDown
  have hBridge10 : (q11EdgeS003G010082F04AtanDown ^ 2) = N3.frac (1479123280558253881489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3236034313278708060614680926126584622601783744542949210139733169 : Int) * (1479123280558253881489 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (4786493689455878936798255056303208656407731641797315109941377602083967077657008408641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082F04AtanP3 * (q11EdgeS003G010082F04AtanDown ^ 2)) = N3.frac (4786493689455878936798255056303208656407731641797315109941377602083967077657008408641) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4786493689455878936798255056303208656407731641797315109941377602083967077657008408641 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (4786493689455878936798255056303208656407731641797315109941377602083967077657008408641 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G010082F04AtanP3 * (q11EdgeS003G010082F04AtanDown ^ 2)) = q11EdgeS003G010082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082F04AtanDown ^ 2) 3 q11EdgeS003G010082F04AtanP3 q11EdgeS003G010082F04AtanP4 q11EdgeS003G010082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_10d4aab43f0e4da0 : q11EdgeS003G010082F04AtanP5 = N3.frac (7079814248319359749141296326033491061693683511099710561033284794856575036927230948773969494427749297546449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G010082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082F04AtanP5_exact : (q11EdgeS003G010082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G010082F04AtanP5 := by
  have hBridge1 : q11EdgeS003G010082F04AtanP5 = N3.frac (7079814248319359749141296326033491061693683511099710561033284794856575036927230948773969494427749297546449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_10d4aab43f0e4da0
  have hBridge2 : q11EdgeS003G010082F04AtanP4 = N3.frac (4786493689455878936798255056303208656407731641797315109941377602083967077657008408641) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2de9939646136d54
  have hBridge3 : q11EdgeS003G010082F04AtanDown = N3.frac (38459371817) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38459371817 : Int) * (38459371817 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1479123280558253881489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G010082F04AtanDown * q11EdgeS003G010082F04AtanDown) = N3.frac (1479123280558253881489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082F04AtanDown ^ 2) = (q11EdgeS003G010082F04AtanDown * q11EdgeS003G010082F04AtanDown) := pow_two q11EdgeS003G010082F04AtanDown
  have hBridge10 : (q11EdgeS003G010082F04AtanDown ^ 2) = N3.frac (1479123280558253881489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4786493689455878936798255056303208656407731641797315109941377602083967077657008408641 : Int) * (1479123280558253881489 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (7079814248319359749141296326033491061693683511099710561033284794856575036927230948773969494427749297546449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082F04AtanP4 * (q11EdgeS003G010082F04AtanDown ^ 2)) = N3.frac (7079814248319359749141296326033491061693683511099710561033284794856575036927230948773969494427749297546449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7079814248319359749141296326033491061693683511099710561033284794856575036927230948773969494427749297546449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (7079814248319359749141296326033491061693683511099710561033284794856575036927230948773969494427749297546449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G010082F04AtanP4 * (q11EdgeS003G010082F04AtanDown ^ 2)) = q11EdgeS003G010082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082F04AtanDown ^ 2) 4 q11EdgeS003G010082F04AtanP4 q11EdgeS003G010082F04AtanP5 q11EdgeS003G010082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8bbba2eef8019d0e : q11EdgeS003G010082F04AtanP6 = N3.frac (10471918076717199663995260880036088697732375134819406674511523630543661469438175079685275922011710859994969599458218338518782561) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G010082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082F04AtanP6_exact : (q11EdgeS003G010082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G010082F04AtanP6 := by
  have hBridge1 : q11EdgeS003G010082F04AtanP6 = N3.frac (10471918076717199663995260880036088697732375134819406674511523630543661469438175079685275922011710859994969599458218338518782561) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_8bbba2eef8019d0e
  have hBridge2 : q11EdgeS003G010082F04AtanP5 = N3.frac (7079814248319359749141296326033491061693683511099710561033284794856575036927230948773969494427749297546449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_10d4aab43f0e4da0
  have hBridge3 : q11EdgeS003G010082F04AtanDown = N3.frac (38459371817) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38459371817 : Int) * (38459371817 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1479123280558253881489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G010082F04AtanDown * q11EdgeS003G010082F04AtanDown) = N3.frac (1479123280558253881489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082F04AtanDown ^ 2) = (q11EdgeS003G010082F04AtanDown * q11EdgeS003G010082F04AtanDown) := pow_two q11EdgeS003G010082F04AtanDown
  have hBridge10 : (q11EdgeS003G010082F04AtanDown ^ 2) = N3.frac (1479123280558253881489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7079814248319359749141296326033491061693683511099710561033284794856575036927230948773969494427749297546449 : Int) * (1479123280558253881489 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (10471918076717199663995260880036088697732375134819406674511523630543661469438175079685275922011710859994969599458218338518782561 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082F04AtanP5 * (q11EdgeS003G010082F04AtanDown ^ 2)) = N3.frac (10471918076717199663995260880036088697732375134819406674511523630543661469438175079685275922011710859994969599458218338518782561) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10471918076717199663995260880036088697732375134819406674511523630543661469438175079685275922011710859994969599458218338518782561 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (10471918076717199663995260880036088697732375134819406674511523630543661469438175079685275922011710859994969599458218338518782561 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G010082F04AtanP5 * (q11EdgeS003G010082F04AtanDown ^ 2)) = q11EdgeS003G010082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082F04AtanDown ^ 2) 5 q11EdgeS003G010082F04AtanP5 q11EdgeS003G010082F04AtanP6 q11EdgeS003G010082F04AtanP5_exact hBridge19
def q11EdgeS003G010082F04AtanSeries : QI := ⟨((5405920692104700425712409423731125106765772265306252689316686618025959888807996024113682012624215175254107632804142487846881821058055637560483269752423893807023 : Rat) / (45045 * 2 ^ 520)), ((5405920692245319591952404993074647220553590398513470686152081772191427910639946270305563026121030911027670864717496058327650112752345094828567303217149904310353 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G010082F04AtanShifted : QI := ⟨((5405920692104700425712409423731125106765772265306252689316686618025959888807996024113682012624215175254107632804142487846881821058055637560483269752423893807023 : Rat) / (45045 * 2 ^ 520)), ((5405920692245319591952404993074647220553590398513470686152081772191427910639946270305563026121030911027670864717496058327650112752345094828567303217149904310353 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G010082F04AtanPositive : QI := ⟨((4529164841277630247048968325161957422317100124826457358121591770888123209763027781115563447495127484964318571667819061373049831114705950201176169297129278800804813994036624307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4529164841280312344808464205209659837789440087536719111022957993973581126065658859120198552537340625031289682573415634660120087778235586496376315654443276089597872251348124749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS003G010082F04AtanValue : QI := ⟨((1688665127897 : Rat) / 1099511627776), ((1688665127899 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_e718cfa495bea60e : q11EdgeS003G010082F04AtanSeries.lo = N3.frac (5405920692104700425712409423731125106765772265306252689316686618025959888807996024113682012624215175254107632804142487846881821058055637560483269752423893807023) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G010082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2d19ca7eaef5c93b : q11EdgeS003G010082F04AtanSeries.hi = N3.frac (5405920692245319591952404993074647220553590398513470686152081772191427910639946270305563026121030911027670864717496058327650112752345094828567303217149904310353) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G010082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082F04AtanSeries_exact : atser q11EdgeS003G010082F04AtanRatio = q11EdgeS003G010082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G010082F04AtanRatio q11EdgeS003G010082F04AtanDown q11EdgeS003G010082F04AtanUp q11EdgeS003G010082F04AtanH0 q11EdgeS003G010082F04AtanP6 q11EdgeS003G010082F04AtanSeries
    q11EdgeS003G010082F04AtanDown_exact q11EdgeS003G010082F04AtanUp_exact q11EdgeS003G010082F04AtanH0_exact q11EdgeS003G010082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082F04AtanDown = N3.frac (38459371817) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G010082F04AtanUp = N3.frac (19229685909) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G010082F04AtanH0 = N3.frac (8943849410720949422380712547029509054579192829060603379158449422255967946159288874820865592067631113167305964170697212654293) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_81dcdc33124be505
  have hBridge7 : q11EdgeS003G010082F04AtanP6 = N3.frac (10471918076717199663995260880036088697732375134819406674511523630543661469438175079685275922011710859994969599458218338518782561) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_8bbba2eef8019d0e
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (38459371817 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38459371817 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G010082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (38459371817 : Int) * (8943849410720949422380712547029509054579192829060603379158449422255967946159288874820865592067631113167305964170697212654293 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (343974829962173339866591205175604987601029323484581868185421434887731106188573927945047239075110870791699024604242524157596971968260381 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G010082F04AtanDown * q11EdgeS003G010082F04AtanH0) = N3.frac (343974829962173339866591205175604987601029323484581868185421434887731106188573927945047239075110870791699024604242524157596971968260381) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (38459371817 : Int) * (10471918076717199663995260880036088697732375134819406674511523630543661469438175079685275922011710859994969599458218338518782561 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (402743390949630312636621205911222567604480740068545064442370184158260414305699357483559630024885882592843366575175180837461831551674483337 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G010082F04AtanDown * q11EdgeS003G010082F04AtanP6) = N3.frac (402743390949630312636621205911222567604480740068545064442370184158260414305699357483559630024885882592843366575175180837461831551674483337) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (402743390949630312636621205911222567604480740068545064442370184158260414305699357483559630024885882592843366575175180837461831551674483337 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (402743390949630312636621205911222567604480740068545064442370184158260414305699357483559630024885882592843366575175180837461831551674483337 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G010082F04AtanDown * q11EdgeS003G010082F04AtanP6) / (13 : Rat)) = N3.frac (402743390949630312636621205911222567604480740068545064442370184158260414305699357483559630024885882592843366575175180837461831551674483337) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((343974829962173339866591205175604987601029323484581868185421434887731106188573927945047239075110870791699024604242524157596971968260381 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (402743390949630312636621205911222567604480740068545064442370184158260414305699357483559630024885882592843366575175180837461831551674483337 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5405920692104700425712409423731125106765772265306252689316686618025959888807996024113682012624215175254107632804142487846881821058055637560483269752423893807023 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G010082F04AtanDown * q11EdgeS003G010082F04AtanH0) - ((q11EdgeS003G010082F04AtanDown * q11EdgeS003G010082F04AtanP6) / (13 : Rat))) = N3.frac (5405920692104700425712409423731125106765772265306252689316686618025959888807996024113682012624215175254107632804142487846881821058055637560483269752423893807023) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((343974829962173339866591205175604987601029323484581868185421434887731106188573927945047239075110870791699024604242524157596971968260381 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (402743390949630312636621205911222567604480740068545064442370184158260414305699357483559630024885882592843366575175180837461831551674483337 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5405920692104700428503421123012063173337557222271025082815738146700977185393621400330426683762711722615175868876601654215286351424019640764093762405528063332433 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G010082F04AtanDown * q11EdgeS003G010082F04AtanH0) + ((q11EdgeS003G010082F04AtanDown * q11EdgeS003G010082F04AtanP6) / (13 : Rat))) = N3.frac (5405920692104700428503421123012063173337557222271025082815738146700977185393621400330426683762711722615175868876601654215286351424019640764093762405528063332433) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((19229685909 : Int) * 1099511627776 - (38459371817 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G010082F04AtanUp - q11EdgeS003G010082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((5405920692104700428503421123012063173337557222271025082815738146700977185393621400330426683762711722615175868876601654215286351424019640764093762405528063332433 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5405920692245319591952404993074647220553590398513470686152081772191427910639946270305563026121030911027670864717496058327650112752345094828567303217149904310353 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G010082F04AtanDown * q11EdgeS003G010082F04AtanH0) + ((q11EdgeS003G010082F04AtanDown * q11EdgeS003G010082F04AtanP6) / (13 : Rat))) + (q11EdgeS003G010082F04AtanUp - q11EdgeS003G010082F04AtanDown)) = N3.frac (5405920692245319591952404993074647220553590398513470686152081772191427910639946270305563026121030911027670864717496058327650112752345094828567303217149904310353) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G010082F04AtanSeries.lo = N3.frac (5405920692104700425712409423731125106765772265306252689316686618025959888807996024113682012624215175254107632804142487846881821058055637560483269752423893807023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e718cfa495bea60e
  have hBridge52 : q11EdgeS003G010082F04AtanSeries.hi = N3.frac (5405920692245319591952404993074647220553590398513470686152081772191427910639946270305563026121030911027670864717496058327650112752345094828567303217149904310353) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2d19ca7eaef5c93b
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (5405920692104700425712409423731125106765772265306252689316686618025959888807996024113682012624215175254107632804142487846881821058055637560483269752423893807023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5405920692104700425712409423731125106765772265306252689316686618025959888807996024113682012624215175254107632804142487846881821058055637560483269752423893807023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G010082F04AtanDown * q11EdgeS003G010082F04AtanH0) - ((q11EdgeS003G010082F04AtanDown * q11EdgeS003G010082F04AtanP6) / (13 : Rat))) = q11EdgeS003G010082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (5405920692245319591952404993074647220553590398513470686152081772191427910639946270305563026121030911027670864717496058327650112752345094828567303217149904310353 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5405920692245319591952404993074647220553590398513470686152081772191427910639946270305563026121030911027670864717496058327650112752345094828567303217149904310353 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G010082F04AtanDown * q11EdgeS003G010082F04AtanH0) + ((q11EdgeS003G010082F04AtanDown * q11EdgeS003G010082F04AtanP6) / (13 : Rat))) + (q11EdgeS003G010082F04AtanUp - q11EdgeS003G010082F04AtanDown)) = q11EdgeS003G010082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_12974078b90a4692 : q11EdgeS003G010082F04AtanShifted.lo = N3.frac (5405920692104700425712409423731125106765772265306252689316686618025959888807996024113682012624215175254107632804142487846881821058055637560483269752423893807023) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G010082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_260e66436b82cd28 : q11EdgeS003G010082F04AtanShifted.hi = N3.frac (5405920692245319591952404993074647220553590398513470686152081772191427910639946270305563026121030911027670864717496058327650112752345094828567303217149904310353) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G010082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082F04AtanShifted_exact : atanS q11EdgeS003G010082F04AtanReduced = q11EdgeS003G010082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G010082F04AtanReduced q11EdgeS003G010082F04AtanRatio q11EdgeS003G010082F04AtanIndex q11EdgeS003G010082F04AtanSeries q11EdgeS003G010082F04AtanShifted
    q11EdgeS003G010082F04AtanIndex_exact q11EdgeS003G010082F04AtanRatio_exact q11EdgeS003G010082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082F04AtanSeries.lo = N3.frac (5405920692104700425712409423731125106765772265306252689316686618025959888807996024113682012624215175254107632804142487846881821058055637560483269752423893807023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e718cfa495bea60e
  have hBridge5 : q11EdgeS003G010082F04AtanSeries.hi = N3.frac (5405920692245319591952404993074647220553590398513470686152081772191427910639946270305563026121030911027670864717496058327650112752345094828567303217149904310353) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2d19ca7eaef5c93b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (5405920692104700425712409423731125106765772265306252689316686618025959888807996024113682012624215175254107632804142487846881821058055637560483269752423893807023 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5405920692104700425712409423731125106765772265306252689316686618025959888807996024113682012624215175254107632804142487846881821058055637560483269752423893807023 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G010082F04AtanSeries.lo) = N3.frac (5405920692104700425712409423731125106765772265306252689316686618025959888807996024113682012624215175254107632804142487846881821058055637560483269752423893807023) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (5405920692245319591952404993074647220553590398513470686152081772191427910639946270305563026121030911027670864717496058327650112752345094828567303217149904310353 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5405920692245319591952404993074647220553590398513470686152081772191427910639946270305563026121030911027670864717496058327650112752345094828567303217149904310353 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G010082F04AtanSeries.hi) = N3.frac (5405920692245319591952404993074647220553590398513470686152081772191427910639946270305563026121030911027670864717496058327650112752345094828567303217149904310353) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G010082F04AtanShifted.lo = N3.frac (5405920692104700425712409423731125106765772265306252689316686618025959888807996024113682012624215175254107632804142487846881821058055637560483269752423893807023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_12974078b90a4692
  have hBridge17 : q11EdgeS003G010082F04AtanShifted.hi = N3.frac (5405920692245319591952404993074647220553590398513470686152081772191427910639946270305563026121030911027670864717496058327650112752345094828567303217149904310353) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_260e66436b82cd28
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (5405920692104700425712409423731125106765772265306252689316686618025959888807996024113682012624215175254107632804142487846881821058055637560483269752423893807023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5405920692104700425712409423731125106765772265306252689316686618025959888807996024113682012624215175254107632804142487846881821058055637560483269752423893807023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G010082F04AtanSeries.lo) = q11EdgeS003G010082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (5405920692245319591952404993074647220553590398513470686152081772191427910639946270305563026121030911027670864717496058327650112752345094828567303217149904310353 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5405920692245319591952404993074647220553590398513470686152081772191427910639946270305563026121030911027670864717496058327650112752345094828567303217149904310353 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G010082F04AtanSeries.hi) = q11EdgeS003G010082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G010082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_564097b836a52dd8 : q11EdgeS003G010082F04AtanPositive.lo = N3.frac (4529164841277630247048968325161957422317100124826457358121591770888123209763027781115563447495127484964318571667819061373049831114705950201176169297129278800804813994036624307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G010082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a647ed1d9c4700a3 : q11EdgeS003G010082F04AtanPositive.hi = N3.frac (4529164841280312344808464205209659837789440087536719111022957993973581126065658859120198552537340625031289682573415634660120087778235586496376315654443276089597872251348124749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G010082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082F04AtanPositive_exact : atanP q11EdgeS003G010082F04AtanMagnitude = q11EdgeS003G010082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G010082F04AtanMagnitude q11EdgeS003G010082F04AtanReduced q11EdgeS003G010082F04AtanShifted q11EdgeS003G010082F04AtanPositive
    q11EdgeS003G010082F04AtanReduced_exact q11EdgeS003G010082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082F04AtanMagnitude = N3.frac (2173592970997054227709) (76029228012500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (76029228012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76029228012499999999 rfl
  have hInt7 : (1 : Int) * 76029228012500000000 < (2173592970997054227709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2097563742984554227708 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G010082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G010082F04AtanShifted.lo = N3.frac (5405920692104700425712409423731125106765772265306252689316686618025959888807996024113682012624215175254107632804142487846881821058055637560483269752423893807023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_12974078b90a4692
  have hBridge24 : q11EdgeS003G010082F04AtanShifted.hi = N3.frac (5405920692245319591952404993074647220553590398513470686152081772191427910639946270305563026121030911027670864717496058327650112752345094828567303217149904310353) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_260e66436b82cd28
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (5405920692245319591952404993074647220553590398513470686152081772191427910639946270305563026121030911027670864717496058327650112752345094828567303217149904310353 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4529164841277630247048968325161957422317100124826457358121591770888123209763027781115563447495127484964318571667819061373049831114705950201176169297129278800804813994036624307 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G010082F04AtanShifted.hi) = N3.frac (4529164841277630247048968325161957422317100124826457358121591770888123209763027781115563447495127484964318571667819061373049831114705950201176169297129278800804813994036624307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (5405920692104700425712409423731125106765772265306252689316686618025959888807996024113682012624215175254107632804142487846881821058055637560483269752423893807023 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4529164841280312344808464205209659837789440087536719111022957993973581126065658859120198552537340625031289682573415634660120087778235586496376315654443276089597872251348124749 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G010082F04AtanShifted.lo) = N3.frac (4529164841280312344808464205209659837789440087536719111022957993973581126065658859120198552537340625031289682573415634660120087778235586496376315654443276089597872251348124749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G010082F04AtanPositive.lo = N3.frac (4529164841277630247048968325161957422317100124826457358121591770888123209763027781115563447495127484964318571667819061373049831114705950201176169297129278800804813994036624307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_564097b836a52dd8
  have hBridge46 : q11EdgeS003G010082F04AtanPositive.hi = N3.frac (4529164841280312344808464205209659837789440087536719111022957993973581126065658859120198552537340625031289682573415634660120087778235586496376315654443276089597872251348124749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a647ed1d9c4700a3
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4529164841277630247048968325161957422317100124826457358121591770888123209763027781115563447495127484964318571667819061373049831114705950201176169297129278800804813994036624307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4529164841277630247048968325161957422317100124826457358121591770888123209763027781115563447495127484964318571667819061373049831114705950201176169297129278800804813994036624307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G010082F04AtanShifted.hi) = q11EdgeS003G010082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4529164841280312344808464205209659837789440087536719111022957993973581126065658859120198552537340625031289682573415634660120087778235586496376315654443276089597872251348124749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4529164841280312344808464205209659837789440087536719111022957993973581126065658859120198552537340625031289682573415634660120087778235586496376315654443276089597872251348124749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G010082F04AtanShifted.lo) = q11EdgeS003G010082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G010082F04AtanValue_exact : atanI q11EdgeS003G010082F04AtanArgument = q11EdgeS003G010082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G010082F04AtanArgument q11EdgeS003G010082F04AtanMagnitude q11EdgeS003G010082F04AtanPositive q11EdgeS003G010082F04AtanValue
    q11EdgeS003G010082F04AtanMagnitude_exact q11EdgeS003G010082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082F04AtanArgument = N3.frac (2173592970997054227709) (76029228012500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (76029228012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76029228012499999999 rfl
  have hInt7 : (0 : Int) * 76029228012500000000 ≤ (2173592970997054227709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2173592970997054227709 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G010082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G010082F04AtanPositive.lo = N3.frac (4529164841277630247048968325161957422317100124826457358121591770888123209763027781115563447495127484964318571667819061373049831114705950201176169297129278800804813994036624307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_564097b836a52dd8
  have hBridge10 : q11EdgeS003G010082F04AtanPositive.hi = N3.frac (4529164841280312344808464205209659837789440087536719111022957993973581126065658859120198552537340625031289682573415634660120087778235586496376315654443276089597872251348124749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a647ed1d9c4700a3
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1688665127897 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4529164841277630247048968325161957422317100124826457358121591770888123209763027781115563447495127484964318571667819061373049831114705950201176169297129278800804813994036624307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 610819061735616201394654118868049177489268598377909317064788630533814920734089643240977106958203947191332449669233800315090622796631708636737529077205448640112748749737951232 rfl
  have hInt13 : (4529164841277630247048968325161957422317100124826457358121591770888123209763027781115563447495127484964318571667819061373049831114705950201176169297129278800804813994036624307 : Int) * 1099511627776 < ((1688665127897 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2338178536918018009300228479003934898742704220902287751780708562983992016446881663253360919218203107985901364061285067657113203625556441965006141428063389759887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS003G010082F04AtanPositive.lo) = N3.frac (1688665127897) 1099511627776 := root129_rdn_cert (1688665127897 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1688665127899 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4529164841280312344808464205209659837789440087536719111022957993973581126065658859120198552537340625031289682573415634660120087778235586496376315654443276089597872251348124749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 610819136479659623114694885835625404472336370713978967216274145267071992035092754623153909353488697793612399173011770534467932927206535078743940722042857145878453218101428223 rfl
  have hInt17 : (4529164841280312344808464205209659837789440087536719111022957993973581126065658859120198552537340625031289682573415634660120087778235586496376315654443276089597872251348124749 : Int) * 1099511627776 ≤ (1688665127899 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2338178462173974587580187712036358671759636448566218101629223048250734945145878551871184116822918357383621414557507097437735893494981615522999729783225981254121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS003G010082F04AtanPositive.hi) = N3.frac (1688665127899) 1099511627776 := root129_rup_cert (1688665127899 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G010082F04AtanValue.lo = N3.frac (1688665127897) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G010082F04AtanValue.hi = N3.frac (1688665127899) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1688665127897 : Int) * 1099511627776 = (1688665127897 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G010082F04AtanPositive.lo) = q11EdgeS003G010082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1688665127899 : Int) * 1099511627776 = (1688665127899 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G010082F04AtanPositive.hi) = q11EdgeS003G010082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G010082F04 : EV := ⟨⟨((7431017922247 : Rat) / 1099511627776), ((464438620159 : Rat) / 68719476736)⟩, ⟨((2120869591119 : Rat) / 1099511627776), ((1060434795581 : Rat) / 549755813888)⟩, ⟨((1688665127897 : Rat) / 1099511627776), ((1688665127899 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G010082F04AtU_exact : edge q11EdgeS003G010082F04U q11EdgeS003G010082Y = q11EdgeS003G010082F04 := by
  refine q11Edge082_exact q11EdgeS003G010082F04U q11EdgeS003G010082Y q11EdgeS003G010082F04LogArgument q11EdgeS003G010082F04AtanArgument q11EdgeS003G010082F04LogValue q11EdgeS003G010082F04AtanValue q11EdgeS003G010082F04
    q11EdgeS003G010082F04LogArgument_exact q11EdgeS003G010082F04AtanArgument_exact q11EdgeS003G010082F04LogValue_exact q11EdgeS003G010082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082F04U = N3.frac (2173592970997054227709) (316027281943320205000) := rfl
  have hBridge5 : q11EdgeS003G010082Y = N3.frac (15205845602500000) (63205456388664041) := rfl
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
  have hInt17 : 0 < (316027281943320205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 316027281943320204999 rfl
  have hInt18 : (0 : Int) * 316027281943320205000 ≤ (2173592970997054227709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2173592970997054227709 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G010082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (63205456388664041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63205456388664040 rfl
  have hInt22 : (0 : Int) * 63205456388664041 ≤ (15205845602500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15205845602500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G010082F04LogValue.lo = N3.frac (2120869591119) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G010082F04LogValue.hi = N3.frac (1060434795581) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2120869591119 : Int) * (1099511627776 : Int) = (2120869591119 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082F04LogValue.lo) = N3.frac (2120869591119) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1060434795581 : Int) * (549755813888 : Int) = (1060434795581 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082F04LogValue.hi) = N3.frac (1060434795581) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G010082F04AtanValue.lo = N3.frac (1688665127897) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G010082F04AtanValue.hi = N3.frac (1688665127899) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2120869591119 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1021357963343 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082F04LogValue.lo) - (1 : Rat)) = N3.frac (1021357963343) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (347475671191124891169540014080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2173592970997054227709 : Int) * (1021357963343 : Int) * (347475671191124891169540014080000 : Int) = (2220016489994211774065391996871187 : Int) * 316027281943320205000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G010082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082F04LogValue.lo) - (1 : Rat))) = N3.frac (2220016489994211774065391996871187) (347475671191124891169540014080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (63205456388664041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2171722944944530569809625088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (15205845602500000 : Int) * (1688665127897 : Int) * (2171722944944530569809625088 : Int) = (802424412785240547591953125 : Int) * 63205456388664041 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G010082Y * q11EdgeS003G010082F04AtanValue.lo) = N3.frac (802424412785240547591953125) (2171722944944530569809625088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (347475671191124891169540014080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2171722944944530569809625088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (347475671191124891169540014080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((2220016489994211774065391996871187 : Int) * 2171722944944530569809625088 + (802424412785240547591953125 : Int) * 347475671191124891169540014080000) * (347475671191124891169540014080000 : Int) = (2348404396039850261680104496871187 : Int) * 347475671191124891169540014080000 * 2171722944944530569809625088 := rfl
  have hBridge57 : ((q11EdgeS003G010082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G010082Y * q11EdgeS003G010082F04AtanValue.lo)) = N3.frac (2348404396039850261680104496871187) (347475671191124891169540014080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1060434795581 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (510678981693 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082F04LogValue.hi) - (1 : Rat)) = N3.frac (510678981693) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (173737835595562445584770007040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2173592970997054227709 : Int) * (510678981693 : Int) * (173737835595562445584770007040000 : Int) = (1110008245043838135909132664331337 : Int) * 316027281943320205000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS003G010082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082F04LogValue.hi) - (1 : Rat))) = N3.frac (1110008245043838135909132664331337) (173737835595562445584770007040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (63205456388664041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2171722944944530569809625088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (15205845602500000 : Int) * (1688665127899 : Int) * (2171722944944530569809625088 : Int) = (802424412786190912942109375 : Int) * 63205456388664041 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G010082Y * q11EdgeS003G010082F04AtanValue.hi) = N3.frac (802424412786190912942109375) (2171722944944530569809625088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (173737835595562445584770007040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2171722944944530569809625088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (173737835595562445584770007040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1110008245043838135909132664331337 : Int) * 2171722944944530569809625088 + (802424412786190912942109375 : Int) * 173737835595562445584770007040000) * (173737835595562445584770007040000 : Int) = (1174202198066733408944501414331337 : Int) * 173737835595562445584770007040000 * 2171722944944530569809625088 := rfl
  have hBridge77 : ((q11EdgeS003G010082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G010082Y * q11EdgeS003G010082F04AtanValue.hi)) = N3.frac (1174202198066733408944501414331337) (173737835595562445584770007040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (347475671191124891169540014080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7431017922247 : Int) * 347475671191124891169540014080000 ≤ (2348404396039850261680104496871187 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35284977832018705127592125530112 rfl
  have hInt80 : (2348404396039850261680104496871187 : Int) * 1099511627776 < ((7431017922247 : Int)+1) * 347475671191124891169540014080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 312190693359106186041947888549887 rfl
  have hBridge81 : (rdn ((q11EdgeS003G010082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G010082Y * q11EdgeS003G010082F04AtanValue.lo))) = N3.frac (7431017922247) 1099511627776 := root129_rdn_cert (7431017922247 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (173737835595562445584770007040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7431017922544 : Int)-1) * 173737835595562445584770007040000 < (1174202198066733408944501414331337 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57489204644127601346274773696511 rfl
  have hInt84 : (1174202198066733408944501414331337 : Int) * 1099511627776 ≤ (7431017922544 : Int) * 173737835595562445584770007040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 116248630951434844238495233343488 rfl
  have hBridge85 : (rup ((q11EdgeS003G010082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G010082Y * q11EdgeS003G010082F04AtanValue.hi))) = N3.frac (7431017922544) 1099511627776 := root129_rup_cert (7431017922544 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G010082F04.g.lo = N3.frac (7431017922247) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7431017922247 : Int) * 1099511627776 = (7431017922247 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G010082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G010082Y * q11EdgeS003G010082F04AtanValue.lo))) = q11EdgeS003G010082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G010082F04.g.hi = N3.frac (464438620159) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7431017922544 : Int) * 68719476736 = (464438620159 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G010082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G010082Y * q11EdgeS003G010082F04AtanValue.hi))) = q11EdgeS003G010082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G010082F04.l.lo = N3.frac (2120869591119) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2120869591119 : Int) * 1099511627776 = (2120869591119 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082F04LogValue.lo) = q11EdgeS003G010082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G010082F04.l.hi = N3.frac (1060434795581) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1060434795581 : Int) * 549755813888 = (1060434795581 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082F04LogValue.hi) = q11EdgeS003G010082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G010082F04.a.lo = N3.frac (1688665127897) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1688665127897 : Int) * 1099511627776 = (1688665127897 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G010082F04AtanValue.lo = q11EdgeS003G010082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G010082F04.a.hi = N3.frac (1688665127899) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1688665127899 : Int) * 1099511627776 = (1688665127899 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G010082F04AtanValue.hi = q11EdgeS003G010082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G010082F04_exact : edge (q11EdgeS003G010082X + frequencyEdge 4) q11EdgeS003G010082Y = q11EdgeS003G010082F04 := by
  rw [q11EdgeS003G010082F04U_exact]
  exact q11EdgeS003G010082F04AtU_exact

end Li2Lean.P0.Q11Data
end
