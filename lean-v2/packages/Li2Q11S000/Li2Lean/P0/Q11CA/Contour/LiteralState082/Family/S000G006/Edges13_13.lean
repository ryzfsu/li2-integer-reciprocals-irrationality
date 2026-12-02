/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G006.Coordinates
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
def q11EdgeS000G006082F04U : Rat := ((34532540571413691982309 : Rat) / 5000124275004297205000)
def q11EdgeS000G006082F04LogArgument : Rat := ((1192499616869082851230839554573104749968971481 : Rat) / 25001242765487248743070321215970812025000000)
def q11EdgeS000G006082F04AtanArgument : Rat := ((34532540571413691982309 : Rat) / 57083734550000000000)
theorem q11EdgeS000G006082F04U_exact : q11EdgeS000G006082X + frequencyEdge 4 = q11EdgeS000G006082F04U := by
  have hBridge1 : q11EdgeS000G006082X = N3.frac (12031981333894354559809) (5000124275004297205000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031981333894354559809 : Int) * 2 + (9 : Int) * 5000124275004297205000) * (5000124275004297205000 : Int) = (34532540571413691982309 : Int) * 5000124275004297205000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G006082X + frequencyEdge 4) = N3.frac (34532540571413691982309) (5000124275004297205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G006082F04U = N3.frac (34532540571413691982309) (5000124275004297205000) := rfl
  have hInt9 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34532540571413691982309 : Int) * 5000124275004297205000 = (34532540571413691982309 : Int) * 5000124275004297205000 := rfl
  have hBridge12 : (q11EdgeS000G006082X + frequencyEdge 4) = q11EdgeS000G006082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G006082F04LogArgument_exact : q11EdgeS000G006082F04U ^ 2 + q11EdgeS000G006082Y ^ 2 = q11EdgeS000G006082F04LogArgument := by
  have hBridge1 : q11EdgeS000G006082F04U = N3.frac (34532540571413691982309) (5000124275004297205000) := rfl
  have hInt2 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34532540571413691982309 : Int) * (34532540571413691982309 : Int) * (25001242765487248743070321215970812025000000 : Int) = (1192496358316332676367137054573104749968971481 : Int) * 5000124275004297205000 * 5000124275004297205000 := rfl
  have hBridge6 : (q11EdgeS000G006082F04U * q11EdgeS000G006082F04U) = N3.frac (1192496358316332676367137054573104749968971481) (25001242765487248743070321215970812025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082F04U ^ 2) = (q11EdgeS000G006082F04U * q11EdgeS000G006082F04U) := pow_two q11EdgeS000G006082F04U
  have hBridge8 : (q11EdgeS000G006082F04U ^ 2) = N3.frac (1192496358316332676367137054573104749968971481) (25001242765487248743070321215970812025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082Y = N3.frac (11416746910000000) (1000024855000859441) := rfl
  have hInt10 : (1000024855000859441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000024855000859441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000049710619489949722812848638832481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11416746910000000 : Int) * (11416746910000000 : Int) * (1000049710619489949722812848638832481 : Int) = (130342110006994548100000000000000 : Int) * 1000024855000859441 * 1000024855000859441 := rfl
  have hBridge14 : (q11EdgeS000G006082Y * q11EdgeS000G006082Y) = N3.frac (130342110006994548100000000000000) (1000049710619489949722812848638832481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G006082Y ^ 2) = (q11EdgeS000G006082Y * q11EdgeS000G006082Y) := pow_two q11EdgeS000G006082Y
  have hBridge16 : (q11EdgeS000G006082Y ^ 2) = N3.frac (130342110006994548100000000000000) (1000049710619489949722812848638832481) := hBridge15.trans hBridge14
  have hInt17 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000049710619489949722812848638832481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1192496358316332676367137054573104749968971481 : Int) * 1000049710619489949722812848638832481 + (130342110006994548100000000000000 : Int) * 25001242765487248743070321215970812025000000) * (25001242765487248743070321215970812025000000 : Int) = (1192499616869082851230839554573104749968971481 : Int) * 25001242765487248743070321215970812025000000 * 1000049710619489949722812848638832481 := rfl
  have hBridge21 : ((q11EdgeS000G006082F04U ^ 2) + (q11EdgeS000G006082Y ^ 2)) = N3.frac (1192499616869082851230839554573104749968971481) (25001242765487248743070321215970812025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G006082F04LogArgument = N3.frac (1192499616869082851230839554573104749968971481) (25001242765487248743070321215970812025000000) := rfl
  have hInt23 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1192499616869082851230839554573104749968971481 : Int) * 25001242765487248743070321215970812025000000 = (1192499616869082851230839554573104749968971481 : Int) * 25001242765487248743070321215970812025000000 := rfl
  have hBridge26 : ((q11EdgeS000G006082F04U ^ 2) + (q11EdgeS000G006082Y ^ 2)) = q11EdgeS000G006082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G006082F04AtanArgument_exact : q11EdgeS000G006082F04U / q11EdgeS000G006082Y = q11EdgeS000G006082F04AtanArgument := by
  have hBridge1 : q11EdgeS000G006082F04U = N3.frac (34532540571413691982309) (5000124275004297205000) := rfl
  have hBridge2 : q11EdgeS000G006082Y = N3.frac (11416746910000000) (1000024855000859441) := rfl
  have hInt3 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000024855000859441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57083734550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (11416746910000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34532540571413691982309 : Int) * 1000024855000859441 * (57083734550000000000 : Int) = (34532540571413691982309 : Int) * 5000124275004297205000 * (11416746910000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G006082F04U / q11EdgeS000G006082Y) = N3.frac (34532540571413691982309) (57083734550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G006082F04AtanArgument = N3.frac (34532540571413691982309) (57083734550000000000) := rfl
  have hInt10 : (57083734550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (57083734550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (34532540571413691982309 : Int) * 57083734550000000000 = (34532540571413691982309 : Int) * 57083734550000000000 := rfl
  have hBridge13 : (q11EdgeS000G006082F04U / q11EdgeS000G006082Y) = q11EdgeS000G006082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G006082F04LogK : Int := 6
def q11EdgeS000G006082F04LogDown : Rat := ((409719380991 : Rat) / 549755813888)
def q11EdgeS000G006082F04LogUp : Rat := ((819438761983 : Rat) / 1099511627776)
def q11EdgeS000G006082F04LogY : Rat := ((-140036432897 : Rat) / 959475194879)
theorem q11EdgeS000G006082F04LogK_exact : logRed q11EdgeS000G006082F04LogArgument = q11EdgeS000G006082F04LogK := by
  have hBridge1 : q11EdgeS000G006082F04LogArgument = N3.frac (1192499616869082851230839554573104749968971481) (25001242765487248743070321215970812025000000) := rfl
  have hInt2 : (25001242765487248743070321215970812025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-11124096015655341827632216205949303787013079 : Int) * 1192499616869082851230839554573104749968971481 + (530592833368911751747889555501423073063842989 : Int) * 25001242765487248743070321215970812025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G006082F04LogArgument.num = (1192499616869082851230839554573104749968971481 : Int) ∧ q11EdgeS000G006082F04LogArgument.den = (25001242765487248743070321215970812025000000 : Nat) := N3.canonical hInt2 (-11124096015655341827632216205949303787013079) (530592833368911751747889555501423073063842989) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1192499616869082851230839554573104749968971481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1192499616869082851230839554573104749968971481 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1192499616869082851230839554573104749968971481 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25001242765487248743070321215970812025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25001242765487248743070321215970812025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25001242765487248743070321215970812025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (800039768495591959778250278911065984800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1192499616869082851230839554573104749968971481 : Int) * 1 * (800039768495591959778250278911065984800000000 : Int) = (1192499616869082851230839554573104749968971481 : Int) * 25001242765487248743070321215970812025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS000G006082F04LogArgument / pow2z (5 : Int)) = N3.frac (1192499616869082851230839554573104749968971481) (800039768495591959778250278911065984800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (800039768495591959778250278911065984800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 800039768495591959778250278911065984799999999 rfl
  have hInt41 : (4 : Int) * 800039768495591959778250278911065984800000000 < (1192499616869082851230839554573104749968971481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 377339776624880714579517548075050310706914442 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G006082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS000G006082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G006082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1192499616869082851230839554573104749968971481 : Int) - (Nat.log2 25001242765487248743070321215970812025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G006082F04LogArgument (5) he hBridge42
theorem q11EdgeS000G006082F04LogDown_exact : rdn (q11EdgeS000G006082F04LogArgument / pow2z q11EdgeS000G006082F04LogK) = q11EdgeS000G006082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G006082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS000G006082F04LogK]
  have hBridge8 : pow2z q11EdgeS000G006082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082F04LogArgument = N3.frac (1192499616869082851230839554573104749968971481) (25001242765487248743070321215970812025000000) := rfl
  have hInt10 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1600079536991183919556500557822131969600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1192499616869082851230839554573104749968971481 : Int) * 1 * (1600079536991183919556500557822131969600000000 : Int) = (1192499616869082851230839554573104749968971481 : Int) * 25001242765487248743070321215970812025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082F04LogArgument / pow2z q11EdgeS000G006082F04LogK) = N3.frac (1192499616869082851230839554573104749968971481) (1600079536991183919556500557822131969600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1600079536991183919556500557822131969600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (819438761982 : Int) * 1600079536991183919556500557822131969600000000 ≤ (1192499616869082851230839554573104749968971481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1194110155182548177700961099694058819631456256 rfl
  have hInt18 : (1192499616869082851230839554573104749968971481 : Int) * 1099511627776 < ((819438761982 : Int)+1) * 1600079536991183919556500557822131969600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 405969381808635741855539458128073149968543743 rfl
  have hBridge19 : (rdn (q11EdgeS000G006082F04LogArgument / pow2z q11EdgeS000G006082F04LogK)) = N3.frac (819438761982) 1099511627776 := root129_rdn_cert (819438761982 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G006082F04LogDown = N3.frac (409719380991) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (819438761982 : Int) * 549755813888 = (409719380991 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G006082F04LogArgument / pow2z q11EdgeS000G006082F04LogK)) = q11EdgeS000G006082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G006082F04LogUp_exact : rup (q11EdgeS000G006082F04LogArgument / pow2z q11EdgeS000G006082F04LogK) = q11EdgeS000G006082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G006082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS000G006082F04LogK]
  have hBridge8 : pow2z q11EdgeS000G006082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082F04LogArgument = N3.frac (1192499616869082851230839554573104749968971481) (25001242765487248743070321215970812025000000) := rfl
  have hInt10 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1600079536991183919556500557822131969600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1192499616869082851230839554573104749968971481 : Int) * 1 * (1600079536991183919556500557822131969600000000 : Int) = (1192499616869082851230839554573104749968971481 : Int) * 25001242765487248743070321215970812025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082F04LogArgument / pow2z q11EdgeS000G006082F04LogK) = N3.frac (1192499616869082851230839554573104749968971481) (1600079536991183919556500557822131969600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1600079536991183919556500557822131969600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((819438761983 : Int)-1) * 1600079536991183919556500557822131969600000000 < (1192499616869082851230839554573104749968971481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1194110155182548177700961099694058819631456255 rfl
  have hInt18 : (1192499616869082851230839554573104749968971481 : Int) * 1099511627776 ≤ (819438761983 : Int) * 1600079536991183919556500557822131969600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 405969381808635741855539458128073149968543744 rfl
  have hBridge19 : (rup (q11EdgeS000G006082F04LogArgument / pow2z q11EdgeS000G006082F04LogK)) = N3.frac (819438761983) 1099511627776 := root129_rup_cert (819438761983 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G006082F04LogUp = N3.frac (819438761983) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (819438761983 : Int) * 1099511627776 = (819438761983 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G006082F04LogArgument / pow2z q11EdgeS000G006082F04LogK)) = q11EdgeS000G006082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G006082F04LogY_exact : logCoordinate q11EdgeS000G006082F04LogDown = q11EdgeS000G006082F04LogY := by
  have hBridge1 : q11EdgeS000G006082F04LogDown = N3.frac (409719380991) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((409719380991 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-140036432897 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G006082F04LogDown - (1 : Rat)) = N3.frac (-140036432897) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((409719380991 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (959475194879 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G006082F04LogDown + (1 : Rat)) = N3.frac (959475194879) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (959475194879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (959475194879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-140036432897 : Int) * 549755813888 * (959475194879 : Int) = (-140036432897 : Int) * 549755813888 * (959475194879 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G006082F04LogDown - (1 : Rat)) / (q11EdgeS000G006082F04LogDown + (1 : Rat))) = N3.frac (-140036432897) (959475194879) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G006082F04LogDown = ((q11EdgeS000G006082F04LogDown - (1 : Rat)) / (q11EdgeS000G006082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G006082F04LogDown = N3.frac (-140036432897) (959475194879) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G006082F04LogY = N3.frac (-140036432897) (959475194879) := rfl
  have hInt23 : (959475194879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (959475194879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-140036432897 : Int) * 959475194879 = (-140036432897 : Int) * 959475194879 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G006082F04LogDown = q11EdgeS000G006082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G006082F04LogH0 : Rat := ((2307561771331501744958447700131925984903231669783936389445321867586541823079791072930135922109917838172293503042013504600428 : Rat) / 2291082635938962609704924640895995083482791212667074065182631155672879574399505332044901256873551053664458257436500560131465)
def q11EdgeS000G006082F04LogH1 : Rat := ((840334787984612303842120740475225826123282229232678585402089114547064140459525212368956202977422307 : Rat) / 2488704028827595107838259458630946680743449129143342168650091211867227065275214731408680944876137865)
def q11EdgeS000G006082F04LogH2 : Rat := ((549039631501364302755851861047000632114729871716973315359546095427719333728 : Rat) / 2703371605173175468701354390054089410942784206379142018779152345114766288265)
def q11EdgeS000G006082F04LogH3 : Rat := ((85315900744003839384217913603649245254405122257135 : Rat) / 587311142747610980439615585304497707496448217764533)
def q11EdgeS000G006082F04LogH4 : Rat := ((10303010968315689160384532 : Rat) / 91138672309221407754639459)
def q11EdgeS000G006082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G006082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G006082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G006082F04LogP1 : Rat := ((19610202538515983812609 : Rat) / 920592649588095027824641)
def q11EdgeS000G006082F04LogP2 : Rat := ((384560043601618735587450095698158519627386881 : Rat) / 847490826475629120403485693080083272000646778881)
def q11EdgeS000G006082F04LogP3 : Rat := ((7541300343248281147000011298720789453234162770711898418910248982529 : Rat) / 780193825446803887071097948067558271556359078320098706718370085170206721)
def q11EdgeS000G006082F04LogP4 : Rat := ((147886427134878903016175981133918102901656241621169702253391964218711742751592776450908161 : Rat) / 718240700960344908467030146791038003100562519233287783160199483944365675404102375586920907612161)
def q11EdgeS000G006082F04LogP5 : Rat := ((2900082788812461334756647968948806931751374711584564302990564269845488729097741961263391512447636042633292802049 : Rat) / 661207109939094548255389506752090933184066728042445617657325008852201897373594612422770925504632338719901372997547059201)
def q11EdgeS000G006082F04LogP6 : Rat := ((56871210867076643047124880784049571149329862800691562477490155683347313955710059424615248777673856858398256836785562688439079747235841 : Rat) / 608702405265317892557369623606801740705562251656247533227363687495063618605248673372670971762373584105607256630167977556656110293652897873571841)
theorem q11EdgeS000G006082F04LogH6_exact : hsum (q11EdgeS000G006082F04LogY ^ 2) 6 0 = q11EdgeS000G006082F04LogH6 := by
  have hBridge1 : q11EdgeS000G006082F04LogY = N3.frac (-140036432897) (959475194879) := rfl
  have hInt2 : (959475194879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959475194879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920592649588095027824641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140036432897 : Int) * (-140036432897 : Int) * (920592649588095027824641 : Int) = (19610202538515983812609 : Int) * 959475194879 * 959475194879 := rfl
  have hBridge6 : (q11EdgeS000G006082F04LogY * q11EdgeS000G006082F04LogY) = N3.frac (19610202538515983812609) (920592649588095027824641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082F04LogY ^ 2) = (q11EdgeS000G006082F04LogY * q11EdgeS000G006082F04LogY) := pow_two q11EdgeS000G006082F04LogY
  have hBridge8 : (q11EdgeS000G006082F04LogY ^ 2) = N3.frac (19610202538515983812609) (920592649588095027824641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G006082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G006082F04LogH5_exact : hsum (q11EdgeS000G006082F04LogY ^ 2) 5 1 = q11EdgeS000G006082F04LogH5 := by
  have hBridge1 : q11EdgeS000G006082F04LogY = N3.frac (-140036432897) (959475194879) := rfl
  have hInt2 : (959475194879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959475194879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920592649588095027824641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140036432897 : Int) * (-140036432897 : Int) * (920592649588095027824641 : Int) = (19610202538515983812609 : Int) * 959475194879 * 959475194879 := rfl
  have hBridge6 : (q11EdgeS000G006082F04LogY * q11EdgeS000G006082F04LogY) = N3.frac (19610202538515983812609) (920592649588095027824641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082F04LogY ^ 2) = (q11EdgeS000G006082F04LogY * q11EdgeS000G006082F04LogY) := pow_two q11EdgeS000G006082F04LogY
  have hBridge8 : (q11EdgeS000G006082F04LogY ^ 2) = N3.frac (19610202538515983812609) (920592649588095027824641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (920592649588095027824641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19610202538515983812609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 920592649588095027824641 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G006082F04LogY ^ 2) * q11EdgeS000G006082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G006082F04LogY ^ 2) * q11EdgeS000G006082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G006082F04LogY ^ 2) * q11EdgeS000G006082F04LogH6)) = q11EdgeS000G006082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082F04LogY ^ 2) 5 0 q11EdgeS000G006082F04LogH6 q11EdgeS000G006082F04LogH5 q11EdgeS000G006082F04LogH6_exact hBridge32
theorem q11EdgeS000G006082F04LogH4_exact : hsum (q11EdgeS000G006082F04LogY ^ 2) 4 2 = q11EdgeS000G006082F04LogH4 := by
  have hBridge1 : q11EdgeS000G006082F04LogY = N3.frac (-140036432897) (959475194879) := rfl
  have hInt2 : (959475194879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959475194879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920592649588095027824641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140036432897 : Int) * (-140036432897 : Int) * (920592649588095027824641 : Int) = (19610202538515983812609 : Int) * 959475194879 * 959475194879 := rfl
  have hBridge6 : (q11EdgeS000G006082F04LogY * q11EdgeS000G006082F04LogY) = N3.frac (19610202538515983812609) (920592649588095027824641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082F04LogY ^ 2) = (q11EdgeS000G006082F04LogY * q11EdgeS000G006082F04LogY) := pow_two q11EdgeS000G006082F04LogY
  have hBridge8 : (q11EdgeS000G006082F04LogY ^ 2) = N3.frac (19610202538515983812609) (920592649588095027824641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082F04LogH4 = N3.frac (10303010968315689160384532) (91138672309221407754639459) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (920592649588095027824641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10126519145469045306071051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19610202538515983812609 : Int) * (1 : Int) * (10126519145469045306071051 : Int) = (19610202538515983812609 : Int) * 920592649588095027824641 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G006082F04LogY ^ 2) * q11EdgeS000G006082F04LogH5) = N3.frac (19610202538515983812609) (10126519145469045306071051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10126519145469045306071051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (91138672309221407754639459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10126519145469045306071051 + (19610202538515983812609 : Int) * 9) * (91138672309221407754639459 : Int) = (10303010968315689160384532 : Int) * 9 * 10126519145469045306071051 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G006082F04LogY ^ 2) * q11EdgeS000G006082F04LogH5)) = N3.frac (10303010968315689160384532) (91138672309221407754639459) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (91138672309221407754639459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (91138672309221407754639459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10303010968315689160384532 : Int) * 91138672309221407754639459 = (10303010968315689160384532 : Int) * 91138672309221407754639459 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G006082F04LogY ^ 2) * q11EdgeS000G006082F04LogH5)) = q11EdgeS000G006082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082F04LogY ^ 2) 4 1 q11EdgeS000G006082F04LogH5 q11EdgeS000G006082F04LogH4 q11EdgeS000G006082F04LogH5_exact hBridge32
theorem q11EdgeS000G006082F04LogH3_exact : hsum (q11EdgeS000G006082F04LogY ^ 2) 3 3 = q11EdgeS000G006082F04LogH3 := by
  have hBridge1 : q11EdgeS000G006082F04LogY = N3.frac (-140036432897) (959475194879) := rfl
  have hInt2 : (959475194879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959475194879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920592649588095027824641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140036432897 : Int) * (-140036432897 : Int) * (920592649588095027824641 : Int) = (19610202538515983812609 : Int) * 959475194879 * 959475194879 := rfl
  have hBridge6 : (q11EdgeS000G006082F04LogY * q11EdgeS000G006082F04LogY) = N3.frac (19610202538515983812609) (920592649588095027824641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082F04LogY ^ 2) = (q11EdgeS000G006082F04LogY * q11EdgeS000G006082F04LogY) := pow_two q11EdgeS000G006082F04LogY
  have hBridge8 : (q11EdgeS000G006082F04LogY ^ 2) = N3.frac (19610202538515983812609) (920592649588095027824641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082F04LogH3 = N3.frac (85315900744003839384217913603649245254405122257135) (587311142747610980439615585304497707496448217764533) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082F04LogH4 = N3.frac (10303010968315689160384532) (91138672309221407754639459) := rfl
  have hInt19 : (920592649588095027824641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (91138672309221407754639459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (83901591821087282919945083614928243928064031109219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19610202538515983812609 : Int) * (10303010968315689160384532 : Int) * (83901591821087282919945083614928243928064031109219 : Int) = (202044131845222352038975712674428760905870163988 : Int) * 920592649588095027824641 * 91138672309221407754639459 := rfl
  have hBridge23 : ((q11EdgeS000G006082F04LogY ^ 2) * q11EdgeS000G006082F04LogH4) = N3.frac (202044131845222352038975712674428760905870163988) (83901591821087282919945083614928243928064031109219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (83901591821087282919945083614928243928064031109219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (587311142747610980439615585304497707496448217764533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 83901591821087282919945083614928243928064031109219 + (202044131845222352038975712674428760905870163988 : Int) * 7) * (587311142747610980439615585304497707496448217764533 : Int) = (85315900744003839384217913603649245254405122257135 : Int) * 7 * 83901591821087282919945083614928243928064031109219 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G006082F04LogY ^ 2) * q11EdgeS000G006082F04LogH4)) = N3.frac (85315900744003839384217913603649245254405122257135) (587311142747610980439615585304497707496448217764533) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (587311142747610980439615585304497707496448217764533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (587311142747610980439615585304497707496448217764533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (85315900744003839384217913603649245254405122257135 : Int) * 587311142747610980439615585304497707496448217764533 = (85315900744003839384217913603649245254405122257135 : Int) * 587311142747610980439615585304497707496448217764533 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G006082F04LogY ^ 2) * q11EdgeS000G006082F04LogH4)) = q11EdgeS000G006082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082F04LogY ^ 2) 3 2 q11EdgeS000G006082F04LogH4 q11EdgeS000G006082F04LogH3 q11EdgeS000G006082F04LogH4_exact hBridge32
theorem q11EdgeS000G006082F04LogH2_exact : hsum (q11EdgeS000G006082F04LogY ^ 2) 2 4 = q11EdgeS000G006082F04LogH2 := by
  have hBridge1 : q11EdgeS000G006082F04LogY = N3.frac (-140036432897) (959475194879) := rfl
  have hInt2 : (959475194879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959475194879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920592649588095027824641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140036432897 : Int) * (-140036432897 : Int) * (920592649588095027824641 : Int) = (19610202538515983812609 : Int) * 959475194879 * 959475194879 := rfl
  have hBridge6 : (q11EdgeS000G006082F04LogY * q11EdgeS000G006082F04LogY) = N3.frac (19610202538515983812609) (920592649588095027824641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082F04LogY ^ 2) = (q11EdgeS000G006082F04LogY * q11EdgeS000G006082F04LogY) := pow_two q11EdgeS000G006082F04LogY
  have hBridge8 : (q11EdgeS000G006082F04LogY ^ 2) = N3.frac (19610202538515983812609) (920592649588095027824641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082F04LogH2 = N3.frac (549039631501364302755851861047000632114729871716973315359546095427719333728) (2703371605173175468701354390054089410942784206379142018779152345114766288265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082F04LogH3 = N3.frac (85315900744003839384217913603649245254405122257135) (587311142747610980439615585304497707496448217764533) := rfl
  have hInt19 : (920592649588095027824641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (587311142747610980439615585304497707496448217764533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (540674321034635093740270878010817882188556841275828403755830469022953257653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19610202538515983812609 : Int) * (85315900744003839384217913603649245254405122257135 : Int) * (540674321034635093740270878010817882188556841275828403755830469022953257653 : Int) = (1673062093345841803116196607236549985234606088228982320743125280953215215 : Int) * 920592649588095027824641 * 587311142747610980439615585304497707496448217764533 := rfl
  have hBridge23 : ((q11EdgeS000G006082F04LogY ^ 2) * q11EdgeS000G006082F04LogH3) = N3.frac (1673062093345841803116196607236549985234606088228982320743125280953215215) (540674321034635093740270878010817882188556841275828403755830469022953257653) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (540674321034635093740270878010817882188556841275828403755830469022953257653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2703371605173175468701354390054089410942784206379142018779152345114766288265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 540674321034635093740270878010817882188556841275828403755830469022953257653 + (1673062093345841803116196607236549985234606088228982320743125280953215215 : Int) * 5) * (2703371605173175468701354390054089410942784206379142018779152345114766288265 : Int) = (549039631501364302755851861047000632114729871716973315359546095427719333728 : Int) * 5 * 540674321034635093740270878010817882188556841275828403755830469022953257653 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G006082F04LogY ^ 2) * q11EdgeS000G006082F04LogH3)) = N3.frac (549039631501364302755851861047000632114729871716973315359546095427719333728) (2703371605173175468701354390054089410942784206379142018779152345114766288265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2703371605173175468701354390054089410942784206379142018779152345114766288265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2703371605173175468701354390054089410942784206379142018779152345114766288265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (549039631501364302755851861047000632114729871716973315359546095427719333728 : Int) * 2703371605173175468701354390054089410942784206379142018779152345114766288265 = (549039631501364302755851861047000632114729871716973315359546095427719333728 : Int) * 2703371605173175468701354390054089410942784206379142018779152345114766288265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G006082F04LogY ^ 2) * q11EdgeS000G006082F04LogH3)) = q11EdgeS000G006082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082F04LogY ^ 2) 2 3 q11EdgeS000G006082F04LogH3 q11EdgeS000G006082F04LogH2 q11EdgeS000G006082F04LogH3_exact hBridge32
theorem q11EdgeS000G006082F04LogH1_exact : hsum (q11EdgeS000G006082F04LogY ^ 2) 1 5 = q11EdgeS000G006082F04LogH1 := by
  have hBridge1 : q11EdgeS000G006082F04LogY = N3.frac (-140036432897) (959475194879) := rfl
  have hInt2 : (959475194879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959475194879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920592649588095027824641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140036432897 : Int) * (-140036432897 : Int) * (920592649588095027824641 : Int) = (19610202538515983812609 : Int) * 959475194879 * 959475194879 := rfl
  have hBridge6 : (q11EdgeS000G006082F04LogY * q11EdgeS000G006082F04LogY) = N3.frac (19610202538515983812609) (920592649588095027824641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082F04LogY ^ 2) = (q11EdgeS000G006082F04LogY * q11EdgeS000G006082F04LogY) := pow_two q11EdgeS000G006082F04LogY
  have hBridge8 : (q11EdgeS000G006082F04LogY ^ 2) = N3.frac (19610202538515983812609) (920592649588095027824641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082F04LogH1 = N3.frac (840334787984612303842120740475225826123282229232678585402089114547064140459525212368956202977422307) (2488704028827595107838259458630946680743449129143342168650091211867227065275214731408680944876137865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082F04LogH2 = N3.frac (549039631501364302755851861047000632114729871716973315359546095427719333728) (2703371605173175468701354390054089410942784206379142018779152345114766288265) := rfl
  have hInt19 : (920592649588095027824641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2703371605173175468701354390054089410942784206379142018779152345114766288265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2488704028827595107838259458630946680743449129143342168650091211867227065275214731408680944876137865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19610202538515983812609 : Int) * (549039631501364302755851861047000632114729871716973315359546095427719333728 : Int) * (2488704028827595107838259458630946680743449129143342168650091211867227065275214731408680944876137865 : Int) = (10766778375413934562700920931576932542132519518231195852058710591321785367786968566062554685376352 : Int) * 920592649588095027824641 * 2703371605173175468701354390054089410942784206379142018779152345114766288265 := rfl
  have hBridge23 : ((q11EdgeS000G006082F04LogY ^ 2) * q11EdgeS000G006082F04LogH2) = N3.frac (10766778375413934562700920931576932542132519518231195852058710591321785367786968566062554685376352) (2488704028827595107838259458630946680743449129143342168650091211867227065275214731408680944876137865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2488704028827595107838259458630946680743449129143342168650091211867227065275214731408680944876137865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2488704028827595107838259458630946680743449129143342168650091211867227065275214731408680944876137865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2488704028827595107838259458630946680743449129143342168650091211867227065275214731408680944876137865 + (10766778375413934562700920931576932542132519518231195852058710591321785367786968566062554685376352 : Int) * 3) * (2488704028827595107838259458630946680743449129143342168650091211867227065275214731408680944876137865 : Int) = (840334787984612303842120740475225826123282229232678585402089114547064140459525212368956202977422307 : Int) * 3 * 2488704028827595107838259458630946680743449129143342168650091211867227065275214731408680944876137865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G006082F04LogY ^ 2) * q11EdgeS000G006082F04LogH2)) = N3.frac (840334787984612303842120740475225826123282229232678585402089114547064140459525212368956202977422307) (2488704028827595107838259458630946680743449129143342168650091211867227065275214731408680944876137865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2488704028827595107838259458630946680743449129143342168650091211867227065275214731408680944876137865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2488704028827595107838259458630946680743449129143342168650091211867227065275214731408680944876137865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (840334787984612303842120740475225826123282229232678585402089114547064140459525212368956202977422307 : Int) * 2488704028827595107838259458630946680743449129143342168650091211867227065275214731408680944876137865 = (840334787984612303842120740475225826123282229232678585402089114547064140459525212368956202977422307 : Int) * 2488704028827595107838259458630946680743449129143342168650091211867227065275214731408680944876137865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G006082F04LogY ^ 2) * q11EdgeS000G006082F04LogH2)) = q11EdgeS000G006082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082F04LogY ^ 2) 1 4 q11EdgeS000G006082F04LogH2 q11EdgeS000G006082F04LogH1 q11EdgeS000G006082F04LogH2_exact hBridge32
theorem q11EdgeS000G006082F04LogH0_exact : hsum (q11EdgeS000G006082F04LogY ^ 2) 0 6 = q11EdgeS000G006082F04LogH0 := by
  have hBridge1 : q11EdgeS000G006082F04LogY = N3.frac (-140036432897) (959475194879) := rfl
  have hInt2 : (959475194879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959475194879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920592649588095027824641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140036432897 : Int) * (-140036432897 : Int) * (920592649588095027824641 : Int) = (19610202538515983812609 : Int) * 959475194879 * 959475194879 := rfl
  have hBridge6 : (q11EdgeS000G006082F04LogY * q11EdgeS000G006082F04LogY) = N3.frac (19610202538515983812609) (920592649588095027824641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082F04LogY ^ 2) = (q11EdgeS000G006082F04LogY * q11EdgeS000G006082F04LogY) := pow_two q11EdgeS000G006082F04LogY
  have hBridge8 : (q11EdgeS000G006082F04LogY ^ 2) = N3.frac (19610202538515983812609) (920592649588095027824641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082F04LogH0 = N3.frac (2307561771331501744958447700131925984903231669783936389445321867586541823079791072930135922109917838172293503042013504600428) (2291082635938962609704924640895995083482791212667074065182631155672879574399505332044901256873551053664458257436500560131465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082F04LogH1 = N3.frac (840334787984612303842120740475225826123282229232678585402089114547064140459525212368956202977422307) (2488704028827595107838259458630946680743449129143342168650091211867227065275214731408680944876137865) := rfl
  have hInt19 : (920592649588095027824641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2488704028827595107838259458630946680743449129143342168650091211867227065275214731408680944876137865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2291082635938962609704924640895995083482791212667074065182631155672879574399505332044901256873551053664458257436500560131465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19610202538515983812609 : Int) * (840334787984612303842120740475225826123282229232678585402089114547064140459525212368956202977422307 : Int) * (2291082635938962609704924640895995083482791212667074065182631155672879574399505332044901256873551053664458257436500560131465 : Int) = (16479135392539135253523059235930901420440457116862324262690711913662248680285740885234665236366784507835245605512944468963 : Int) * 920592649588095027824641 * 2488704028827595107838259458630946680743449129143342168650091211867227065275214731408680944876137865 := rfl
  have hBridge23 : ((q11EdgeS000G006082F04LogY ^ 2) * q11EdgeS000G006082F04LogH1) = N3.frac (16479135392539135253523059235930901420440457116862324262690711913662248680285740885234665236366784507835245605512944468963) (2291082635938962609704924640895995083482791212667074065182631155672879574399505332044901256873551053664458257436500560131465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2291082635938962609704924640895995083482791212667074065182631155672879574399505332044901256873551053664458257436500560131465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2291082635938962609704924640895995083482791212667074065182631155672879574399505332044901256873551053664458257436500560131465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2291082635938962609704924640895995083482791212667074065182631155672879574399505332044901256873551053664458257436500560131465 + (16479135392539135253523059235930901420440457116862324262690711913662248680285740885234665236366784507835245605512944468963 : Int) * 1) * (2291082635938962609704924640895995083482791212667074065182631155672879574399505332044901256873551053664458257436500560131465 : Int) = (2307561771331501744958447700131925984903231669783936389445321867586541823079791072930135922109917838172293503042013504600428 : Int) * 1 * 2291082635938962609704924640895995083482791212667074065182631155672879574399505332044901256873551053664458257436500560131465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G006082F04LogY ^ 2) * q11EdgeS000G006082F04LogH1)) = N3.frac (2307561771331501744958447700131925984903231669783936389445321867586541823079791072930135922109917838172293503042013504600428) (2291082635938962609704924640895995083482791212667074065182631155672879574399505332044901256873551053664458257436500560131465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2291082635938962609704924640895995083482791212667074065182631155672879574399505332044901256873551053664458257436500560131465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2291082635938962609704924640895995083482791212667074065182631155672879574399505332044901256873551053664458257436500560131465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2307561771331501744958447700131925984903231669783936389445321867586541823079791072930135922109917838172293503042013504600428 : Int) * 2291082635938962609704924640895995083482791212667074065182631155672879574399505332044901256873551053664458257436500560131465 = (2307561771331501744958447700131925984903231669783936389445321867586541823079791072930135922109917838172293503042013504600428 : Int) * 2291082635938962609704924640895995083482791212667074065182631155672879574399505332044901256873551053664458257436500560131465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G006082F04LogY ^ 2) * q11EdgeS000G006082F04LogH1)) = q11EdgeS000G006082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082F04LogY ^ 2) 0 5 q11EdgeS000G006082F04LogH1 q11EdgeS000G006082F04LogH0 q11EdgeS000G006082F04LogH1_exact hBridge32
theorem q11EdgeS000G006082F04LogP0_exact : (q11EdgeS000G006082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G006082F04LogP0 := by
  have hBridge1 : q11EdgeS000G006082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G006082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G006082F04LogP1_exact : (q11EdgeS000G006082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G006082F04LogP1 := by
  have hBridge1 : q11EdgeS000G006082F04LogP1 = N3.frac (19610202538515983812609) (920592649588095027824641) := rfl
  have hBridge2 : q11EdgeS000G006082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G006082F04LogY = N3.frac (-140036432897) (959475194879) := rfl
  have hInt4 : (959475194879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959475194879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920592649588095027824641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140036432897 : Int) * (-140036432897 : Int) * (920592649588095027824641 : Int) = (19610202538515983812609 : Int) * 959475194879 * 959475194879 := rfl
  have hBridge8 : (q11EdgeS000G006082F04LogY * q11EdgeS000G006082F04LogY) = N3.frac (19610202538515983812609) (920592649588095027824641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082F04LogY ^ 2) = (q11EdgeS000G006082F04LogY * q11EdgeS000G006082F04LogY) := pow_two q11EdgeS000G006082F04LogY
  have hBridge10 : (q11EdgeS000G006082F04LogY ^ 2) = N3.frac (19610202538515983812609) (920592649588095027824641) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920592649588095027824641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (920592649588095027824641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (19610202538515983812609 : Int) * (920592649588095027824641 : Int) = (19610202538515983812609 : Int) * 1 * 920592649588095027824641 := rfl
  have hBridge15 : (q11EdgeS000G006082F04LogP0 * (q11EdgeS000G006082F04LogY ^ 2)) = N3.frac (19610202538515983812609) (920592649588095027824641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (920592649588095027824641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (920592649588095027824641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19610202538515983812609 : Int) * 920592649588095027824641 = (19610202538515983812609 : Int) * 920592649588095027824641 := rfl
  have hBridge19 : (q11EdgeS000G006082F04LogP0 * (q11EdgeS000G006082F04LogY ^ 2)) = q11EdgeS000G006082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082F04LogY ^ 2) 0 q11EdgeS000G006082F04LogP0 q11EdgeS000G006082F04LogP1 q11EdgeS000G006082F04LogP0_exact hBridge19
theorem q11EdgeS000G006082F04LogP2_exact : (q11EdgeS000G006082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G006082F04LogP2 := by
  have hBridge1 : q11EdgeS000G006082F04LogP2 = N3.frac (384560043601618735587450095698158519627386881) (847490826475629120403485693080083272000646778881) := rfl
  have hBridge2 : q11EdgeS000G006082F04LogP1 = N3.frac (19610202538515983812609) (920592649588095027824641) := rfl
  have hBridge3 : q11EdgeS000G006082F04LogY = N3.frac (-140036432897) (959475194879) := rfl
  have hInt4 : (959475194879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959475194879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920592649588095027824641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140036432897 : Int) * (-140036432897 : Int) * (920592649588095027824641 : Int) = (19610202538515983812609 : Int) * 959475194879 * 959475194879 := rfl
  have hBridge8 : (q11EdgeS000G006082F04LogY * q11EdgeS000G006082F04LogY) = N3.frac (19610202538515983812609) (920592649588095027824641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082F04LogY ^ 2) = (q11EdgeS000G006082F04LogY * q11EdgeS000G006082F04LogY) := pow_two q11EdgeS000G006082F04LogY
  have hBridge10 : (q11EdgeS000G006082F04LogY ^ 2) = N3.frac (19610202538515983812609) (920592649588095027824641) := hBridge9.trans hBridge8
  have hInt11 : (920592649588095027824641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920592649588095027824641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (847490826475629120403485693080083272000646778881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19610202538515983812609 : Int) * (19610202538515983812609 : Int) * (847490826475629120403485693080083272000646778881 : Int) = (384560043601618735587450095698158519627386881 : Int) * 920592649588095027824641 * 920592649588095027824641 := rfl
  have hBridge15 : (q11EdgeS000G006082F04LogP1 * (q11EdgeS000G006082F04LogY ^ 2)) = N3.frac (384560043601618735587450095698158519627386881) (847490826475629120403485693080083272000646778881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (847490826475629120403485693080083272000646778881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (847490826475629120403485693080083272000646778881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (384560043601618735587450095698158519627386881 : Int) * 847490826475629120403485693080083272000646778881 = (384560043601618735587450095698158519627386881 : Int) * 847490826475629120403485693080083272000646778881 := rfl
  have hBridge19 : (q11EdgeS000G006082F04LogP1 * (q11EdgeS000G006082F04LogY ^ 2)) = q11EdgeS000G006082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082F04LogY ^ 2) 1 q11EdgeS000G006082F04LogP1 q11EdgeS000G006082F04LogP2 q11EdgeS000G006082F04LogP1_exact hBridge19
theorem q11EdgeS000G006082F04LogP3_exact : (q11EdgeS000G006082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G006082F04LogP3 := by
  have hBridge1 : q11EdgeS000G006082F04LogP3 = N3.frac (7541300343248281147000011298720789453234162770711898418910248982529) (780193825446803887071097948067558271556359078320098706718370085170206721) := rfl
  have hBridge2 : q11EdgeS000G006082F04LogP2 = N3.frac (384560043601618735587450095698158519627386881) (847490826475629120403485693080083272000646778881) := rfl
  have hBridge3 : q11EdgeS000G006082F04LogY = N3.frac (-140036432897) (959475194879) := rfl
  have hInt4 : (959475194879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959475194879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920592649588095027824641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140036432897 : Int) * (-140036432897 : Int) * (920592649588095027824641 : Int) = (19610202538515983812609 : Int) * 959475194879 * 959475194879 := rfl
  have hBridge8 : (q11EdgeS000G006082F04LogY * q11EdgeS000G006082F04LogY) = N3.frac (19610202538515983812609) (920592649588095027824641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082F04LogY ^ 2) = (q11EdgeS000G006082F04LogY * q11EdgeS000G006082F04LogY) := pow_two q11EdgeS000G006082F04LogY
  have hBridge10 : (q11EdgeS000G006082F04LogY ^ 2) = N3.frac (19610202538515983812609) (920592649588095027824641) := hBridge9.trans hBridge8
  have hInt11 : (847490826475629120403485693080083272000646778881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920592649588095027824641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (780193825446803887071097948067558271556359078320098706718370085170206721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (384560043601618735587450095698158519627386881 : Int) * (19610202538515983812609 : Int) * (780193825446803887071097948067558271556359078320098706718370085170206721 : Int) = (7541300343248281147000011298720789453234162770711898418910248982529 : Int) * 847490826475629120403485693080083272000646778881 * 920592649588095027824641 := rfl
  have hBridge15 : (q11EdgeS000G006082F04LogP2 * (q11EdgeS000G006082F04LogY ^ 2)) = N3.frac (7541300343248281147000011298720789453234162770711898418910248982529) (780193825446803887071097948067558271556359078320098706718370085170206721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (780193825446803887071097948067558271556359078320098706718370085170206721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (780193825446803887071097948067558271556359078320098706718370085170206721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7541300343248281147000011298720789453234162770711898418910248982529 : Int) * 780193825446803887071097948067558271556359078320098706718370085170206721 = (7541300343248281147000011298720789453234162770711898418910248982529 : Int) * 780193825446803887071097948067558271556359078320098706718370085170206721 := rfl
  have hBridge19 : (q11EdgeS000G006082F04LogP2 * (q11EdgeS000G006082F04LogY ^ 2)) = q11EdgeS000G006082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082F04LogY ^ 2) 2 q11EdgeS000G006082F04LogP2 q11EdgeS000G006082F04LogP3 q11EdgeS000G006082F04LogP2_exact hBridge19
theorem q11EdgeS000G006082F04LogP4_exact : (q11EdgeS000G006082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G006082F04LogP4 := by
  have hBridge1 : q11EdgeS000G006082F04LogP4 = N3.frac (147886427134878903016175981133918102901656241621169702253391964218711742751592776450908161) (718240700960344908467030146791038003100562519233287783160199483944365675404102375586920907612161) := rfl
  have hBridge2 : q11EdgeS000G006082F04LogP3 = N3.frac (7541300343248281147000011298720789453234162770711898418910248982529) (780193825446803887071097948067558271556359078320098706718370085170206721) := rfl
  have hBridge3 : q11EdgeS000G006082F04LogY = N3.frac (-140036432897) (959475194879) := rfl
  have hInt4 : (959475194879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959475194879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920592649588095027824641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140036432897 : Int) * (-140036432897 : Int) * (920592649588095027824641 : Int) = (19610202538515983812609 : Int) * 959475194879 * 959475194879 := rfl
  have hBridge8 : (q11EdgeS000G006082F04LogY * q11EdgeS000G006082F04LogY) = N3.frac (19610202538515983812609) (920592649588095027824641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082F04LogY ^ 2) = (q11EdgeS000G006082F04LogY * q11EdgeS000G006082F04LogY) := pow_two q11EdgeS000G006082F04LogY
  have hBridge10 : (q11EdgeS000G006082F04LogY ^ 2) = N3.frac (19610202538515983812609) (920592649588095027824641) := hBridge9.trans hBridge8
  have hInt11 : (780193825446803887071097948067558271556359078320098706718370085170206721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920592649588095027824641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (718240700960344908467030146791038003100562519233287783160199483944365675404102375586920907612161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7541300343248281147000011298720789453234162770711898418910248982529 : Int) * (19610202538515983812609 : Int) * (718240700960344908467030146791038003100562519233287783160199483944365675404102375586920907612161 : Int) = (147886427134878903016175981133918102901656241621169702253391964218711742751592776450908161 : Int) * 780193825446803887071097948067558271556359078320098706718370085170206721 * 920592649588095027824641 := rfl
  have hBridge15 : (q11EdgeS000G006082F04LogP3 * (q11EdgeS000G006082F04LogY ^ 2)) = N3.frac (147886427134878903016175981133918102901656241621169702253391964218711742751592776450908161) (718240700960344908467030146791038003100562519233287783160199483944365675404102375586920907612161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (718240700960344908467030146791038003100562519233287783160199483944365675404102375586920907612161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (718240700960344908467030146791038003100562519233287783160199483944365675404102375586920907612161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (147886427134878903016175981133918102901656241621169702253391964218711742751592776450908161 : Int) * 718240700960344908467030146791038003100562519233287783160199483944365675404102375586920907612161 = (147886427134878903016175981133918102901656241621169702253391964218711742751592776450908161 : Int) * 718240700960344908467030146791038003100562519233287783160199483944365675404102375586920907612161 := rfl
  have hBridge19 : (q11EdgeS000G006082F04LogP3 * (q11EdgeS000G006082F04LogY ^ 2)) = q11EdgeS000G006082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082F04LogY ^ 2) 3 q11EdgeS000G006082F04LogP3 q11EdgeS000G006082F04LogP4 q11EdgeS000G006082F04LogP3_exact hBridge19
theorem q11EdgeS000G006082F04LogP5_exact : (q11EdgeS000G006082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G006082F04LogP5 := by
  have hBridge1 : q11EdgeS000G006082F04LogP5 = N3.frac (2900082788812461334756647968948806931751374711584564302990564269845488729097741961263391512447636042633292802049) (661207109939094548255389506752090933184066728042445617657325008852201897373594612422770925504632338719901372997547059201) := rfl
  have hBridge2 : q11EdgeS000G006082F04LogP4 = N3.frac (147886427134878903016175981133918102901656241621169702253391964218711742751592776450908161) (718240700960344908467030146791038003100562519233287783160199483944365675404102375586920907612161) := rfl
  have hBridge3 : q11EdgeS000G006082F04LogY = N3.frac (-140036432897) (959475194879) := rfl
  have hInt4 : (959475194879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959475194879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920592649588095027824641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140036432897 : Int) * (-140036432897 : Int) * (920592649588095027824641 : Int) = (19610202538515983812609 : Int) * 959475194879 * 959475194879 := rfl
  have hBridge8 : (q11EdgeS000G006082F04LogY * q11EdgeS000G006082F04LogY) = N3.frac (19610202538515983812609) (920592649588095027824641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082F04LogY ^ 2) = (q11EdgeS000G006082F04LogY * q11EdgeS000G006082F04LogY) := pow_two q11EdgeS000G006082F04LogY
  have hBridge10 : (q11EdgeS000G006082F04LogY ^ 2) = N3.frac (19610202538515983812609) (920592649588095027824641) := hBridge9.trans hBridge8
  have hInt11 : (718240700960344908467030146791038003100562519233287783160199483944365675404102375586920907612161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920592649588095027824641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (661207109939094548255389506752090933184066728042445617657325008852201897373594612422770925504632338719901372997547059201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (147886427134878903016175981133918102901656241621169702253391964218711742751592776450908161 : Int) * (19610202538515983812609 : Int) * (661207109939094548255389506752090933184066728042445617657325008852201897373594612422770925504632338719901372997547059201 : Int) = (2900082788812461334756647968948806931751374711584564302990564269845488729097741961263391512447636042633292802049 : Int) * 718240700960344908467030146791038003100562519233287783160199483944365675404102375586920907612161 * 920592649588095027824641 := rfl
  have hBridge15 : (q11EdgeS000G006082F04LogP4 * (q11EdgeS000G006082F04LogY ^ 2)) = N3.frac (2900082788812461334756647968948806931751374711584564302990564269845488729097741961263391512447636042633292802049) (661207109939094548255389506752090933184066728042445617657325008852201897373594612422770925504632338719901372997547059201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (661207109939094548255389506752090933184066728042445617657325008852201897373594612422770925504632338719901372997547059201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (661207109939094548255389506752090933184066728042445617657325008852201897373594612422770925504632338719901372997547059201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2900082788812461334756647968948806931751374711584564302990564269845488729097741961263391512447636042633292802049 : Int) * 661207109939094548255389506752090933184066728042445617657325008852201897373594612422770925504632338719901372997547059201 = (2900082788812461334756647968948806931751374711584564302990564269845488729097741961263391512447636042633292802049 : Int) * 661207109939094548255389506752090933184066728042445617657325008852201897373594612422770925504632338719901372997547059201 := rfl
  have hBridge19 : (q11EdgeS000G006082F04LogP4 * (q11EdgeS000G006082F04LogY ^ 2)) = q11EdgeS000G006082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082F04LogY ^ 2) 4 q11EdgeS000G006082F04LogP4 q11EdgeS000G006082F04LogP5 q11EdgeS000G006082F04LogP4_exact hBridge19
theorem q11EdgeS000G006082F04LogP6_exact : (q11EdgeS000G006082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G006082F04LogP6 := by
  have hBridge1 : q11EdgeS000G006082F04LogP6 = N3.frac (56871210867076643047124880784049571149329862800691562477490155683347313955710059424615248777673856858398256836785562688439079747235841) (608702405265317892557369623606801740705562251656247533227363687495063618605248673372670971762373584105607256630167977556656110293652897873571841) := rfl
  have hBridge2 : q11EdgeS000G006082F04LogP5 = N3.frac (2900082788812461334756647968948806931751374711584564302990564269845488729097741961263391512447636042633292802049) (661207109939094548255389506752090933184066728042445617657325008852201897373594612422770925504632338719901372997547059201) := rfl
  have hBridge3 : q11EdgeS000G006082F04LogY = N3.frac (-140036432897) (959475194879) := rfl
  have hInt4 : (959475194879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959475194879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920592649588095027824641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140036432897 : Int) * (-140036432897 : Int) * (920592649588095027824641 : Int) = (19610202538515983812609 : Int) * 959475194879 * 959475194879 := rfl
  have hBridge8 : (q11EdgeS000G006082F04LogY * q11EdgeS000G006082F04LogY) = N3.frac (19610202538515983812609) (920592649588095027824641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082F04LogY ^ 2) = (q11EdgeS000G006082F04LogY * q11EdgeS000G006082F04LogY) := pow_two q11EdgeS000G006082F04LogY
  have hBridge10 : (q11EdgeS000G006082F04LogY ^ 2) = N3.frac (19610202538515983812609) (920592649588095027824641) := hBridge9.trans hBridge8
  have hInt11 : (661207109939094548255389506752090933184066728042445617657325008852201897373594612422770925504632338719901372997547059201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920592649588095027824641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (608702405265317892557369623606801740705562251656247533227363687495063618605248673372670971762373584105607256630167977556656110293652897873571841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2900082788812461334756647968948806931751374711584564302990564269845488729097741961263391512447636042633292802049 : Int) * (19610202538515983812609 : Int) * (608702405265317892557369623606801740705562251656247533227363687495063618605248673372670971762373584105607256630167977556656110293652897873571841 : Int) = (56871210867076643047124880784049571149329862800691562477490155683347313955710059424615248777673856858398256836785562688439079747235841 : Int) * 661207109939094548255389506752090933184066728042445617657325008852201897373594612422770925504632338719901372997547059201 * 920592649588095027824641 := rfl
  have hBridge15 : (q11EdgeS000G006082F04LogP5 * (q11EdgeS000G006082F04LogY ^ 2)) = N3.frac (56871210867076643047124880784049571149329862800691562477490155683347313955710059424615248777673856858398256836785562688439079747235841) (608702405265317892557369623606801740705562251656247533227363687495063618605248673372670971762373584105607256630167977556656110293652897873571841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (608702405265317892557369623606801740705562251656247533227363687495063618605248673372670971762373584105607256630167977556656110293652897873571841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (608702405265317892557369623606801740705562251656247533227363687495063618605248673372670971762373584105607256630167977556656110293652897873571841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (56871210867076643047124880784049571149329862800691562477490155683347313955710059424615248777673856858398256836785562688439079747235841 : Int) * 608702405265317892557369623606801740705562251656247533227363687495063618605248673372670971762373584105607256630167977556656110293652897873571841 = (56871210867076643047124880784049571149329862800691562477490155683347313955710059424615248777673856858398256836785562688439079747235841 : Int) * 608702405265317892557369623606801740705562251656247533227363687495063618605248673372670971762373584105607256630167977556656110293652897873571841 := rfl
  have hBridge19 : (q11EdgeS000G006082F04LogP5 * (q11EdgeS000G006082F04LogY ^ 2)) = q11EdgeS000G006082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082F04LogY ^ 2) 5 q11EdgeS000G006082F04LogP5 q11EdgeS000G006082F04LogP6 q11EdgeS000G006082F04LogP5_exact hBridge19
def q11EdgeS000G006082F04LogPositive : QI := ⟨((4249482003211 : Rat) / 1099511627776), ((2124741001637 : Rat) / 549755813888)⟩
theorem q11EdgeS000G006082F04LogPositive_exact : logPos q11EdgeS000G006082F04LogArgument q11EdgeS000G006082F04LogK = q11EdgeS000G006082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G006082F04LogArgument q11EdgeS000G006082F04LogK q11EdgeS000G006082F04LogDown q11EdgeS000G006082F04LogUp q11EdgeS000G006082F04LogY q11EdgeS000G006082F04LogH0 q11EdgeS000G006082F04LogP6 q11EdgeS000G006082F04LogPositive
    q11EdgeS000G006082F04LogDown_exact q11EdgeS000G006082F04LogUp_exact q11EdgeS000G006082F04LogY_exact q11EdgeS000G006082F04LogH0_exact q11EdgeS000G006082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082F04LogDown = N3.frac (409719380991) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G006082F04LogUp = N3.frac (819438761983) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G006082F04LogY = N3.frac (-140036432897) (959475194879) := rfl
  have hBridge7 : q11EdgeS000G006082F04LogH0 = N3.frac (2307561771331501744958447700131925984903231669783936389445321867586541823079791072930135922109917838172293503042013504600428) (2291082635938962609704924640895995083482791212667074065182631155672879574399505332044901256873551053664458257436500560131465) := rfl
  have hBridge8 : q11EdgeS000G006082F04LogP6 = N3.frac (56871210867076643047124880784049571149329862800691562477490155683347313955710059424615248777673856858398256836785562688439079747235841) (608702405265317892557369623606801740705562251656247533227363687495063618605248673372670971762373584105607256630167977556656110293652897873571841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (409719380991 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 409719380990 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G006082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (959475194879 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 959475194878 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-140036432897 : Int) * 1 < (0 : Int) * 959475194879 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 140036432896 rfl
  have hBridge16 : q11EdgeS000G006082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G006082F04LogY) = N3.frac (140036432897) (959475194879) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-140036432897) (959475194879))
  have hInt18 : (959475194879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2291082635938962609704924640895995083482791212667074065182631155672879574399505332044901256873551053664458257436500560131465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2198236958601429159095726986509693975895276972816609622037831776815213116022063957864981237017062435475461873629847125899930038734767735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-140036432897 : Int) * (2307561771331501744958447700131925984903231669783936389445321867586541823079791072930135922109917838172293503042013504600428 : Int) * (2198236958601429159095726986509693975895276972816609622037831776815213116022063957864981237017062435475461873629847125899930038734767735 : Int) = (-323142719146746302450112069412808431232272036764143470689076274760849483347997208461160612225634728003397684263331989508745636419479916 : Int) * 959475194879 * 2291082635938962609704924640895995083482791212667074065182631155672879574399505332044901256873551053664458257436500560131465 := rfl
  have hBridge22 : (q11EdgeS000G006082F04LogY * q11EdgeS000G006082F04LogH0) = N3.frac (-323142719146746302450112069412808431232272036764143470689076274760849483347997208461160612225634728003397684263331989508745636419479916) (2198236958601429159095726986509693975895276972816609622037831776815213116022063957864981237017062435475461873629847125899930038734767735) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2198236958601429159095726986509693975895276972816609622037831776815213116022063957864981237017062435475461873629847125899930038734767735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2198236958601429159095726986509693975895276972816609622037831776815213116022063957864981237017062435475461873629847125899930038734767735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-323142719146746302450112069412808431232272036764143470689076274760849483347997208461160612225634728003397684263331989508745636419479916 : Int) * (2198236958601429159095726986509693975895276972816609622037831776815213116022063957864981237017062435475461873629847125899930038734767735 : Int) = (-646285438293492604900224138825616862464544073528286941378152549521698966695994416922321224451269456006795368526663979017491272838959832 : Int) * 1 * 2198236958601429159095726986509693975895276972816609622037831776815213116022063957864981237017062435475461873629847125899930038734767735 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G006082F04LogY * q11EdgeS000G006082F04LogH0)) = N3.frac (-646285438293492604900224138825616862464544073528286941378152549521698966695994416922321224451269456006795368526663979017491272838959832) (2198236958601429159095726986509693975895276972816609622037831776815213116022063957864981237017062435475461873629847125899930038734767735) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (959475194879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (608702405265317892557369623606801740705562251656247533227363687495063618605248673372670971762373584105607256630167977556656110293652897873571841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (584034858915256920661367803297770979033385768367144142461187801874734220811773901056499698824449700689329219471866985096677919687588732104028426847281802239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (140036432897 : Int) * (56871210867076643047124880784049571149329862800691562477490155683347313955710059424615248777673856858398256836785562688439079747235841 : Int) * (584034858915256920661367803297770979033385768367144142461187801874734220811773901056499698824449700689329219471866985096677919687588732104028426847281802239 : Int) = (7964041504358515510624724976694682518174758498607260474073133259329149311103983366603015715497686327702270724426292930597986108696223569429861377 : Int) * 959475194879 * 608702405265317892557369623606801740705562251656247533227363687495063618605248673372670971762373584105607256630167977556656110293652897873571841 := rfl
  have hBridge32 : ((-q11EdgeS000G006082F04LogY) * q11EdgeS000G006082F04LogP6) = N3.frac (7964041504358515510624724976694682518174758498607260474073133259329149311103983366603015715497686327702270724426292930597986108696223569429861377) (584034858915256920661367803297770979033385768367144142461187801874734220811773901056499698824449700689329219471866985096677919687588732104028426847281802239) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (959475194879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (959475194879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (920592649588095027824641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-140036432897 : Int) * (-140036432897 : Int) * (920592649588095027824641 : Int) = (19610202538515983812609 : Int) * 959475194879 * 959475194879 := rfl
  have hBridge37 : (q11EdgeS000G006082F04LogY * q11EdgeS000G006082F04LogY) = N3.frac (19610202538515983812609) (920592649588095027824641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G006082F04LogY ^ 2) = (q11EdgeS000G006082F04LogY * q11EdgeS000G006082F04LogY) := pow_two q11EdgeS000G006082F04LogY
  have hBridge39 : (q11EdgeS000G006082F04LogY ^ 2) = N3.frac (19610202538515983812609) (920592649588095027824641) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (920592649588095027824641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (920592649588095027824641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 920592649588095027824641 - (19610202538515983812609 : Int) * 1) * (920592649588095027824641 : Int) = (900982447049579044012032 : Int) * 1 * 920592649588095027824641 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G006082F04LogY ^ 2)) = N3.frac (900982447049579044012032) (920592649588095027824641) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (584034858915256920661367803297770979033385768367144142461187801874734220811773901056499698824449700689329219471866985096677919687588732104028426847281802239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (920592649588095027824641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (571593914619203413673476487554696251584899559558497239207164290264962498816661735536788268019191751289101318568888547216708060911929670840729655725657161728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (900982447049579044012032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (7964041504358515510624724976694682518174758498607260474073133259329149311103983366603015715497686327702270724426292930597986108696223569429861377 : Int) * 920592649588095027824641 * (571593914619203413673476487554696251584899559558497239207164290264962498816661735536788268019191751289101318568888547216708060911929670840729655725657161728 : Int) = (7964041504358515510624724976694682518174758498607260474073133259329149311103983366603015715497686327702270724426292930597986108696223569429861377 : Int) * 584034858915256920661367803297770979033385768367144142461187801874734220811773901056499698824449700689329219471866985096677919687588732104028426847281802239 * (900982447049579044012032 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G006082F04LogY) * q11EdgeS000G006082F04LogP6) / ((1 : Rat) - (q11EdgeS000G006082F04LogY ^ 2))) = N3.frac (7964041504358515510624724976694682518174758498607260474073133259329149311103983366603015715497686327702270724426292930597986108696223569429861377) (571593914619203413673476487554696251584899559558497239207164290264962498816661735536788268019191751289101318568888547216708060911929670840729655725657161728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (571593914619203413673476487554696251584899559558497239207164290264962498816661735536788268019191751289101318568888547216708060911929670840729655725657161728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (285796957309601706836738243777348125792449779779248619603582145132481249408330867768394134009595875644550659284444273608354030455964835420364827862828580864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (7964041504358515510624724976694682518174758498607260474073133259329149311103983366603015715497686327702270724426292930597986108696223569429861377 : Int) * (285796957309601706836738243777348125792449779779248619603582145132481249408330867768394134009595875644550659284444273608354030455964835420364827862828580864 : Int) = (7964041504358515510624724976694682518174758498607260474073133259329149311103983366603015715497686327702270724426292930597986108696223569429861377 : Int) * 1 * 571593914619203413673476487554696251584899559558497239207164290264962498816661735536788268019191751289101318568888547216708060911929670840729655725657161728 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G006082F04LogY) * q11EdgeS000G006082F04LogP6) / ((1 : Rat) - (q11EdgeS000G006082F04LogY ^ 2)))) = N3.frac (7964041504358515510624724976694682518174758498607260474073133259329149311103983366603015715497686327702270724426292930597986108696223569429861377) (285796957309601706836738243777348125792449779779248619603582145132481249408330867768394134009595875644550659284444273608354030455964835420364827862828580864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS000G006082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS000G006082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G006082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G006082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((819438761983 : Int) * 549755813888 - (409719380991 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G006082F04LogUp - q11EdgeS000G006082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (819438761982 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (409719380991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (819438761982 : Int) = (1 : Int) * 1099511627776 * (409719380991 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G006082F04LogUp - q11EdgeS000G006082F04LogDown) / q11EdgeS000G006082F04LogDown) = N3.frac (1) (819438761982) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2198236958601429159095726986509693975895276972816609622037831776815213116022063957864981237017062435475461873629847125899930038734767735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (285796957309601706836738243777348125792449779779248619603582145132481249408330867768394134009595875644550659284444273608354030455964835420364827862828580864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (330095485692589971396432671562837085290279495645032155642137377628015843066622152272495224781083236369456011473533136017648905176639384910521376181567010897920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-646285438293492604900224138825616862464544073528286941378152549521698966695994416922321224451269456006795368526663979017491272838959832 : Int) * 285796957309601706836738243777348125792449779779248619603582145132481249408330867768394134009595875644550659284444273608354030455964835420364827862828580864 - (7964041504358515510624724976694682518174758498607260474073133259329149311103983366603015715497686327702270724426292930597986108696223569429861377 : Int) * 2198236958601429159095726986509693975895276972816609622037831776815213116022063957864981237017062435475461873629847125899930038734767735) * (330095485692589971396432671562837085290279495645032155642137377628015843066622152272495224781083236369456011473533136017648905176639384910521376181567010897920 : Int) = (-97048639290228582192350184850295243721186397257906061617825553216096837078064997180563685707388699838562173200368646442010600545945134614095163792651318673539 : Int) * 2198236958601429159095726986509693975895276972816609622037831776815213116022063957864981237017062435475461873629847125899930038734767735 * 285796957309601706836738243777348125792449779779248619603582145132481249408330867768394134009595875644550659284444273608354030455964835420364827862828580864 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G006082F04LogY * q11EdgeS000G006082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G006082F04LogY) * q11EdgeS000G006082F04LogP6) / ((1 : Rat) - (q11EdgeS000G006082F04LogY ^ 2))))) = N3.frac (-97048639290228582192350184850295243721186397257906061617825553216096837078064997180563685707388699838562173200368646442010600545945134614095163792651318673539) (330095485692589971396432671562837085290279495645032155642137377628015843066622152272495224781083236369456011473533136017648905176639384910521376181567010897920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G006082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (330095485692589971396432671562837085290279495645032155642137377628015843066622152272495224781083236369456011473533136017648905176639384910521376181567010897920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (31480358666666981830256716877254208115604352535727706493581521761705002123510565974473497846706699025102234980920137025608912007965029231121194475323392000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-97048639290228582192350184850295243721186397257906061617825553216096837078064997180563685707388699838562173200368646442010600545945134614095163792651318673539 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 330095485692589971396432671562837085290279495645032155642137377628015843066622152272495224781083236369456011473533136017648905176639384910521376181567010897920) * (31480358666666981830256716877254208115604352535727706493581521761705002123510565974473497846706699025102234980920137025608912007965029231121194475323392000000000000000000000 : Int) = (121667851643569797941752505658884534662116849683620422863616516873963879018639279680348146935553364372463300226703161735175828580411281093970041478241486349551893093922972909 : Int) * 330095485692589971396432671562837085290279495645032155642137377628015843066622152272495224781083236369456011473533136017648905176639384910521376181567010897920 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G006082F04LogY * q11EdgeS000G006082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G006082F04LogY) * q11EdgeS000G006082F04LogP6) / ((1 : Rat) - (q11EdgeS000G006082F04LogY ^ 2))))) + ((q11EdgeS000G006082F04LogK : Rat) * L2.lo)) = N3.frac (121667851643569797941752505658884534662116849683620422863616516873963879018639279680348146935553364372463300226703161735175828580411281093970041478241486349551893093922972909) (31480358666666981830256716877254208115604352535727706493581521761705002123510565974473497846706699025102234980920137025608912007965029231121194475323392000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2198236958601429159095726986509693975895276972816609622037831776815213116022063957864981237017062435475461873629847125899930038734767735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (285796957309601706836738243777348125792449779779248619603582145132481249408330867768394134009595875644550659284444273608354030455964835420364827862828580864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (330095485692589971396432671562837085290279495645032155642137377628015843066622152272495224781083236369456011473533136017648905176639384910521376181567010897920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-646285438293492604900224138825616862464544073528286941378152549521698966695994416922321224451269456006795368526663979017491272838959832 : Int) * 285796957309601706836738243777348125792449779779248619603582145132481249408330867768394134009595875644550659284444273608354030455964835420364827862828580864 + (7964041504358515510624724976694682518174758498607260474073133259329149311103983366603015715497686327702270724426292930597986108696223569429861377 : Int) * 2198236958601429159095726986509693975895276972816609622037831776815213116022063957864981237017062435475461873629847125899930038734767735) * (330095485692589971396432671562837085290279495645032155642137377628015843066622152272495224781083236369456011473533136017648905176639384910521376181567010897920 : Int) = (-97048639271831646317282014020752129025021680640922369486042781520987899249014662271913484130535733535762517783376401068585863876263786703006887347268338892669 : Int) * 2198236958601429159095726986509693975895276972816609622037831776815213116022063957864981237017062435475461873629847125899930038734767735 * 285796957309601706836738243777348125792449779779248619603582145132481249408330867768394134009595875644550659284444273608354030455964835420364827862828580864 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G006082F04LogY * q11EdgeS000G006082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G006082F04LogY) * q11EdgeS000G006082F04LogP6) / ((1 : Rat) - (q11EdgeS000G006082F04LogY ^ 2))))) = N3.frac (-97048639271831646317282014020752129025021680640922369486042781520987899249014662271913484130535733535762517783376401068585863876263786703006887347268338892669) (330095485692589971396432671562837085290279495645032155642137377628015843066622152272495224781083236369456011473533136017648905176639384910521376181567010897920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (330095485692589971396432671562837085290279495645032155642137377628015843066622152272495224781083236369456011473533136017648905176639384910521376181567010897920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (819438761982 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (330095485692589971396432671562837085290279495645032155642137377628015843066622152272495224781083236369456011473533136017648905176639384910521376181567010897920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-97048639271831646317282014020752129025021680640922369486042781520987899249014662271913484130535733535762517783376401068585863876263786703006887347268338892669 : Int) * 819438761982 + (1 : Int) * 330095485692589971396432671562837085290279495645032155642137377628015843066622152272495224781083236369456011473533136017648905176639384910521376181567010897920) * (330095485692589971396432671562837085290279495645032155642137377628015843066622152272495224781083236369456011473533136017648905176639384910521376181567010897920 : Int) = (-97048639271428815134517143870899246749164453171548996604160788162811839159151370053520523349161849102839129719190493059722500539081075488711256813295816458109 : Int) * 330095485692589971396432671562837085290279495645032155642137377628015843066622152272495224781083236369456011473533136017648905176639384910521376181567010897920 * 819438761982 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G006082F04LogY * q11EdgeS000G006082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G006082F04LogY) * q11EdgeS000G006082F04LogP6) / ((1 : Rat) - (q11EdgeS000G006082F04LogY ^ 2))))) + ((q11EdgeS000G006082F04LogUp - q11EdgeS000G006082F04LogDown) / q11EdgeS000G006082F04LogDown)) = N3.frac (-97048639271428815134517143870899246749164453171548996604160788162811839159151370053520523349161849102839129719190493059722500539081075488711256813295816458109) (330095485692589971396432671562837085290279495645032155642137377628015843066622152272495224781083236369456011473533136017648905176639384910521376181567010897920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G006082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (330095485692589971396432671562837085290279495645032155642137377628015843066622152272495224781083236369456011473533136017648905176639384910521376181567010897920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (31480358666666981830256716877254208115604352535727706493581521761705002123510565974473497846706699025102234980920137025608912007965029231121194475323392000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-97048639271428815134517143870899246749164453171548996604160788162811839159151370053520523349161849102839129719190493059722500539081075488711256813295816458109 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 330095485692589971396432671562837085290279495645032155642137377628015843066622152272495224781083236369456011473533136017648905176639384910521376181567010897920) * (31480358666666981830256716877254208115604352535727706493581521761705002123510565974473497846706699025102234980920137025608912007965029231121194475323392000000000000000000000 : Int) = (121667851645362683441688954127431548593429462228227021481685826301907603732228609532720436346776450123935584050657234000848973500350823668040952924852446215588606527864757011 : Int) * 330095485692589971396432671562837085290279495645032155642137377628015843066622152272495224781083236369456011473533136017648905176639384910521376181567010897920 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G006082F04LogY * q11EdgeS000G006082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G006082F04LogY) * q11EdgeS000G006082F04LogP6) / ((1 : Rat) - (q11EdgeS000G006082F04LogY ^ 2))))) + ((q11EdgeS000G006082F04LogUp - q11EdgeS000G006082F04LogDown) / q11EdgeS000G006082F04LogDown)) + ((q11EdgeS000G006082F04LogK : Rat) * L2.hi)) = N3.frac (121667851645362683441688954127431548593429462228227021481685826301907603732228609532720436346776450123935584050657234000848973500350823668040952924852446215588606527864757011) (31480358666666981830256716877254208115604352535727706493581521761705002123510565974473497846706699025102234980920137025608912007965029231121194475323392000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (31480358666666981830256716877254208115604352535727706493581521761705002123510565974473497846706699025102234980920137025608912007965029231121194475323392000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4249482003211 : Int) * 31480358666666981830256716877254208115604352535727706493581521761705002123510565974473497846706699025102234980920137025608912007965029231121194475323392000000000000000000000 ≤ (121667851643569797941752505658884534662116849683620422863616516873963879018639279680348146935553364372463300226703161735175828580411281093970041478241486349551893093922972909 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1534537737059525184501398398514076119780109712985904467433442556519108981696074842227456115661702289640929815801313356086178485429721403179999002074391881580796735739920384 rfl
  have hInt115 : (121667851643569797941752505658884534662116849683620422863616516873963879018639279680348146935553364372463300226703161735175828580411281093970041478241486349551893093922972909 : Int) * 1099511627776 < ((4249482003211 : Int)+1) * 31480358666666981830256716877254208115604352535727706493581521761705002123510565974473497846706699025102234980920137025608912007965029231121194475323392000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29945820929607456645755318478740131995824242822741802026148079205185893141814491132246041731044996735461305165118823669522733522535307827941195473249000118419203264260079615 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G006082F04LogY * q11EdgeS000G006082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G006082F04LogY) * q11EdgeS000G006082F04LogP6) / ((1 : Rat) - (q11EdgeS000G006082F04LogY ^ 2))))) + ((q11EdgeS000G006082F04LogK : Rat) * L2.lo))) = N3.frac (4249482003211) 1099511627776 := root129_rdn_cert (4249482003211 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (31480358666666981830256716877254208115604352535727706493581521761705002123510565974473497846706699025102234980920137025608912007965029231121194475323392000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4249482003274 : Int)-1) * 31480358666666981830256716877254208115604352535727706493581521761705002123510565974473497846706699025102234980920137025608912007965029231121194475323392000000000000000000000 < (121667851645362683441688954127431548593429462228227021481685826301907603732228609532720436346776450123935584050657234000848973500350823668040952924852446215588606527864757011 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21050754854818651913054577210432848191908908601926637372007233693852430890886690114534247290769338557318178492968717060205289117158804588833342439857773412158482747318337535 rfl
  have hInt119 : (121667851645362683441688954127431548593429462228227021481685826301907603732228609532720436346776450123935584050657234000848973500350823668040952924852446215588606527864757011 : Int) * 1099511627776 ≤ (4249482003274 : Int) * 31480358666666981830256716877254208115604352535727706493581521761705002123510565974473497846706699025102234980920137025608912007965029231121194475323392000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10429603811848329917202139666821359923695443933801069121574288067852571232623875859939250555937360467784056487951419965403622890806224642287852035465618587841517252681662464 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G006082F04LogY * q11EdgeS000G006082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G006082F04LogY) * q11EdgeS000G006082F04LogP6) / ((1 : Rat) - (q11EdgeS000G006082F04LogY ^ 2))))) + ((q11EdgeS000G006082F04LogUp - q11EdgeS000G006082F04LogDown) / q11EdgeS000G006082F04LogDown)) + ((q11EdgeS000G006082F04LogK : Rat) * L2.hi))) = N3.frac (4249482003274) 1099511627776 := root129_rup_cert (4249482003274 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G006082F04LogPositive.lo = N3.frac (4249482003211) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G006082F04LogPositive.hi = N3.frac (2124741001637) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4249482003211 : Int) * 1099511627776 = (4249482003211 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G006082F04LogY * q11EdgeS000G006082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G006082F04LogY) * q11EdgeS000G006082F04LogP6) / ((1 : Rat) - (q11EdgeS000G006082F04LogY ^ 2))))) + ((q11EdgeS000G006082F04LogK : Rat) * L2.lo))) = q11EdgeS000G006082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4249482003274 : Int) * 549755813888 = (2124741001637 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G006082F04LogY * q11EdgeS000G006082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G006082F04LogY) * q11EdgeS000G006082F04LogP6) / ((1 : Rat) - (q11EdgeS000G006082F04LogY ^ 2))))) + ((q11EdgeS000G006082F04LogUp - q11EdgeS000G006082F04LogDown) / q11EdgeS000G006082F04LogDown)) + ((q11EdgeS000G006082F04LogK : Rat) * L2.hi))) = q11EdgeS000G006082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G006082F04LogValue : QI := ⟨((4249482003211 : Rat) / 1099511627776), ((2124741001637 : Rat) / 549755813888)⟩
theorem q11EdgeS000G006082F04LogValue_exact : logI q11EdgeS000G006082F04LogArgument = q11EdgeS000G006082F04LogValue := by
  refine q11LogI082_exact q11EdgeS000G006082F04LogArgument q11EdgeS000G006082F04LogK q11EdgeS000G006082F04LogPositive q11EdgeS000G006082F04LogValue q11EdgeS000G006082F04LogK_exact q11EdgeS000G006082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082F04LogArgument = N3.frac (1192499616869082851230839554573104749968971481) (25001242765487248743070321215970812025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25001242765487248743070321215970812025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25001242765487248743070321215970812024999999 rfl
  have hInt7 : (0 : Int) * 25001242765487248743070321215970812025000000 < (1192499616869082851230839554573104749968971481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1192499616869082851230839554573104749968971480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G006082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G006082F04LogPositive.lo = N3.frac (4249482003211) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G006082F04LogPositive.hi = N3.frac (2124741001637) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G006082F04LogValue.lo = N3.frac (4249482003211) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G006082F04LogValue.hi = N3.frac (2124741001637) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4249482003211 : Int) * 1099511627776 = (4249482003211 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G006082F04LogPositive.lo = q11EdgeS000G006082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2124741001637 : Int) * 549755813888 = (2124741001637 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G006082F04LogPositive.hi = q11EdgeS000G006082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G006082F04AtanMagnitude : Rat := ((34532540571413691982309 : Rat) / 57083734550000000000)
def q11EdgeS000G006082F04AtanReduced : Rat := ((57083734550000000000 : Rat) / 34532540571413691982309)
def q11EdgeS000G006082F04AtanRatio : Rat := ((57083734550000000000 : Rat) / 34532540571413691982309)
def q11EdgeS000G006082F04AtanDown : Rat := ((227192341 : Rat) / 137438953472)
def q11EdgeS000G006082F04AtanUp : Rat := ((1817538729 : Rat) / 1099511627776)
def q11EdgeS000G006082F04AtanIndex : Nat := 0
theorem q11EdgeS000G006082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G006082F04AtanArgument = q11EdgeS000G006082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS000G006082F04AtanArgument = N3.frac (34532540571413691982309) (57083734550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (57083734550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57083734549999999999 rfl
  have hInt5 : (0 : Int) * 57083734550000000000 ≤ (34532540571413691982309 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34532540571413691982309 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G006082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G006082F04AtanMagnitude = N3.frac (34532540571413691982309) (57083734550000000000) := rfl
  have hInt8 : (57083734550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (57083734550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34532540571413691982309 : Int) * 57083734550000000000 = (34532540571413691982309 : Int) * 57083734550000000000 := rfl
  have hBridge11 : q11EdgeS000G006082F04AtanArgument = q11EdgeS000G006082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G006082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS000G006082F04AtanMagnitude = q11EdgeS000G006082F04AtanReduced := by
  have hBridge1 : q11EdgeS000G006082F04AtanMagnitude = N3.frac (34532540571413691982309) (57083734550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (57083734550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57083734549999999999 rfl
  have hInt5 : (1 : Int) * 57083734550000000000 < (34532540571413691982309 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34475456836863691982308 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G006082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (57083734550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34532540571413691982309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34532540571413691982309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 57083734550000000000 * (34532540571413691982309 : Int) = (57083734550000000000 : Int) * 1 * (34532540571413691982309 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G006082F04AtanMagnitude) = N3.frac (57083734550000000000) (34532540571413691982309) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G006082F04AtanReduced = N3.frac (57083734550000000000) (34532540571413691982309) := rfl
  have hInt14 : (34532540571413691982309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34532540571413691982309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (57083734550000000000 : Int) * 34532540571413691982309 = (57083734550000000000 : Int) * 34532540571413691982309 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G006082F04AtanMagnitude) = q11EdgeS000G006082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G006082F04AtanIndex_exact : atIdx q11EdgeS000G006082F04AtanReduced = q11EdgeS000G006082F04AtanIndex := by
  have hBridge1 : q11EdgeS000G006082F04AtanReduced = N3.frac (57083734550000000000) (34532540571413691982309) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (34532540571413691982309 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34532540571413691982308 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (57083734550000000000 : Int) * 8 < (1 : Int) * 34532540571413691982309 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34075870695013691982308 rfl
  have hBridge13 : q11EdgeS000G006082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G006082F04AtanIndex]
theorem q11EdgeS000G006082F04AtanRatio_exact : (q11EdgeS000G006082F04AtanReduced - (q11EdgeS000G006082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS000G006082F04AtanReduced * ((q11EdgeS000G006082F04AtanIndex : Rat) / 4)) = q11EdgeS000G006082F04AtanRatio := by
  have hBridge1 : q11EdgeS000G006082F04AtanReduced = N3.frac (57083734550000000000) (34532540571413691982309) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G006082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G006082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G006082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G006082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (34532540571413691982309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34532540571413691982309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((57083734550000000000 : Int) * 1 - (0 : Int) * 34532540571413691982309) * (34532540571413691982309 : Int) = (57083734550000000000 : Int) * 34532540571413691982309 * 1 := rfl
  have hBridge16 : (q11EdgeS000G006082F04AtanReduced - ((q11EdgeS000G006082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (57083734550000000000) (34532540571413691982309) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (34532540571413691982309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57083734550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 34532540571413691982309 * 1 := rfl
  have hBridge22 : (q11EdgeS000G006082F04AtanReduced * ((q11EdgeS000G006082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G006082F04AtanReduced * ((q11EdgeS000G006082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (34532540571413691982309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34532540571413691982309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (57083734550000000000 : Int) * 1 * (34532540571413691982309 : Int) = (57083734550000000000 : Int) * 34532540571413691982309 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G006082F04AtanReduced - ((q11EdgeS000G006082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G006082F04AtanReduced * ((q11EdgeS000G006082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (57083734550000000000) (34532540571413691982309) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G006082F04AtanRatio = N3.frac (57083734550000000000) (34532540571413691982309) := rfl
  have hInt35 : (34532540571413691982309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (34532540571413691982309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (57083734550000000000 : Int) * 34532540571413691982309 = (57083734550000000000 : Int) * 34532540571413691982309 := rfl
  have hBridge38 : ((q11EdgeS000G006082F04AtanReduced - ((q11EdgeS000G006082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G006082F04AtanReduced * ((q11EdgeS000G006082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G006082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G006082F04AtanDown_exact : rdn q11EdgeS000G006082F04AtanRatio = q11EdgeS000G006082F04AtanDown := by
  have hBridge1 : q11EdgeS000G006082F04AtanRatio = N3.frac (57083734550000000000) (34532540571413691982309) := rfl
  have hInt2 : 0 < (34532540571413691982309 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (1817538728 : Int) * 34532540571413691982309 ≤ (57083734550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29827955973490301637048 rfl
  have hInt4 : (57083734550000000000 : Int) * 1099511627776 < ((1817538728 : Int)+1) * 34532540571413691982309 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4704584597923390345260 rfl
  have hBridge5 : (rdn q11EdgeS000G006082F04AtanRatio) = N3.frac (1817538728) 1099511627776 := root129_rdn_cert (1817538728 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G006082F04AtanDown = N3.frac (227192341) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1817538728 : Int) * 137438953472 = (227192341 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G006082F04AtanRatio) = q11EdgeS000G006082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G006082F04AtanUp_exact : rup q11EdgeS000G006082F04AtanRatio = q11EdgeS000G006082F04AtanUp := by
  have hBridge1 : q11EdgeS000G006082F04AtanRatio = N3.frac (57083734550000000000) (34532540571413691982309) := rfl
  have hInt2 : 0 < (34532540571413691982309 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((1817538729 : Int)-1) * 34532540571413691982309 < (57083734550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29827955973490301637047 rfl
  have hInt4 : (57083734550000000000 : Int) * 1099511627776 ≤ (1817538729 : Int) * 34532540571413691982309 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4704584597923390345261 rfl
  have hBridge5 : (rup q11EdgeS000G006082F04AtanRatio) = N3.frac (1817538729) 1099511627776 := root129_rup_cert (1817538729 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G006082F04AtanUp = N3.frac (1817538729) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1817538729 : Int) * 1099511627776 = (1817538729 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G006082F04AtanRatio) = q11EdgeS000G006082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G006082F04AtanH0 : Rat := ((8332997260397179985993367297904844458684601067370858378518249365625196460467288886587900600339423498226682600585277 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS000G006082F04AtanH1 : Rat := ((147048293451867485489203750790515069454962320335062742365652913165152402290548433542583082843 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS000G006082F04AtanH2 : Rat := ((4670801643523581534836481399537131443028514696283431233261146679705677 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS000G006082F04AtanH3 : Rat := ((35324305319219155463786455449143184517087272079 : Rat) / (693 * 2 ^ 148))
def q11EdgeS000G006082F04AtanH4 : Rat := ((207783660699026107860095 : Rat) / (99 * 2 ^ 74))
def q11EdgeS000G006082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G006082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G006082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G006082F04AtanP1 : Rat := ((51616359809060281 : Rat) / (1 * 2 ^ 74))
def q11EdgeS000G006082F04AtanP2 : Rat := ((2664248599938373488052296291798961 : Rat) / (1 * 2 ^ 148))
def q11EdgeS000G006082F04AtanP3 : Rat := ((137518814355204184755386573098404907341124382168041 : Rat) / (1 * 2 ^ 222))
def q11EdgeS000G006082F04AtanP4 : Rat := ((7098220602273583303644692071395987119303726558827858075545640679521 : Rat) / (1 * 2 ^ 296))
def q11EdgeS000G006082F04AtanP5 : Rat := ((366384308611037847092784980925311793751466381114546875660842795428235160537291205401 : Rat) / (1 * 2 ^ 370))
def q11EdgeS000G006082F04AtanP6 : Rat := ((18911424301661112556965296155772695473222045369214706123026812381220877548708910063901688579561777681 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS000G006082F04AtanH6_exact : hsum (-q11EdgeS000G006082F04AtanDown ^ 2) 6 0 = q11EdgeS000G006082F04AtanH6 := by
  have hBridge1 : q11EdgeS000G006082F04AtanDown = N3.frac (227192341) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (227192341 : Int) * (227192341 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (51616359809060281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G006082F04AtanDown * q11EdgeS000G006082F04AtanDown) = N3.frac (51616359809060281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082F04AtanDown ^ 2) = (q11EdgeS000G006082F04AtanDown * q11EdgeS000G006082F04AtanDown) := pow_two q11EdgeS000G006082F04AtanDown
  have hBridge8 : (q11EdgeS000G006082F04AtanDown ^ 2) = N3.frac (51616359809060281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082F04AtanDown ^ 2)) = N3.frac (-51616359809060281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (51616359809060281) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G006082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G006082F04AtanH5_exact : hsum (-q11EdgeS000G006082F04AtanDown ^ 2) 5 1 = q11EdgeS000G006082F04AtanH5 := by
  have hBridge1 : q11EdgeS000G006082F04AtanDown = N3.frac (227192341) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (227192341 : Int) * (227192341 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (51616359809060281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G006082F04AtanDown * q11EdgeS000G006082F04AtanDown) = N3.frac (51616359809060281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082F04AtanDown ^ 2) = (q11EdgeS000G006082F04AtanDown * q11EdgeS000G006082F04AtanDown) := pow_two q11EdgeS000G006082F04AtanDown
  have hBridge8 : (q11EdgeS000G006082F04AtanDown ^ 2) = N3.frac (51616359809060281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082F04AtanDown ^ 2)) = N3.frac (-51616359809060281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (51616359809060281) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-51616359809060281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G006082F04AtanDown ^ 2)) * q11EdgeS000G006082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G006082F04AtanDown ^ 2)) * q11EdgeS000G006082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G006082F04AtanDown ^ 2)) * q11EdgeS000G006082F04AtanH6)) = q11EdgeS000G006082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082F04AtanDown ^ 2) 5 0 q11EdgeS000G006082F04AtanH6 q11EdgeS000G006082F04AtanH5 q11EdgeS000G006082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c34ff65bc46d475b : q11EdgeS000G006082F04AtanH4 = N3.frac (207783660699026107860095) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G006082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082F04AtanH4_exact : hsum (-q11EdgeS000G006082F04AtanDown ^ 2) 4 2 = q11EdgeS000G006082F04AtanH4 := by
  have hBridge1 : q11EdgeS000G006082F04AtanDown = N3.frac (227192341) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (227192341 : Int) * (227192341 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (51616359809060281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G006082F04AtanDown * q11EdgeS000G006082F04AtanDown) = N3.frac (51616359809060281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082F04AtanDown ^ 2) = (q11EdgeS000G006082F04AtanDown * q11EdgeS000G006082F04AtanDown) := pow_two q11EdgeS000G006082F04AtanDown
  have hBridge8 : (q11EdgeS000G006082F04AtanDown ^ 2) = N3.frac (51616359809060281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082F04AtanDown ^ 2)) = N3.frac (-51616359809060281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (51616359809060281) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082F04AtanH4 = N3.frac (207783660699026107860095) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_c34ff65bc46d475b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-51616359809060281 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-51616359809060281 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G006082F04AtanDown ^ 2)) * q11EdgeS000G006082F04AtanH5) = N3.frac (-51616359809060281) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-51616359809060281 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207783660699026107860095 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G006082F04AtanDown ^ 2)) * q11EdgeS000G006082F04AtanH5)) = N3.frac (207783660699026107860095) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207783660699026107860095 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207783660699026107860095 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G006082F04AtanDown ^ 2)) * q11EdgeS000G006082F04AtanH5)) = q11EdgeS000G006082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082F04AtanDown ^ 2) 4 1 q11EdgeS000G006082F04AtanH5 q11EdgeS000G006082F04AtanH4 q11EdgeS000G006082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a6d87de076584c82 : q11EdgeS000G006082F04AtanH3 = N3.frac (35324305319219155463786455449143184517087272079) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G006082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082F04AtanH3_exact : hsum (-q11EdgeS000G006082F04AtanDown ^ 2) 3 3 = q11EdgeS000G006082F04AtanH3 := by
  have hBridge1 : q11EdgeS000G006082F04AtanDown = N3.frac (227192341) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (227192341 : Int) * (227192341 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (51616359809060281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G006082F04AtanDown * q11EdgeS000G006082F04AtanDown) = N3.frac (51616359809060281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082F04AtanDown ^ 2) = (q11EdgeS000G006082F04AtanDown * q11EdgeS000G006082F04AtanDown) := pow_two q11EdgeS000G006082F04AtanDown
  have hBridge8 : (q11EdgeS000G006082F04AtanDown ^ 2) = N3.frac (51616359809060281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082F04AtanDown ^ 2)) = N3.frac (-51616359809060281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (51616359809060281) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082F04AtanH3 = N3.frac (35324305319219155463786455449143184517087272079) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_a6d87de076584c82
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082F04AtanH4 = N3.frac (207783660699026107860095) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_c34ff65bc46d475b
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-51616359809060281 : Int) * (207783660699026107860095 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-10725036193084629446042104545729769386695 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G006082F04AtanDown ^ 2)) * q11EdgeS000G006082F04AtanH4) = N3.frac (-10725036193084629446042104545729769386695) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-10725036193084629446042104545729769386695 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35324305319219155463786455449143184517087272079 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G006082F04AtanDown ^ 2)) * q11EdgeS000G006082F04AtanH4)) = N3.frac (35324305319219155463786455449143184517087272079) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35324305319219155463786455449143184517087272079 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35324305319219155463786455449143184517087272079 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G006082F04AtanDown ^ 2)) * q11EdgeS000G006082F04AtanH4)) = q11EdgeS000G006082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082F04AtanDown ^ 2) 3 2 q11EdgeS000G006082F04AtanH4 q11EdgeS000G006082F04AtanH3 q11EdgeS000G006082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_69947351924f5c8f : q11EdgeS000G006082F04AtanH2 = N3.frac (4670801643523581534836481399537131443028514696283431233261146679705677) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G006082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082F04AtanH2_exact : hsum (-q11EdgeS000G006082F04AtanDown ^ 2) 2 4 = q11EdgeS000G006082F04AtanH2 := by
  have hBridge1 : q11EdgeS000G006082F04AtanDown = N3.frac (227192341) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (227192341 : Int) * (227192341 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (51616359809060281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G006082F04AtanDown * q11EdgeS000G006082F04AtanDown) = N3.frac (51616359809060281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082F04AtanDown ^ 2) = (q11EdgeS000G006082F04AtanDown * q11EdgeS000G006082F04AtanDown) := pow_two q11EdgeS000G006082F04AtanDown
  have hBridge8 : (q11EdgeS000G006082F04AtanDown ^ 2) = N3.frac (51616359809060281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082F04AtanDown ^ 2)) = N3.frac (-51616359809060281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (51616359809060281) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082F04AtanH2 = N3.frac (4670801643523581534836481399537131443028514696283431233261146679705677) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_69947351924f5c8f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082F04AtanH3 = N3.frac (35324305319219155463786455449143184517087272079) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_a6d87de076584c82
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-51616359809060281 : Int) * (35324305319219155463786455449143184517087272079 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-1823312053361917915792857803914235824114984344589818010759194199 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G006082F04AtanDown ^ 2)) * q11EdgeS000G006082F04AtanH3) = N3.frac (-1823312053361917915792857803914235824114984344589818010759194199) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-1823312053361917915792857803914235824114984344589818010759194199 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4670801643523581534836481399537131443028514696283431233261146679705677 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G006082F04AtanDown ^ 2)) * q11EdgeS000G006082F04AtanH3)) = N3.frac (4670801643523581534836481399537131443028514696283431233261146679705677) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4670801643523581534836481399537131443028514696283431233261146679705677 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4670801643523581534836481399537131443028514696283431233261146679705677 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G006082F04AtanDown ^ 2)) * q11EdgeS000G006082F04AtanH3)) = q11EdgeS000G006082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082F04AtanDown ^ 2) 2 3 q11EdgeS000G006082F04AtanH3 q11EdgeS000G006082F04AtanH2 q11EdgeS000G006082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e80bd24be4c61f06 : q11EdgeS000G006082F04AtanH1 = N3.frac (147048293451867485489203750790515069454962320335062742365652913165152402290548433542583082843) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G006082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082F04AtanH1_exact : hsum (-q11EdgeS000G006082F04AtanDown ^ 2) 1 5 = q11EdgeS000G006082F04AtanH1 := by
  have hBridge1 : q11EdgeS000G006082F04AtanDown = N3.frac (227192341) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (227192341 : Int) * (227192341 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (51616359809060281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G006082F04AtanDown * q11EdgeS000G006082F04AtanDown) = N3.frac (51616359809060281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082F04AtanDown ^ 2) = (q11EdgeS000G006082F04AtanDown * q11EdgeS000G006082F04AtanDown) := pow_two q11EdgeS000G006082F04AtanDown
  have hBridge8 : (q11EdgeS000G006082F04AtanDown ^ 2) = N3.frac (51616359809060281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082F04AtanDown ^ 2)) = N3.frac (-51616359809060281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (51616359809060281) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082F04AtanH1 = N3.frac (147048293451867485489203750790515069454962320335062742365652913165152402290548433542583082843) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_e80bd24be4c61f06
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082F04AtanH2 = N3.frac (4670801643523581534836481399537131443028514696283431233261146679705677) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_69947351924f5c8f
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-51616359809060281 : Int) * (4670801643523581534836481399537131443028514696283431233261146679705677 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-241089778228863299672341536916545940554332697030727143475522616997786117434935030915237 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G006082F04AtanDown ^ 2)) * q11EdgeS000G006082F04AtanH2) = N3.frac (-241089778228863299672341536916545940554332697030727143475522616997786117434935030915237) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-241089778228863299672341536916545940554332697030727143475522616997786117434935030915237 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (147048293451867485489203750790515069454962320335062742365652913165152402290548433542583082843 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G006082F04AtanDown ^ 2)) * q11EdgeS000G006082F04AtanH2)) = N3.frac (147048293451867485489203750790515069454962320335062742365652913165152402290548433542583082843) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (147048293451867485489203750790515069454962320335062742365652913165152402290548433542583082843 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (147048293451867485489203750790515069454962320335062742365652913165152402290548433542583082843 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G006082F04AtanDown ^ 2)) * q11EdgeS000G006082F04AtanH2)) = q11EdgeS000G006082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082F04AtanDown ^ 2) 1 4 q11EdgeS000G006082F04AtanH2 q11EdgeS000G006082F04AtanH1 q11EdgeS000G006082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d08f6afb016e30d2 : q11EdgeS000G006082F04AtanH0 = N3.frac (8332997260397179985993367297904844458684601067370858378518249365625196460467288886587900600339423498226682600585277) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G006082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082F04AtanH0_exact : hsum (-q11EdgeS000G006082F04AtanDown ^ 2) 0 6 = q11EdgeS000G006082F04AtanH0 := by
  have hBridge1 : q11EdgeS000G006082F04AtanDown = N3.frac (227192341) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (227192341 : Int) * (227192341 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (51616359809060281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G006082F04AtanDown * q11EdgeS000G006082F04AtanDown) = N3.frac (51616359809060281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082F04AtanDown ^ 2) = (q11EdgeS000G006082F04AtanDown * q11EdgeS000G006082F04AtanDown) := pow_two q11EdgeS000G006082F04AtanDown
  have hBridge8 : (q11EdgeS000G006082F04AtanDown ^ 2) = N3.frac (51616359809060281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082F04AtanDown ^ 2)) = N3.frac (-51616359809060281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (51616359809060281) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082F04AtanH0 = N3.frac (8332997260397179985993367297904844458684601067370858378518249365625196460467288886587900600339423498226682600585277) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_d08f6afb016e30d2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082F04AtanH1 = N3.frac (147048293451867485489203750790515069454962320335062742365652913165152402290548433542583082843) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_e80bd24be4c61f06
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-51616359809060281 : Int) * (147048293451867485489203750790515069454962320335062742365652913165152402290548433542583082843 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-7590097624119874972176399209608368700725363685853930532167926526314083360208172257637769477423123107803858883 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G006082F04AtanDown ^ 2)) * q11EdgeS000G006082F04AtanH1) = N3.frac (-7590097624119874972176399209608368700725363685853930532167926526314083360208172257637769477423123107803858883) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-7590097624119874972176399209608368700725363685853930532167926526314083360208172257637769477423123107803858883 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8332997260397179985993367297904844458684601067370858378518249365625196460467288886587900600339423498226682600585277 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G006082F04AtanDown ^ 2)) * q11EdgeS000G006082F04AtanH1)) = N3.frac (8332997260397179985993367297904844458684601067370858378518249365625196460467288886587900600339423498226682600585277) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8332997260397179985993367297904844458684601067370858378518249365625196460467288886587900600339423498226682600585277 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8332997260397179985993367297904844458684601067370858378518249365625196460467288886587900600339423498226682600585277 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G006082F04AtanDown ^ 2)) * q11EdgeS000G006082F04AtanH1)) = q11EdgeS000G006082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082F04AtanDown ^ 2) 0 5 q11EdgeS000G006082F04AtanH1 q11EdgeS000G006082F04AtanH0 q11EdgeS000G006082F04AtanH1_exact hBridge33
theorem q11EdgeS000G006082F04AtanP0_exact : (q11EdgeS000G006082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G006082F04AtanP0 := by
  have hBridge1 : q11EdgeS000G006082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G006082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_906184be5dc34620 : q11EdgeS000G006082F04AtanP1 = N3.frac (51616359809060281) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G006082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082F04AtanP1_exact : (q11EdgeS000G006082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G006082F04AtanP1 := by
  have hBridge1 : q11EdgeS000G006082F04AtanP1 = N3.frac (51616359809060281) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_906184be5dc34620
  have hBridge2 : q11EdgeS000G006082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G006082F04AtanDown = N3.frac (227192341) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (227192341 : Int) * (227192341 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (51616359809060281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G006082F04AtanDown * q11EdgeS000G006082F04AtanDown) = N3.frac (51616359809060281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082F04AtanDown ^ 2) = (q11EdgeS000G006082F04AtanDown * q11EdgeS000G006082F04AtanDown) := pow_two q11EdgeS000G006082F04AtanDown
  have hBridge10 : (q11EdgeS000G006082F04AtanDown ^ 2) = N3.frac (51616359809060281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (51616359809060281 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (51616359809060281 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082F04AtanP0 * (q11EdgeS000G006082F04AtanDown ^ 2)) = N3.frac (51616359809060281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (51616359809060281 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (51616359809060281 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082F04AtanP0 * (q11EdgeS000G006082F04AtanDown ^ 2)) = q11EdgeS000G006082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082F04AtanDown ^ 2) 0 q11EdgeS000G006082F04AtanP0 q11EdgeS000G006082F04AtanP1 q11EdgeS000G006082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_198925a7c5fe6c39 : q11EdgeS000G006082F04AtanP2 = N3.frac (2664248599938373488052296291798961) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G006082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082F04AtanP2_exact : (q11EdgeS000G006082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G006082F04AtanP2 := by
  have hBridge1 : q11EdgeS000G006082F04AtanP2 = N3.frac (2664248599938373488052296291798961) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_198925a7c5fe6c39
  have hBridge2 : q11EdgeS000G006082F04AtanP1 = N3.frac (51616359809060281) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_906184be5dc34620
  have hBridge3 : q11EdgeS000G006082F04AtanDown = N3.frac (227192341) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (227192341 : Int) * (227192341 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (51616359809060281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G006082F04AtanDown * q11EdgeS000G006082F04AtanDown) = N3.frac (51616359809060281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082F04AtanDown ^ 2) = (q11EdgeS000G006082F04AtanDown * q11EdgeS000G006082F04AtanDown) := pow_two q11EdgeS000G006082F04AtanDown
  have hBridge10 : (q11EdgeS000G006082F04AtanDown ^ 2) = N3.frac (51616359809060281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (51616359809060281 : Int) * (51616359809060281 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (2664248599938373488052296291798961 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082F04AtanP1 * (q11EdgeS000G006082F04AtanDown ^ 2)) = N3.frac (2664248599938373488052296291798961) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2664248599938373488052296291798961 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (2664248599938373488052296291798961 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082F04AtanP1 * (q11EdgeS000G006082F04AtanDown ^ 2)) = q11EdgeS000G006082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082F04AtanDown ^ 2) 1 q11EdgeS000G006082F04AtanP1 q11EdgeS000G006082F04AtanP2 q11EdgeS000G006082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_36084f0f483cf3e1 : q11EdgeS000G006082F04AtanP3 = N3.frac (137518814355204184755386573098404907341124382168041) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G006082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082F04AtanP3_exact : (q11EdgeS000G006082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G006082F04AtanP3 := by
  have hBridge1 : q11EdgeS000G006082F04AtanP3 = N3.frac (137518814355204184755386573098404907341124382168041) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_36084f0f483cf3e1
  have hBridge2 : q11EdgeS000G006082F04AtanP2 = N3.frac (2664248599938373488052296291798961) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_198925a7c5fe6c39
  have hBridge3 : q11EdgeS000G006082F04AtanDown = N3.frac (227192341) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (227192341 : Int) * (227192341 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (51616359809060281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G006082F04AtanDown * q11EdgeS000G006082F04AtanDown) = N3.frac (51616359809060281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082F04AtanDown ^ 2) = (q11EdgeS000G006082F04AtanDown * q11EdgeS000G006082F04AtanDown) := pow_two q11EdgeS000G006082F04AtanDown
  have hBridge10 : (q11EdgeS000G006082F04AtanDown ^ 2) = N3.frac (51616359809060281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2664248599938373488052296291798961 : Int) * (51616359809060281 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (137518814355204184755386573098404907341124382168041 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082F04AtanP2 * (q11EdgeS000G006082F04AtanDown ^ 2)) = N3.frac (137518814355204184755386573098404907341124382168041) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (137518814355204184755386573098404907341124382168041 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (137518814355204184755386573098404907341124382168041 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082F04AtanP2 * (q11EdgeS000G006082F04AtanDown ^ 2)) = q11EdgeS000G006082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082F04AtanDown ^ 2) 2 q11EdgeS000G006082F04AtanP2 q11EdgeS000G006082F04AtanP3 q11EdgeS000G006082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5cd9ff41f662b072 : q11EdgeS000G006082F04AtanP4 = N3.frac (7098220602273583303644692071395987119303726558827858075545640679521) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G006082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082F04AtanP4_exact : (q11EdgeS000G006082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G006082F04AtanP4 := by
  have hBridge1 : q11EdgeS000G006082F04AtanP4 = N3.frac (7098220602273583303644692071395987119303726558827858075545640679521) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_5cd9ff41f662b072
  have hBridge2 : q11EdgeS000G006082F04AtanP3 = N3.frac (137518814355204184755386573098404907341124382168041) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_36084f0f483cf3e1
  have hBridge3 : q11EdgeS000G006082F04AtanDown = N3.frac (227192341) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (227192341 : Int) * (227192341 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (51616359809060281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G006082F04AtanDown * q11EdgeS000G006082F04AtanDown) = N3.frac (51616359809060281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082F04AtanDown ^ 2) = (q11EdgeS000G006082F04AtanDown * q11EdgeS000G006082F04AtanDown) := pow_two q11EdgeS000G006082F04AtanDown
  have hBridge10 : (q11EdgeS000G006082F04AtanDown ^ 2) = N3.frac (51616359809060281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (137518814355204184755386573098404907341124382168041 : Int) * (51616359809060281 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (7098220602273583303644692071395987119303726558827858075545640679521 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082F04AtanP3 * (q11EdgeS000G006082F04AtanDown ^ 2)) = N3.frac (7098220602273583303644692071395987119303726558827858075545640679521) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7098220602273583303644692071395987119303726558827858075545640679521 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (7098220602273583303644692071395987119303726558827858075545640679521 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082F04AtanP3 * (q11EdgeS000G006082F04AtanDown ^ 2)) = q11EdgeS000G006082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082F04AtanDown ^ 2) 3 q11EdgeS000G006082F04AtanP3 q11EdgeS000G006082F04AtanP4 q11EdgeS000G006082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d4a9ff2c1efee28a : q11EdgeS000G006082F04AtanP5 = N3.frac (366384308611037847092784980925311793751466381114546875660842795428235160537291205401) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G006082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082F04AtanP5_exact : (q11EdgeS000G006082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G006082F04AtanP5 := by
  have hBridge1 : q11EdgeS000G006082F04AtanP5 = N3.frac (366384308611037847092784980925311793751466381114546875660842795428235160537291205401) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_d4a9ff2c1efee28a
  have hBridge2 : q11EdgeS000G006082F04AtanP4 = N3.frac (7098220602273583303644692071395987119303726558827858075545640679521) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_5cd9ff41f662b072
  have hBridge3 : q11EdgeS000G006082F04AtanDown = N3.frac (227192341) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (227192341 : Int) * (227192341 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (51616359809060281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G006082F04AtanDown * q11EdgeS000G006082F04AtanDown) = N3.frac (51616359809060281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082F04AtanDown ^ 2) = (q11EdgeS000G006082F04AtanDown * q11EdgeS000G006082F04AtanDown) := pow_two q11EdgeS000G006082F04AtanDown
  have hBridge10 : (q11EdgeS000G006082F04AtanDown ^ 2) = N3.frac (51616359809060281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7098220602273583303644692071395987119303726558827858075545640679521 : Int) * (51616359809060281 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (366384308611037847092784980925311793751466381114546875660842795428235160537291205401 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082F04AtanP4 * (q11EdgeS000G006082F04AtanDown ^ 2)) = N3.frac (366384308611037847092784980925311793751466381114546875660842795428235160537291205401) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (366384308611037847092784980925311793751466381114546875660842795428235160537291205401 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (366384308611037847092784980925311793751466381114546875660842795428235160537291205401 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082F04AtanP4 * (q11EdgeS000G006082F04AtanDown ^ 2)) = q11EdgeS000G006082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082F04AtanDown ^ 2) 4 q11EdgeS000G006082F04AtanP4 q11EdgeS000G006082F04AtanP5 q11EdgeS000G006082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8c940effba2344b7 : q11EdgeS000G006082F04AtanP6 = N3.frac (18911424301661112556965296155772695473222045369214706123026812381220877548708910063901688579561777681) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS000G006082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082F04AtanP6_exact : (q11EdgeS000G006082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G006082F04AtanP6 := by
  have hBridge1 : q11EdgeS000G006082F04AtanP6 = N3.frac (18911424301661112556965296155772695473222045369214706123026812381220877548708910063901688579561777681) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_8c940effba2344b7
  have hBridge2 : q11EdgeS000G006082F04AtanP5 = N3.frac (366384308611037847092784980925311793751466381114546875660842795428235160537291205401) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_d4a9ff2c1efee28a
  have hBridge3 : q11EdgeS000G006082F04AtanDown = N3.frac (227192341) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (227192341 : Int) * (227192341 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (51616359809060281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G006082F04AtanDown * q11EdgeS000G006082F04AtanDown) = N3.frac (51616359809060281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082F04AtanDown ^ 2) = (q11EdgeS000G006082F04AtanDown * q11EdgeS000G006082F04AtanDown) := pow_two q11EdgeS000G006082F04AtanDown
  have hBridge10 : (q11EdgeS000G006082F04AtanDown ^ 2) = N3.frac (51616359809060281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (366384308611037847092784980925311793751466381114546875660842795428235160537291205401 : Int) * (51616359809060281 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (18911424301661112556965296155772695473222045369214706123026812381220877548708910063901688579561777681 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082F04AtanP5 * (q11EdgeS000G006082F04AtanDown ^ 2)) = N3.frac (18911424301661112556965296155772695473222045369214706123026812381220877548708910063901688579561777681) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18911424301661112556965296155772695473222045369214706123026812381220877548708910063901688579561777681 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (18911424301661112556965296155772695473222045369214706123026812381220877548708910063901688579561777681 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082F04AtanP5 * (q11EdgeS000G006082F04AtanDown ^ 2)) = q11EdgeS000G006082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082F04AtanDown ^ 2) 5 q11EdgeS000G006082F04AtanP5 q11EdgeS000G006082F04AtanP6 q11EdgeS000G006082F04AtanP5_exact hBridge19
def q11EdgeS000G006082F04AtanSeries : QI := ⟨((464898298873503396809365505973426394523680550344306607904429150978211736269062620857427150259308580636455913820696777201012471103103255126836436979 : Rat) / (45045 * 2 ^ 481)), ((464898299129288165058549977729631822160475929106158319648320563262405330515691314748402995058335874799754340814715125262867287384224098263113998349 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS000G006082F04AtanShifted : QI := ⟨((464898298873503396809365505973426394523680550344306607904429150978211736269062620857427150259308580636455913820696777201012471103103255126836436979 : Rat) / (45045 * 2 ^ 481)), ((464898299129288165058549977729631822160475929106158319648320563262405330515691314748402995058335874799754340814715125262867287384224098263113998349 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS000G006082F04AtanPositive : QI := ⟨((8417191172526184275420654347833263140656252527529434011586492290926051339772006240602759090234966741836242532595550640708405771519363802146139867830051987018481639 : Rat) / (859165191650390625 * 2 ^ 481)), ((8417191172531062982727618766363651860754035346341273753754315080035236174236101088212359625523784924166307121354381060372231738495620333983975792017039585592475673 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS000G006082F04AtanValue : QI := ⟨((1725291289105 : Rat) / 1099511627776), ((1725291289107 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_b26af4dc74a1fe23 : q11EdgeS000G006082F04AtanSeries.lo = N3.frac (464898298873503396809365505973426394523680550344306607904429150978211736269062620857427150259308580636455913820696777201012471103103255126836436979) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G006082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_34eb2248b752a107 : q11EdgeS000G006082F04AtanSeries.hi = N3.frac (464898299129288165058549977729631822160475929106158319648320563262405330515691314748402995058335874799754340814715125262867287384224098263113998349) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G006082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082F04AtanSeries_exact : atser q11EdgeS000G006082F04AtanRatio = q11EdgeS000G006082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G006082F04AtanRatio q11EdgeS000G006082F04AtanDown q11EdgeS000G006082F04AtanUp q11EdgeS000G006082F04AtanH0 q11EdgeS000G006082F04AtanP6 q11EdgeS000G006082F04AtanSeries
    q11EdgeS000G006082F04AtanDown_exact q11EdgeS000G006082F04AtanUp_exact q11EdgeS000G006082F04AtanH0_exact q11EdgeS000G006082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082F04AtanDown = N3.frac (227192341) (137438953472) := rfl
  have hBridge5 : q11EdgeS000G006082F04AtanUp = N3.frac (1817538729) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G006082F04AtanH0 = N3.frac (8332997260397179985993367297904844458684601067370858378518249365625196460467288886587900600339423498226682600585277) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_d08f6afb016e30d2
  have hBridge7 : q11EdgeS000G006082F04AtanP6 = N3.frac (18911424301661112556965296155772695473222045369214706123026812381220877548708910063901688579561777681) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_8c940effba2344b7
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (227192341 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 227192341 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G006082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (227192341 : Int) * (8332997260397179985993367297904844458684601067370858378518249365625196460467288886587900600339423498226682600585277 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (1893193155136221910816180326883846007809432297147084030195025184598153312438477316067188639666419019152529368690937051763457 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G006082F04AtanDown * q11EdgeS000G006082F04AtanH0) = N3.frac (1893193155136221910816180326883846007809432297147084030195025184598153312438477316067188639666419019152529368690937051763457) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (227192341 : Int) * (18911424301661112556965296155772695473222045369214706123026812381220877548708910063901688579561777681 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (4296530758738678350481441489388299348441419300240098415717495510657355608365518804976284222243605025467941221 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G006082F04AtanDown * q11EdgeS000G006082F04AtanP6) = N3.frac (4296530758738678350481441489388299348441419300240098415717495510657355608365518804976284222243605025467941221) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (4296530758738678350481441489388299348441419300240098415717495510657355608365518804976284222243605025467941221 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (4296530758738678350481441489388299348441419300240098415717495510657355608365518804976284222243605025467941221 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G006082F04AtanDown * q11EdgeS000G006082F04AtanP6) / (13 : Rat)) = N3.frac (4296530758738678350481441489388299348441419300240098415717495510657355608365518804976284222243605025467941221) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((1893193155136221910816180326883846007809432297147084030195025184598153312438477316067188639666419019152529368690937051763457 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (4296530758738678350481441489388299348441419300240098415717495510657355608365518804976284222243605025467941221 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (464898298873503396809365505973426394523680550344306607904429150978211736269062620857427150259308580636455913820696777201012471103103255126836436979 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G006082F04AtanDown * q11EdgeS000G006082F04AtanH0) - ((q11EdgeS000G006082F04AtanDown * q11EdgeS000G006082F04AtanP6) / (13 : Rat))) = N3.frac (464898298873503396809365505973426394523680550344306607904429150978211736269062620857427150259308580636455913820696777201012471103103255126836436979) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((1893193155136221910816180326883846007809432297147084030195025184598153312438477316067188639666419019152529368690937051763457 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (4296530758738678350481441489388299348441419300240098415717495510657355608365518804976284222243605025467941221 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (464898298873503396809365505973426424298638708403347576740818672439126220968098371521309171181552469491930279793742095686662131251286081619669098509 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G006082F04AtanDown * q11EdgeS000G006082F04AtanH0) + ((q11EdgeS000G006082F04AtanDown * q11EdgeS000G006082F04AtanP6) / (13 : Rat))) = N3.frac (464898298873503396809365505973426424298638708403347576740818672439126220968098371521309171181552469491930279793742095686662131251286081619669098509) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1817538729 : Int) * 137438953472 - (227192341 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS000G006082F04AtanUp - q11EdgeS000G006082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((464898298873503396809365505973426424298638708403347576740818672439126220968098371521309171181552469491930279793742095686662131251286081619669098509 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (464898299129288165058549977729631822160475929106158319648320563262405330515691314748402995058335874799754340814715125262867287384224098263113998349 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G006082F04AtanDown * q11EdgeS000G006082F04AtanH0) + ((q11EdgeS000G006082F04AtanDown * q11EdgeS000G006082F04AtanP6) / (13 : Rat))) + (q11EdgeS000G006082F04AtanUp - q11EdgeS000G006082F04AtanDown)) = N3.frac (464898299129288165058549977729631822160475929106158319648320563262405330515691314748402995058335874799754340814715125262867287384224098263113998349) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G006082F04AtanSeries.lo = N3.frac (464898298873503396809365505973426394523680550344306607904429150978211736269062620857427150259308580636455913820696777201012471103103255126836436979) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b26af4dc74a1fe23
  have hBridge52 : q11EdgeS000G006082F04AtanSeries.hi = N3.frac (464898299129288165058549977729631822160475929106158319648320563262405330515691314748402995058335874799754340814715125262867287384224098263113998349) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_34eb2248b752a107
  have hInt53 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (464898298873503396809365505973426394523680550344306607904429150978211736269062620857427150259308580636455913820696777201012471103103255126836436979 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (464898298873503396809365505973426394523680550344306607904429150978211736269062620857427150259308580636455913820696777201012471103103255126836436979 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G006082F04AtanDown * q11EdgeS000G006082F04AtanH0) - ((q11EdgeS000G006082F04AtanDown * q11EdgeS000G006082F04AtanP6) / (13 : Rat))) = q11EdgeS000G006082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (464898299129288165058549977729631822160475929106158319648320563262405330515691314748402995058335874799754340814715125262867287384224098263113998349 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (464898299129288165058549977729631822160475929106158319648320563262405330515691314748402995058335874799754340814715125262867287384224098263113998349 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G006082F04AtanDown * q11EdgeS000G006082F04AtanH0) + ((q11EdgeS000G006082F04AtanDown * q11EdgeS000G006082F04AtanP6) / (13 : Rat))) + (q11EdgeS000G006082F04AtanUp - q11EdgeS000G006082F04AtanDown)) = q11EdgeS000G006082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_51d5a633184800d4 : q11EdgeS000G006082F04AtanShifted.lo = N3.frac (464898298873503396809365505973426394523680550344306607904429150978211736269062620857427150259308580636455913820696777201012471103103255126836436979) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G006082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_940f8781384172de : q11EdgeS000G006082F04AtanShifted.hi = N3.frac (464898299129288165058549977729631822160475929106158319648320563262405330515691314748402995058335874799754340814715125262867287384224098263113998349) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G006082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082F04AtanShifted_exact : atanS q11EdgeS000G006082F04AtanReduced = q11EdgeS000G006082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G006082F04AtanReduced q11EdgeS000G006082F04AtanRatio q11EdgeS000G006082F04AtanIndex q11EdgeS000G006082F04AtanSeries q11EdgeS000G006082F04AtanShifted
    q11EdgeS000G006082F04AtanIndex_exact q11EdgeS000G006082F04AtanRatio_exact q11EdgeS000G006082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082F04AtanSeries.lo = N3.frac (464898298873503396809365505973426394523680550344306607904429150978211736269062620857427150259308580636455913820696777201012471103103255126836436979) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b26af4dc74a1fe23
  have hBridge5 : q11EdgeS000G006082F04AtanSeries.hi = N3.frac (464898299129288165058549977729631822160475929106158319648320563262405330515691314748402995058335874799754340814715125262867287384224098263113998349) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_34eb2248b752a107
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (464898298873503396809365505973426394523680550344306607904429150978211736269062620857427150259308580636455913820696777201012471103103255126836436979 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (464898298873503396809365505973426394523680550344306607904429150978211736269062620857427150259308580636455913820696777201012471103103255126836436979 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G006082F04AtanSeries.lo) = N3.frac (464898298873503396809365505973426394523680550344306607904429150978211736269062620857427150259308580636455913820696777201012471103103255126836436979) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (464898299129288165058549977729631822160475929106158319648320563262405330515691314748402995058335874799754340814715125262867287384224098263113998349 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (464898299129288165058549977729631822160475929106158319648320563262405330515691314748402995058335874799754340814715125262867287384224098263113998349 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G006082F04AtanSeries.hi) = N3.frac (464898299129288165058549977729631822160475929106158319648320563262405330515691314748402995058335874799754340814715125262867287384224098263113998349) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G006082F04AtanShifted.lo = N3.frac (464898298873503396809365505973426394523680550344306607904429150978211736269062620857427150259308580636455913820696777201012471103103255126836436979) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_51d5a633184800d4
  have hBridge17 : q11EdgeS000G006082F04AtanShifted.hi = N3.frac (464898299129288165058549977729631822160475929106158319648320563262405330515691314748402995058335874799754340814715125262867287384224098263113998349) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_940f8781384172de
  have hInt18 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (464898298873503396809365505973426394523680550344306607904429150978211736269062620857427150259308580636455913820696777201012471103103255126836436979 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (464898298873503396809365505973426394523680550344306607904429150978211736269062620857427150259308580636455913820696777201012471103103255126836436979 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G006082F04AtanSeries.lo) = q11EdgeS000G006082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (464898299129288165058549977729631822160475929106158319648320563262405330515691314748402995058335874799754340814715125262867287384224098263113998349 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (464898299129288165058549977729631822160475929106158319648320563262405330515691314748402995058335874799754340814715125262867287384224098263113998349 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G006082F04AtanSeries.hi) = q11EdgeS000G006082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G006082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_587cc3d3cf8a1f63 : q11EdgeS000G006082F04AtanPositive.lo = N3.frac (8417191172526184275420654347833263140656252527529434011586492290926051339772006240602759090234966741836242532595550640708405771519363802146139867830051987018481639) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G006082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bb8e6b87f84c505a : q11EdgeS000G006082F04AtanPositive.hi = N3.frac (8417191172531062982727618766363651860754035346341273753754315080035236174236101088212359625523784924166307121354381060372231738495620333983975792017039585592475673) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G006082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082F04AtanPositive_exact : atanP q11EdgeS000G006082F04AtanMagnitude = q11EdgeS000G006082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G006082F04AtanMagnitude q11EdgeS000G006082F04AtanReduced q11EdgeS000G006082F04AtanShifted q11EdgeS000G006082F04AtanPositive
    q11EdgeS000G006082F04AtanReduced_exact q11EdgeS000G006082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082F04AtanMagnitude = N3.frac (34532540571413691982309) (57083734550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (57083734550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57083734549999999999 rfl
  have hInt7 : (1 : Int) * 57083734550000000000 < (34532540571413691982309 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34475456836863691982308 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G006082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G006082F04AtanShifted.lo = N3.frac (464898298873503396809365505973426394523680550344306607904429150978211736269062620857427150259308580636455913820696777201012471103103255126836436979) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_51d5a633184800d4
  have hBridge24 : q11EdgeS000G006082F04AtanShifted.hi = N3.frac (464898299129288165058549977729631822160475929106158319648320563262405330515691314748402995058335874799754340814715125262867287384224098263113998349) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_940f8781384172de
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (464898299129288165058549977729631822160475929106158319648320563262405330515691314748402995058335874799754340814715125262867287384224098263113998349 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8417191172526184275420654347833263140656252527529434011586492290926051339772006240602759090234966741836242532595550640708405771519363802146139867830051987018481639 : Int) * 100000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G006082F04AtanShifted.hi) = N3.frac (8417191172526184275420654347833263140656252527529434011586492290926051339772006240602759090234966741836242532595550640708405771519363802146139867830051987018481639) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (464898298873503396809365505973426394523680550344306607904429150978211736269062620857427150259308580636455913820696777201012471103103255126836436979 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8417191172531062982727618766363651860754035346341273753754315080035236174236101088212359625523784924166307121354381060372231738495620333983975792017039585592475673 : Int) * 200000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G006082F04AtanShifted.lo) = N3.frac (8417191172531062982727618766363651860754035346341273753754315080035236174236101088212359625523784924166307121354381060372231738495620333983975792017039585592475673) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G006082F04AtanPositive.lo = N3.frac (8417191172526184275420654347833263140656252527529434011586492290926051339772006240602759090234966741836242532595550640708405771519363802146139867830051987018481639) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_587cc3d3cf8a1f63
  have hBridge46 : q11EdgeS000G006082F04AtanPositive.hi = N3.frac (8417191172531062982727618766363651860754035346341273753754315080035236174236101088212359625523784924166307121354381060372231738495620333983975792017039585592475673) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_bb8e6b87f84c505a
  have hInt47 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (8417191172526184275420654347833263140656252527529434011586492290926051339772006240602759090234966741836242532595550640708405771519363802146139867830051987018481639 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8417191172526184275420654347833263140656252527529434011586492290926051339772006240602759090234966741836242532595550640708405771519363802146139867830051987018481639 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G006082F04AtanShifted.hi) = q11EdgeS000G006082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (8417191172531062982727618766363651860754035346341273753754315080035236174236101088212359625523784924166307121354381060372231738495620333983975792017039585592475673 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8417191172531062982727618766363651860754035346341273753754315080035236174236101088212359625523784924166307121354381060372231738495620333983975792017039585592475673 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G006082F04AtanShifted.lo) = q11EdgeS000G006082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G006082F04AtanValue_exact : atanI q11EdgeS000G006082F04AtanArgument = q11EdgeS000G006082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G006082F04AtanArgument q11EdgeS000G006082F04AtanMagnitude q11EdgeS000G006082F04AtanPositive q11EdgeS000G006082F04AtanValue
    q11EdgeS000G006082F04AtanMagnitude_exact q11EdgeS000G006082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082F04AtanArgument = N3.frac (34532540571413691982309) (57083734550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (57083734550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57083734549999999999 rfl
  have hInt7 : (0 : Int) * 57083734550000000000 ≤ (34532540571413691982309 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34532540571413691982309 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G006082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G006082F04AtanPositive.lo = N3.frac (8417191172526184275420654347833263140656252527529434011586492290926051339772006240602759090234966741836242532595550640708405771519363802146139867830051987018481639) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_587cc3d3cf8a1f63
  have hBridge10 : q11EdgeS000G006082F04AtanPositive.hi = N3.frac (8417191172531062982727618766363651860754035346341273753754315080035236174236101088212359625523784924166307121354381060372231738495620333983975792017039585592475673) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_bb8e6b87f84c505a
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1725291289105 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) ≤ (8417191172526184275420654347833263140656252527529434011586492290926051339772006240602759090234966741836242532595550640708405771519363802146139867830051987018481639 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1712513308946931624906060911152553789667764610179056122894601160014506295913941894767328267563210720722441166461327701514377326091664816356293177393967892858404864 rfl
  have hInt13 : (8417191172526184275420654347833263140656252527529434011586492290926051339772006240602759090234966741836242532595550640708405771519363802146139867830051987018481639 : Int) * 1099511627776 < ((1725291289105 : Int)+1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3651682074086205508218635714214922721045644940920477930543613151445030064831920774541112452517927731460115142756650254430654948706672769536263622606032107141595135 rfl
  have hBridge14 : (rdn q11EdgeS000G006082F04AtanPositive.lo) = N3.frac (1725291289105) 1099511627776 := root129_rdn_cert (1725291289105 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1725291289107 : Int)-1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) < (8417191172531062982727618766363651860754035346341273753754315080035236174236101088212359625523784924166307121354381060372231738495620333983975792017039585592475673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1712513338436907611442403642527510279285944231270503892804569182625000456854626345988297492516948757977551075761837399610385115264673098507800283411404597911093247 rfl
  have hInt17 : (8417191172531062982727618766363651860754035346341273753754315080035236174236101088212359625523784924166307121354381060372231738495620333983975792017039585592475673 : Int) * 1099511627776 ≤ (1725291289107 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3651682044596229521682292982839966231427465319829030160633645128834535903891236323320143227564189694205005233456140556334647159533664487384756516588595402088906752 rfl
  have hBridge18 : (rup q11EdgeS000G006082F04AtanPositive.hi) = N3.frac (1725291289107) 1099511627776 := root129_rup_cert (1725291289107 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G006082F04AtanValue.lo = N3.frac (1725291289105) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G006082F04AtanValue.hi = N3.frac (1725291289107) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1725291289105 : Int) * 1099511627776 = (1725291289105 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G006082F04AtanPositive.lo) = q11EdgeS000G006082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1725291289107 : Int) * 1099511627776 = (1725291289107 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G006082F04AtanPositive.hi) = q11EdgeS000G006082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G006082F04 : EV := ⟨⟨((1775068931497 : Rat) / 274877906944), ((7100275726207 : Rat) / 1099511627776)⟩, ⟨((4249482003211 : Rat) / 2199023255552), ((2124741001637 : Rat) / 1099511627776)⟩, ⟨((1725291289105 : Rat) / 1099511627776), ((1725291289107 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G006082F04AtU_exact : edge q11EdgeS000G006082F04U q11EdgeS000G006082Y = q11EdgeS000G006082F04 := by
  refine q11Edge082_exact q11EdgeS000G006082F04U q11EdgeS000G006082Y q11EdgeS000G006082F04LogArgument q11EdgeS000G006082F04AtanArgument q11EdgeS000G006082F04LogValue q11EdgeS000G006082F04AtanValue q11EdgeS000G006082F04
    q11EdgeS000G006082F04LogArgument_exact q11EdgeS000G006082F04AtanArgument_exact q11EdgeS000G006082F04LogValue_exact q11EdgeS000G006082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082F04U = N3.frac (34532540571413691982309) (5000124275004297205000) := rfl
  have hBridge5 : q11EdgeS000G006082Y = N3.frac (11416746910000000) (1000024855000859441) := rfl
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
  have hInt17 : 0 < (5000124275004297205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5000124275004297204999 rfl
  have hInt18 : (0 : Int) * 5000124275004297205000 ≤ (34532540571413691982309 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34532540571413691982309 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G006082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000024855000859441 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000024855000859440 rfl
  have hInt22 : (0 : Int) * 1000024855000859441 ≤ (11416746910000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11416746910000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G006082F04LogValue.lo = N3.frac (4249482003211) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G006082F04LogValue.hi = N3.frac (2124741001637) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4249482003211 : Int) * (2199023255552 : Int) = (4249482003211 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082F04LogValue.lo) = N3.frac (4249482003211) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2124741001637 : Int) * (1099511627776 : Int) = (2124741001637 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082F04LogValue.hi) = N3.frac (2124741001637) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G006082F04AtanValue.lo = N3.frac (1725291289105) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G006082F04AtanValue.hi = N3.frac (1725291289107) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4249482003211 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2050458747659 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082F04LogValue.lo) - (1 : Rat)) = N3.frac (2050458747659) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (10995389561384533378528874332160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34532540571413691982309 : Int) * (2050458747659 : Int) * (10995389561384533378528874332160000 : Int) = (70807549893544527117250881323164631 : Int) * 5000124275004297205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G006082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082F04LogValue.lo) - (1 : Rat))) = N3.frac (70807549893544527117250881323164631) (10995389561384533378528874332160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000024855000859441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8590148094831666701975683072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (11416746910000000 : Int) * (1725291289105 : Int) * (8590148094831666701975683072 : Int) = (153884484326089261058984375 : Int) * 1000024855000859441 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G006082Y * q11EdgeS000G006082F04AtanValue.lo) = N3.frac (153884484326089261058984375) (8590148094831666701975683072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10995389561384533378528874332160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8590148094831666701975683072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (10995389561384533378528874332160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((70807549893544527117250881323164631 : Int) * 8590148094831666701975683072 + (153884484326089261058984375 : Int) * 10995389561384533378528874332160000) * (10995389561384533378528874332160000 : Int) = (71004522033481921371406381323164631 : Int) * 10995389561384533378528874332160000 * 8590148094831666701975683072 := rfl
  have hBridge57 : ((q11EdgeS000G006082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082F04AtanValue.lo)) = N3.frac (71004522033481921371406381323164631) (10995389561384533378528874332160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2124741001637 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1025229373861 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082F04LogValue.hi) - (1 : Rat)) = N3.frac (1025229373861) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5497694780692266689264437166080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (34532540571413691982309 : Int) * (1025229373861 : Int) * (5497694780692266689264437166080000 : Int) = (35403774947860038586624971959025049 : Int) * 5000124275004297205000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G006082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082F04LogValue.hi) - (1 : Rat))) = N3.frac (35403774947860038586624971959025049) (5497694780692266689264437166080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000024855000859441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8590148094831666701975683072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (11416746910000000 : Int) * (1725291289107 : Int) * (8590148094831666701975683072 : Int) = (153884484326267647729453125 : Int) * 1000024855000859441 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G006082Y * q11EdgeS000G006082F04AtanValue.hi) = N3.frac (153884484326267647729453125) (8590148094831666701975683072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5497694780692266689264437166080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8590148094831666701975683072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5497694780692266689264437166080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((35403774947860038586624971959025049 : Int) * 8590148094831666701975683072 + (153884484326267647729453125 : Int) * 5497694780692266689264437166080000) * (5497694780692266689264437166080000 : Int) = (35502261017828849881171821959025049 : Int) * 5497694780692266689264437166080000 * 8590148094831666701975683072 := rfl
  have hBridge77 : ((q11EdgeS000G006082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082F04AtanValue.hi)) = N3.frac (35502261017828849881171821959025049) (5497694780692266689264437166080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10995389561384533378528874332160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7100275725988 : Int) * 10995389561384533378528874332160000 ≤ (71004522033481921371406381323164631 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10120315474350980828745470266310656 rfl
  have hInt80 : (71004522033481921371406381323164631 : Int) * 1099511627776 < ((7100275725988 : Int)+1) * 10995389561384533378528874332160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 875074087033552549783404065849343 rfl
  have hBridge81 : (rdn ((q11EdgeS000G006082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082F04AtanValue.lo))) = N3.frac (7100275725988) 1099511627776 := root129_rdn_cert (7100275725988 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5497694780692266689264437166080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7100275726207 : Int)-1) * 5497694780692266689264437166080000 < (35502261017828849881171821959025049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2709515695899193152764169655681023 rfl
  have hInt84 : (35502261017828849881171821959025049 : Int) * 1099511627776 ≤ (7100275726207 : Int) * 5497694780692266689264437166080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2788179084793073536500267510398976 rfl
  have hBridge85 : (rup ((q11EdgeS000G006082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082F04AtanValue.hi))) = N3.frac (7100275726207) 1099511627776 := root129_rup_cert (7100275726207 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G006082F04.g.lo = N3.frac (1775068931497) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7100275725988 : Int) * 274877906944 = (1775068931497 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G006082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082F04AtanValue.lo))) = q11EdgeS000G006082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G006082F04.g.hi = N3.frac (7100275726207) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7100275726207 : Int) * 1099511627776 = (7100275726207 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G006082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082F04AtanValue.hi))) = q11EdgeS000G006082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G006082F04.l.lo = N3.frac (4249482003211) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4249482003211 : Int) * 2199023255552 = (4249482003211 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082F04LogValue.lo) = q11EdgeS000G006082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G006082F04.l.hi = N3.frac (2124741001637) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2124741001637 : Int) * 1099511627776 = (2124741001637 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082F04LogValue.hi) = q11EdgeS000G006082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G006082F04.a.lo = N3.frac (1725291289105) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1725291289105 : Int) * 1099511627776 = (1725291289105 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G006082F04AtanValue.lo = q11EdgeS000G006082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G006082F04.a.hi = N3.frac (1725291289107) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1725291289107 : Int) * 1099511627776 = (1725291289107 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G006082F04AtanValue.hi = q11EdgeS000G006082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G006082F04_exact : edge (q11EdgeS000G006082X + frequencyEdge 4) q11EdgeS000G006082Y = q11EdgeS000G006082F04 := by
  rw [q11EdgeS000G006082F04U_exact]
  exact q11EdgeS000G006082F04AtU_exact

end Li2Lean.P0.Q11Data
end
