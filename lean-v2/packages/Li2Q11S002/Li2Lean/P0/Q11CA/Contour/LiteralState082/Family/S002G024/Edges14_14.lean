/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G024.Coordinates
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
def q11EdgeS002G024082E0U : Rat := ((120271547618461949201 : Rat) / 50322585762570245000)
def q11EdgeS002G024082E0LogArgument : Rat := ((14549828766414691254799550503500304538401 : Rat) / 2532362637831237526480028559360025000000)
def q11EdgeS002G024082E0AtanArgument : Rat := ((120271547618461949201 : Rat) / 9196934265000000000)
theorem q11EdgeS002G024082E0U_exact : q11EdgeS002G024082X = q11EdgeS002G024082E0U := by
  have hBridge1 : q11EdgeS002G024082X = N3.frac (120271547618461949201) (50322585762570245000) := rfl
  have hBridge2 : q11EdgeS002G024082E0U = N3.frac (120271547618461949201) (50322585762570245000) := rfl
  have hInt3 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (120271547618461949201 : Int) * 50322585762570245000 = (120271547618461949201 : Int) * 50322585762570245000 := rfl
  have hBridge6 : q11EdgeS002G024082X = q11EdgeS002G024082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS002G024082E0LogArgument_exact : q11EdgeS002G024082E0U ^ 2 + q11EdgeS002G024082Y ^ 2 = q11EdgeS002G024082E0LogArgument := by
  have hBridge1 : q11EdgeS002G024082E0U = N3.frac (120271547618461949201) (50322585762570245000) := rfl
  have hInt2 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (120271547618461949201 : Int) * (120271547618461949201 : Int) * (2532362637831237526480028559360025000000 : Int) = (14465245166539960164574550503500304538401 : Int) * 50322585762570245000 * 50322585762570245000 := rfl
  have hBridge6 : (q11EdgeS002G024082E0U * q11EdgeS002G024082E0U) = N3.frac (14465245166539960164574550503500304538401) (2532362637831237526480028559360025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082E0U ^ 2) = (q11EdgeS002G024082E0U * q11EdgeS002G024082E0U) := pow_two q11EdgeS002G024082E0U
  have hBridge8 : (q11EdgeS002G024082E0U ^ 2) = N3.frac (14465245166539960164574550503500304538401) (2532362637831237526480028559360025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082Y = N3.frac (1839386853000000) (10064517152514049) := rfl
  have hInt10 : (10064517152514049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10064517152514049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101294505513249501059201142374401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1839386853000000 : Int) * (1839386853000000 : Int) * (101294505513249501059201142374401 : Int) = (3383343994989243609000000000000 : Int) * 10064517152514049 * 10064517152514049 := rfl
  have hBridge14 : (q11EdgeS002G024082Y * q11EdgeS002G024082Y) = N3.frac (3383343994989243609000000000000) (101294505513249501059201142374401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G024082Y ^ 2) = (q11EdgeS002G024082Y * q11EdgeS002G024082Y) := pow_two q11EdgeS002G024082Y
  have hBridge16 : (q11EdgeS002G024082Y ^ 2) = N3.frac (3383343994989243609000000000000) (101294505513249501059201142374401) := hBridge15.trans hBridge14
  have hInt17 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (101294505513249501059201142374401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((14465245166539960164574550503500304538401 : Int) * 101294505513249501059201142374401 + (3383343994989243609000000000000 : Int) * 2532362637831237526480028559360025000000) * (2532362637831237526480028559360025000000 : Int) = (14549828766414691254799550503500304538401 : Int) * 2532362637831237526480028559360025000000 * 101294505513249501059201142374401 := rfl
  have hBridge21 : ((q11EdgeS002G024082E0U ^ 2) + (q11EdgeS002G024082Y ^ 2)) = N3.frac (14549828766414691254799550503500304538401) (2532362637831237526480028559360025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G024082E0LogArgument = N3.frac (14549828766414691254799550503500304538401) (2532362637831237526480028559360025000000) := rfl
  have hInt23 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14549828766414691254799550503500304538401 : Int) * 2532362637831237526480028559360025000000 = (14549828766414691254799550503500304538401 : Int) * 2532362637831237526480028559360025000000 := rfl
  have hBridge26 : ((q11EdgeS002G024082E0U ^ 2) + (q11EdgeS002G024082Y ^ 2)) = q11EdgeS002G024082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G024082E0AtanArgument_exact : q11EdgeS002G024082E0U / q11EdgeS002G024082Y = q11EdgeS002G024082E0AtanArgument := by
  have hBridge1 : q11EdgeS002G024082E0U = N3.frac (120271547618461949201) (50322585762570245000) := rfl
  have hBridge2 : q11EdgeS002G024082Y = N3.frac (1839386853000000) (10064517152514049) := rfl
  have hInt3 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10064517152514049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9196934265000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1839386853000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (120271547618461949201 : Int) * 10064517152514049 * (9196934265000000000 : Int) = (120271547618461949201 : Int) * 50322585762570245000 * (1839386853000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G024082E0U / q11EdgeS002G024082Y) = N3.frac (120271547618461949201) (9196934265000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G024082E0AtanArgument = N3.frac (120271547618461949201) (9196934265000000000) := rfl
  have hInt10 : (9196934265000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9196934265000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (120271547618461949201 : Int) * 9196934265000000000 = (120271547618461949201 : Int) * 9196934265000000000 := rfl
  have hBridge13 : (q11EdgeS002G024082E0U / q11EdgeS002G024082Y) = q11EdgeS002G024082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G024082E0LogK : Int := 3
def q11EdgeS002G024082E0LogDown : Rat := ((394831531823 : Rat) / 549755813888)
def q11EdgeS002G024082E0LogUp : Rat := ((789663063647 : Rat) / 1099511627776)
def q11EdgeS002G024082E0LogY : Rat := ((-154924282065 : Rat) / 944587345711)
theorem q11EdgeS002G024082E0LogK_exact : logRed q11EdgeS002G024082E0LogArgument = q11EdgeS002G024082E0LogK := by
  have hBridge1 : q11EdgeS002G024082E0LogArgument = N3.frac (14549828766414691254799550503500304538401) (2532362637831237526480028559360025000000) := rfl
  have hInt2 : (2532362637831237526480028559360025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (223546382637122545596692529154816021601 : Int) * 14549828766414691254799550503500304538401 + (-1284398032150365927252111018628431737902 : Int) * 2532362637831237526480028559360025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G024082E0LogArgument.num = (14549828766414691254799550503500304538401 : Int) ∧ q11EdgeS002G024082E0LogArgument.den = (2532362637831237526480028559360025000000 : Nat) := N3.canonical hInt2 (223546382637122545596692529154816021601) (-1284398032150365927252111018628431737902) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 14549828766414691254799550503500304538401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (14549828766414691254799550503500304538401 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 14549828766414691254799550503500304538401 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 2532362637831237526480028559360025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2532362637831237526480028559360025000000 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2532362637831237526480028559360025000000 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (20258901102649900211840228474880200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14549828766414691254799550503500304538401 : Int) * 1 * (20258901102649900211840228474880200000000 : Int) = (14549828766414691254799550503500304538401 : Int) * 2532362637831237526480028559360025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS002G024082E0LogArgument / pow2z (3 : Int)) = N3.frac (14549828766414691254799550503500304538401) (20258901102649900211840228474880200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (20258901102649900211840228474880200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20258901102649900211840228474880199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (14549828766414691254799550503500304538401 : Int) * 3 ≤ (4 : Int) * 20258901102649900211840228474880200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37386118111355527082962262389019886384797 rfl
  have hBridge42 : (q11EdgeS002G024082E0LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (20258901102649900211840228474880200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20258901102649900211840228474880199999999 rfl
  have hInt45 : (2 : Int) * 20258901102649900211840228474880200000000 ≤ (14549828766414691254799550503500304538401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3131684093944273340718194560740513615203 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G024082E0LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (133 : Int) - 130 = 3 := rfl
  have he : (Nat.log2 q11EdgeS002G024082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G024082E0LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 14549828766414691254799550503500304538401 : Int) - (Nat.log2 2532362637831237526480028559360025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G024082E0LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS002G024082E0LogDown_exact : rdn (q11EdgeS002G024082E0LogArgument / pow2z q11EdgeS002G024082E0LogK) = q11EdgeS002G024082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G024082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G024082E0LogK]
  have hBridge8 : pow2z q11EdgeS002G024082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082E0LogArgument = N3.frac (14549828766414691254799550503500304538401) (2532362637831237526480028559360025000000) := rfl
  have hInt10 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20258901102649900211840228474880200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14549828766414691254799550503500304538401 : Int) * 1 * (20258901102649900211840228474880200000000 : Int) = (14549828766414691254799550503500304538401 : Int) * 2532362637831237526480028559360025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082E0LogArgument / pow2z q11EdgeS002G024082E0LogK) = N3.frac (14549828766414691254799550503500304538401) (20258901102649900211840228474880200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (20258901102649900211840228474880200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (789663063646 : Int) * 20258901102649900211840228474880200000000 ≤ (14549828766414691254799550503500304538401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2839530767186525754235343903794610226176 rfl
  have hInt18 : (14549828766414691254799550503500304538401 : Int) * 1099511627776 < ((789663063646 : Int)+1) * 20258901102649900211840228474880200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17419370335463374457604884571085589773823 rfl
  have hBridge19 : (rdn (q11EdgeS002G024082E0LogArgument / pow2z q11EdgeS002G024082E0LogK)) = N3.frac (789663063646) 1099511627776 := root129_rdn_cert (789663063646 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G024082E0LogDown = N3.frac (394831531823) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (789663063646 : Int) * 549755813888 = (394831531823 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G024082E0LogArgument / pow2z q11EdgeS002G024082E0LogK)) = q11EdgeS002G024082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G024082E0LogUp_exact : rup (q11EdgeS002G024082E0LogArgument / pow2z q11EdgeS002G024082E0LogK) = q11EdgeS002G024082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G024082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G024082E0LogK]
  have hBridge8 : pow2z q11EdgeS002G024082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082E0LogArgument = N3.frac (14549828766414691254799550503500304538401) (2532362637831237526480028559360025000000) := rfl
  have hInt10 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20258901102649900211840228474880200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14549828766414691254799550503500304538401 : Int) * 1 * (20258901102649900211840228474880200000000 : Int) = (14549828766414691254799550503500304538401 : Int) * 2532362637831237526480028559360025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082E0LogArgument / pow2z q11EdgeS002G024082E0LogK) = N3.frac (14549828766414691254799550503500304538401) (20258901102649900211840228474880200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (20258901102649900211840228474880200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((789663063647 : Int)-1) * 20258901102649900211840228474880200000000 < (14549828766414691254799550503500304538401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2839530767186525754235343903794610226175 rfl
  have hInt18 : (14549828766414691254799550503500304538401 : Int) * 1099511627776 ≤ (789663063647 : Int) * 20258901102649900211840228474880200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17419370335463374457604884571085589773824 rfl
  have hBridge19 : (rup (q11EdgeS002G024082E0LogArgument / pow2z q11EdgeS002G024082E0LogK)) = N3.frac (789663063647) 1099511627776 := root129_rup_cert (789663063647 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G024082E0LogUp = N3.frac (789663063647) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (789663063647 : Int) * 1099511627776 = (789663063647 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G024082E0LogArgument / pow2z q11EdgeS002G024082E0LogK)) = q11EdgeS002G024082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G024082E0LogY_exact : logCoordinate q11EdgeS002G024082E0LogDown = q11EdgeS002G024082E0LogY := by
  have hBridge1 : q11EdgeS002G024082E0LogDown = N3.frac (394831531823) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((394831531823 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-154924282065 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G024082E0LogDown - (1 : Rat)) = N3.frac (-154924282065) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((394831531823 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (944587345711 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G024082E0LogDown + (1 : Rat)) = N3.frac (944587345711) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (944587345711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (944587345711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-154924282065 : Int) * 549755813888 * (944587345711 : Int) = (-154924282065 : Int) * 549755813888 * (944587345711 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G024082E0LogDown - (1 : Rat)) / (q11EdgeS002G024082E0LogDown + (1 : Rat))) = N3.frac (-154924282065) (944587345711) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G024082E0LogDown = ((q11EdgeS002G024082E0LogDown - (1 : Rat)) / (q11EdgeS002G024082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G024082E0LogDown = N3.frac (-154924282065) (944587345711) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G024082E0LogY = N3.frac (-154924282065) (944587345711) := rfl
  have hInt23 : (944587345711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (944587345711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-154924282065 : Int) * 944587345711 = (-154924282065 : Int) * 944587345711 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G024082E0LogDown = q11EdgeS002G024082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G024082E0LogH0 : Rat := ((6277030944022557777793564031600701709035976025318168737338753202306373109511498893670573234749524010407093824788031314436 : Rat) / 6220337042469090310562585186871083362176824196148680316916052068483497010482488161771578008093666893614615520769833877611)
def q11EdgeS002G024082E0LogH1 : Rat := ((7086285006543317087409695562949793052160721225245973826076000468304026230263619859304714294684651 : Rat) / 20914665615195686040296418321891026243352368915318217414358626852845503081984713828059850700083873)
def q11EdgeS002G024082E0LogH2 : Rat := ((7966838385519679977157136461951737954378183361001387569820384971496590496 : Rat) / 39067482714714646802905260953495414086644915331325964055078555687690816855)
def q11EdgeS002G024082E0LogH3 : Rat := ((8944369430773176547620822737678626264234853340151 : Rat) / 61299822638651722762728687075403125104424388130957)
def q11EdgeS002G024082E0LogH4 : Rat := ((10030711589011075657028756 : Rat) / 88332280114057870779456579)
def q11EdgeS002G024082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G024082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G024082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G024082E0LogP1 : Rat := ((24001533173355680664225 : Rat) / 892245253677352230095521)
def q11EdgeS002G024082E0LogP2 : Rat := ((576073594671693210451908532406753537194850625 : Rat) / 796101592709762633282190741239001624732784261441)
def q11EdgeS002G024082E0LogP3 : Rat := ((13826649492806898873535664223621398091442675676702615838549656390625 : Rat) / 710317867540266305507368380972643892484453006024108437365064648867105761)
def q11EdgeS002G024082E0LogP4 : Rat := ((331860786477966280072030393812839845809684495490345535478025627826587730848788016062890625 : Rat) / 633777745915020789099891464299728067980374815615703558010867480389257669151051934183631839396481)
def q11EdgeS002G024082E0LogP5 : Rat := ((7965167675586813969688960271386301663853086669866432435301970635957584771558914381601858634797672031873525390625 : Rat) / 565485185679008210051144107897371214743347654195334574265095642589408819134771651070143455281242444874055956433621261601)
def q11EdgeS002G024082E0LogP6 : Rat := ((191176236196937273864385613754947880488731270742608766114618010471827166769779749874358610457520871614906120690324201585254902587890625 : Rat) / 504551472946951308771816203178044696301535897559153015672785591442340345488930811804695036209422430117516630182286811075274337588346656759389121)
theorem q11EdgeS002G024082E0LogH6_exact : hsum (q11EdgeS002G024082E0LogY ^ 2) 6 0 = q11EdgeS002G024082E0LogH6 := by
  have hBridge1 : q11EdgeS002G024082E0LogY = N3.frac (-154924282065) (944587345711) := rfl
  have hInt2 : (944587345711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (944587345711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (892245253677352230095521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-154924282065 : Int) * (-154924282065 : Int) * (892245253677352230095521 : Int) = (24001533173355680664225 : Int) * 944587345711 * 944587345711 := rfl
  have hBridge6 : (q11EdgeS002G024082E0LogY * q11EdgeS002G024082E0LogY) = N3.frac (24001533173355680664225) (892245253677352230095521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082E0LogY ^ 2) = (q11EdgeS002G024082E0LogY * q11EdgeS002G024082E0LogY) := pow_two q11EdgeS002G024082E0LogY
  have hBridge8 : (q11EdgeS002G024082E0LogY ^ 2) = N3.frac (24001533173355680664225) (892245253677352230095521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G024082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G024082E0LogH5_exact : hsum (q11EdgeS002G024082E0LogY ^ 2) 5 1 = q11EdgeS002G024082E0LogH5 := by
  have hBridge1 : q11EdgeS002G024082E0LogY = N3.frac (-154924282065) (944587345711) := rfl
  have hInt2 : (944587345711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (944587345711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (892245253677352230095521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-154924282065 : Int) * (-154924282065 : Int) * (892245253677352230095521 : Int) = (24001533173355680664225 : Int) * 944587345711 * 944587345711 := rfl
  have hBridge6 : (q11EdgeS002G024082E0LogY * q11EdgeS002G024082E0LogY) = N3.frac (24001533173355680664225) (892245253677352230095521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082E0LogY ^ 2) = (q11EdgeS002G024082E0LogY * q11EdgeS002G024082E0LogY) := pow_two q11EdgeS002G024082E0LogY
  have hBridge8 : (q11EdgeS002G024082E0LogY ^ 2) = N3.frac (24001533173355680664225) (892245253677352230095521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (892245253677352230095521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24001533173355680664225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 892245253677352230095521 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G024082E0LogY ^ 2) * q11EdgeS002G024082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G024082E0LogY ^ 2) * q11EdgeS002G024082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G024082E0LogY ^ 2) * q11EdgeS002G024082E0LogH6)) = q11EdgeS002G024082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082E0LogY ^ 2) 5 0 q11EdgeS002G024082E0LogH6 q11EdgeS002G024082E0LogH5 q11EdgeS002G024082E0LogH6_exact hBridge32
theorem q11EdgeS002G024082E0LogH4_exact : hsum (q11EdgeS002G024082E0LogY ^ 2) 4 2 = q11EdgeS002G024082E0LogH4 := by
  have hBridge1 : q11EdgeS002G024082E0LogY = N3.frac (-154924282065) (944587345711) := rfl
  have hInt2 : (944587345711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (944587345711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (892245253677352230095521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-154924282065 : Int) * (-154924282065 : Int) * (892245253677352230095521 : Int) = (24001533173355680664225 : Int) * 944587345711 * 944587345711 := rfl
  have hBridge6 : (q11EdgeS002G024082E0LogY * q11EdgeS002G024082E0LogY) = N3.frac (24001533173355680664225) (892245253677352230095521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082E0LogY ^ 2) = (q11EdgeS002G024082E0LogY * q11EdgeS002G024082E0LogY) := pow_two q11EdgeS002G024082E0LogY
  have hBridge8 : (q11EdgeS002G024082E0LogY ^ 2) = N3.frac (24001533173355680664225) (892245253677352230095521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082E0LogH4 = N3.frac (10030711589011075657028756) (88332280114057870779456579) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (892245253677352230095521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9814697790450874531050731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24001533173355680664225 : Int) * (1 : Int) * (9814697790450874531050731 : Int) = (24001533173355680664225 : Int) * 892245253677352230095521 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G024082E0LogY ^ 2) * q11EdgeS002G024082E0LogH5) = N3.frac (24001533173355680664225) (9814697790450874531050731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9814697790450874531050731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (88332280114057870779456579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9814697790450874531050731 + (24001533173355680664225 : Int) * 9) * (88332280114057870779456579 : Int) = (10030711589011075657028756 : Int) * 9 * 9814697790450874531050731 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G024082E0LogY ^ 2) * q11EdgeS002G024082E0LogH5)) = N3.frac (10030711589011075657028756) (88332280114057870779456579) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (88332280114057870779456579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (88332280114057870779456579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10030711589011075657028756 : Int) * 88332280114057870779456579 = (10030711589011075657028756 : Int) * 88332280114057870779456579 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G024082E0LogY ^ 2) * q11EdgeS002G024082E0LogH5)) = q11EdgeS002G024082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082E0LogY ^ 2) 4 1 q11EdgeS002G024082E0LogH5 q11EdgeS002G024082E0LogH4 q11EdgeS002G024082E0LogH5_exact hBridge32
theorem q11EdgeS002G024082E0LogH3_exact : hsum (q11EdgeS002G024082E0LogY ^ 2) 3 3 = q11EdgeS002G024082E0LogH3 := by
  have hBridge1 : q11EdgeS002G024082E0LogY = N3.frac (-154924282065) (944587345711) := rfl
  have hInt2 : (944587345711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (944587345711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (892245253677352230095521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-154924282065 : Int) * (-154924282065 : Int) * (892245253677352230095521 : Int) = (24001533173355680664225 : Int) * 944587345711 * 944587345711 := rfl
  have hBridge6 : (q11EdgeS002G024082E0LogY * q11EdgeS002G024082E0LogY) = N3.frac (24001533173355680664225) (892245253677352230095521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082E0LogY ^ 2) = (q11EdgeS002G024082E0LogY * q11EdgeS002G024082E0LogY) := pow_two q11EdgeS002G024082E0LogY
  have hBridge8 : (q11EdgeS002G024082E0LogY ^ 2) = N3.frac (24001533173355680664225) (892245253677352230095521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082E0LogH3 = N3.frac (8944369430773176547620822737678626264234853340151) (61299822638651722762728687075403125104424388130957) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082E0LogH4 = N3.frac (10030711589011075657028756) (88332280114057870779456579) := rfl
  have hInt19 : (892245253677352230095521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (88332280114057870779456579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8757117519807388966104098153629017872060626875851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24001533173355680664225 : Int) * (10030711589011075657028756 : Int) * (8757117519807388966104098153629017872060626875851 : Int) = (26750272995112511645246369149944056024889494900 : Int) * 892245253677352230095521 * 88332280114057870779456579 := rfl
  have hBridge23 : ((q11EdgeS002G024082E0LogY ^ 2) * q11EdgeS002G024082E0LogH4) = N3.frac (26750272995112511645246369149944056024889494900) (8757117519807388966104098153629017872060626875851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8757117519807388966104098153629017872060626875851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (61299822638651722762728687075403125104424388130957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8757117519807388966104098153629017872060626875851 + (26750272995112511645246369149944056024889494900 : Int) * 7) * (61299822638651722762728687075403125104424388130957 : Int) = (8944369430773176547620822737678626264234853340151 : Int) * 7 * 8757117519807388966104098153629017872060626875851 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G024082E0LogY ^ 2) * q11EdgeS002G024082E0LogH4)) = N3.frac (8944369430773176547620822737678626264234853340151) (61299822638651722762728687075403125104424388130957) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (61299822638651722762728687075403125104424388130957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (61299822638651722762728687075403125104424388130957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8944369430773176547620822737678626264234853340151 : Int) * 61299822638651722762728687075403125104424388130957 = (8944369430773176547620822737678626264234853340151 : Int) * 61299822638651722762728687075403125104424388130957 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G024082E0LogY ^ 2) * q11EdgeS002G024082E0LogH4)) = q11EdgeS002G024082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082E0LogY ^ 2) 3 2 q11EdgeS002G024082E0LogH4 q11EdgeS002G024082E0LogH3 q11EdgeS002G024082E0LogH4_exact hBridge32
theorem q11EdgeS002G024082E0LogH2_exact : hsum (q11EdgeS002G024082E0LogY ^ 2) 2 4 = q11EdgeS002G024082E0LogH2 := by
  have hBridge1 : q11EdgeS002G024082E0LogY = N3.frac (-154924282065) (944587345711) := rfl
  have hInt2 : (944587345711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (944587345711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (892245253677352230095521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-154924282065 : Int) * (-154924282065 : Int) * (892245253677352230095521 : Int) = (24001533173355680664225 : Int) * 944587345711 * 944587345711 := rfl
  have hBridge6 : (q11EdgeS002G024082E0LogY * q11EdgeS002G024082E0LogY) = N3.frac (24001533173355680664225) (892245253677352230095521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082E0LogY ^ 2) = (q11EdgeS002G024082E0LogY * q11EdgeS002G024082E0LogY) := pow_two q11EdgeS002G024082E0LogY
  have hBridge8 : (q11EdgeS002G024082E0LogY ^ 2) = N3.frac (24001533173355680664225) (892245253677352230095521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082E0LogH2 = N3.frac (7966838385519679977157136461951737954378183361001387569820384971496590496) (39067482714714646802905260953495414086644915331325964055078555687690816855) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082E0LogH3 = N3.frac (8944369430773176547620822737678626264234853340151) (61299822638651722762728687075403125104424388130957) := rfl
  have hInt19 : (892245253677352230095521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (61299822638651722762728687075403125104424388130957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7813496542942929360581052190699082817328983066265192811015711137538163371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24001533173355680664225 : Int) * (8944369430773176547620822737678626264234853340151 : Int) * (7813496542942929360581052190699082817328983066265192811015711137538163371 : Int) = (30668368515350123315216854250531027409840058947238951760934766791685425 : Int) * 892245253677352230095521 * 61299822638651722762728687075403125104424388130957 := rfl
  have hBridge23 : ((q11EdgeS002G024082E0LogY ^ 2) * q11EdgeS002G024082E0LogH3) = N3.frac (30668368515350123315216854250531027409840058947238951760934766791685425) (7813496542942929360581052190699082817328983066265192811015711137538163371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7813496542942929360581052190699082817328983066265192811015711137538163371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (39067482714714646802905260953495414086644915331325964055078555687690816855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7813496542942929360581052190699082817328983066265192811015711137538163371 + (30668368515350123315216854250531027409840058947238951760934766791685425 : Int) * 5) * (39067482714714646802905260953495414086644915331325964055078555687690816855 : Int) = (7966838385519679977157136461951737954378183361001387569820384971496590496 : Int) * 5 * 7813496542942929360581052190699082817328983066265192811015711137538163371 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G024082E0LogY ^ 2) * q11EdgeS002G024082E0LogH3)) = N3.frac (7966838385519679977157136461951737954378183361001387569820384971496590496) (39067482714714646802905260953495414086644915331325964055078555687690816855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (39067482714714646802905260953495414086644915331325964055078555687690816855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39067482714714646802905260953495414086644915331325964055078555687690816855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7966838385519679977157136461951737954378183361001387569820384971496590496 : Int) * 39067482714714646802905260953495414086644915331325964055078555687690816855 = (7966838385519679977157136461951737954378183361001387569820384971496590496 : Int) * 39067482714714646802905260953495414086644915331325964055078555687690816855 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G024082E0LogY ^ 2) * q11EdgeS002G024082E0LogH3)) = q11EdgeS002G024082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082E0LogY ^ 2) 2 3 q11EdgeS002G024082E0LogH3 q11EdgeS002G024082E0LogH2 q11EdgeS002G024082E0LogH3_exact hBridge32
theorem q11EdgeS002G024082E0LogH1_exact : hsum (q11EdgeS002G024082E0LogY ^ 2) 1 5 = q11EdgeS002G024082E0LogH1 := by
  have hBridge1 : q11EdgeS002G024082E0LogY = N3.frac (-154924282065) (944587345711) := rfl
  have hInt2 : (944587345711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (944587345711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (892245253677352230095521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-154924282065 : Int) * (-154924282065 : Int) * (892245253677352230095521 : Int) = (24001533173355680664225 : Int) * 944587345711 * 944587345711 := rfl
  have hBridge6 : (q11EdgeS002G024082E0LogY * q11EdgeS002G024082E0LogY) = N3.frac (24001533173355680664225) (892245253677352230095521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082E0LogY ^ 2) = (q11EdgeS002G024082E0LogY * q11EdgeS002G024082E0LogY) := pow_two q11EdgeS002G024082E0LogY
  have hBridge8 : (q11EdgeS002G024082E0LogY ^ 2) = N3.frac (24001533173355680664225) (892245253677352230095521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082E0LogH1 = N3.frac (7086285006543317087409695562949793052160721225245973826076000468304026230263619859304714294684651) (20914665615195686040296418321891026243352368915318217414358626852845503081984713828059850700083873) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082E0LogH2 = N3.frac (7966838385519679977157136461951737954378183361001387569820384971496590496) (39067482714714646802905260953495414086644915331325964055078555687690816855) := rfl
  have hInt19 : (892245253677352230095521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (39067482714714646802905260953495414086644915331325964055078555687690816855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6971555205065228680098806107297008747784122971772739138119542284281834360661571276019950233361291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24001533173355680664225 : Int) * (7966838385519679977157136461951737954378183361001387569820384971496590496 : Int) * (6971555205065228680098806107297008747784122971772739138119542284281834360661571276019950233361291 : Int) = (38243267159362802436963151884261434792199417824411562652152728007397289867349527761588020441120 : Int) * 892245253677352230095521 * 39067482714714646802905260953495414086644915331325964055078555687690816855 := rfl
  have hBridge23 : ((q11EdgeS002G024082E0LogY ^ 2) * q11EdgeS002G024082E0LogH2) = N3.frac (38243267159362802436963151884261434792199417824411562652152728007397289867349527761588020441120) (6971555205065228680098806107297008747784122971772739138119542284281834360661571276019950233361291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6971555205065228680098806107297008747784122971772739138119542284281834360661571276019950233361291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20914665615195686040296418321891026243352368915318217414358626852845503081984713828059850700083873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6971555205065228680098806107297008747784122971772739138119542284281834360661571276019950233361291 + (38243267159362802436963151884261434792199417824411562652152728007397289867349527761588020441120 : Int) * 3) * (20914665615195686040296418321891026243352368915318217414358626852845503081984713828059850700083873 : Int) = (7086285006543317087409695562949793052160721225245973826076000468304026230263619859304714294684651 : Int) * 3 * 6971555205065228680098806107297008747784122971772739138119542284281834360661571276019950233361291 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G024082E0LogY ^ 2) * q11EdgeS002G024082E0LogH2)) = N3.frac (7086285006543317087409695562949793052160721225245973826076000468304026230263619859304714294684651) (20914665615195686040296418321891026243352368915318217414358626852845503081984713828059850700083873) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20914665615195686040296418321891026243352368915318217414358626852845503081984713828059850700083873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20914665615195686040296418321891026243352368915318217414358626852845503081984713828059850700083873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7086285006543317087409695562949793052160721225245973826076000468304026230263619859304714294684651 : Int) * 20914665615195686040296418321891026243352368915318217414358626852845503081984713828059850700083873 = (7086285006543317087409695562949793052160721225245973826076000468304026230263619859304714294684651 : Int) * 20914665615195686040296418321891026243352368915318217414358626852845503081984713828059850700083873 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G024082E0LogY ^ 2) * q11EdgeS002G024082E0LogH2)) = q11EdgeS002G024082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082E0LogY ^ 2) 1 4 q11EdgeS002G024082E0LogH2 q11EdgeS002G024082E0LogH1 q11EdgeS002G024082E0LogH2_exact hBridge32
theorem q11EdgeS002G024082E0LogH0_exact : hsum (q11EdgeS002G024082E0LogY ^ 2) 0 6 = q11EdgeS002G024082E0LogH0 := by
  have hBridge1 : q11EdgeS002G024082E0LogY = N3.frac (-154924282065) (944587345711) := rfl
  have hInt2 : (944587345711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (944587345711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (892245253677352230095521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-154924282065 : Int) * (-154924282065 : Int) * (892245253677352230095521 : Int) = (24001533173355680664225 : Int) * 944587345711 * 944587345711 := rfl
  have hBridge6 : (q11EdgeS002G024082E0LogY * q11EdgeS002G024082E0LogY) = N3.frac (24001533173355680664225) (892245253677352230095521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082E0LogY ^ 2) = (q11EdgeS002G024082E0LogY * q11EdgeS002G024082E0LogY) := pow_two q11EdgeS002G024082E0LogY
  have hBridge8 : (q11EdgeS002G024082E0LogY ^ 2) = N3.frac (24001533173355680664225) (892245253677352230095521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082E0LogH0 = N3.frac (6277030944022557777793564031600701709035976025318168737338753202306373109511498893670573234749524010407093824788031314436) (6220337042469090310562585186871083362176824196148680316916052068483497010482488161771578008093666893614615520769833877611) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082E0LogH1 = N3.frac (7086285006543317087409695562949793052160721225245973826076000468304026230263619859304714294684651) (20914665615195686040296418321891026243352368915318217414358626852845503081984713828059850700083873) := rfl
  have hInt19 : (892245253677352230095521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20914665615195686040296418321891026243352368915318217414358626852845503081984713828059850700083873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6220337042469090310562585186871083362176824196148680316916052068483497010482488161771578008093666893614615520769833877611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24001533173355680664225 : Int) * (7086285006543317087409695562949793052160721225245973826076000468304026230263619859304714294684651 : Int) * (6220337042469090310562585186871083362176824196148680316916052068483497010482488161771578008093666893614615520769833877611 : Int) = (56693901553467467230978844729618346859151829169488420422701133822876099029010731898995226655857116792478304018197436825 : Int) * 892245253677352230095521 * 20914665615195686040296418321891026243352368915318217414358626852845503081984713828059850700083873 := rfl
  have hBridge23 : ((q11EdgeS002G024082E0LogY ^ 2) * q11EdgeS002G024082E0LogH1) = N3.frac (56693901553467467230978844729618346859151829169488420422701133822876099029010731898995226655857116792478304018197436825) (6220337042469090310562585186871083362176824196148680316916052068483497010482488161771578008093666893614615520769833877611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6220337042469090310562585186871083362176824196148680316916052068483497010482488161771578008093666893614615520769833877611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6220337042469090310562585186871083362176824196148680316916052068483497010482488161771578008093666893614615520769833877611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6220337042469090310562585186871083362176824196148680316916052068483497010482488161771578008093666893614615520769833877611 + (56693901553467467230978844729618346859151829169488420422701133822876099029010731898995226655857116792478304018197436825 : Int) * 1) * (6220337042469090310562585186871083362176824196148680316916052068483497010482488161771578008093666893614615520769833877611 : Int) = (6277030944022557777793564031600701709035976025318168737338753202306373109511498893670573234749524010407093824788031314436 : Int) * 1 * 6220337042469090310562585186871083362176824196148680316916052068483497010482488161771578008093666893614615520769833877611 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G024082E0LogY ^ 2) * q11EdgeS002G024082E0LogH1)) = N3.frac (6277030944022557777793564031600701709035976025318168737338753202306373109511498893670573234749524010407093824788031314436) (6220337042469090310562585186871083362176824196148680316916052068483497010482488161771578008093666893614615520769833877611) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6220337042469090310562585186871083362176824196148680316916052068483497010482488161771578008093666893614615520769833877611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6220337042469090310562585186871083362176824196148680316916052068483497010482488161771578008093666893614615520769833877611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6277030944022557777793564031600701709035976025318168737338753202306373109511498893670573234749524010407093824788031314436 : Int) * 6220337042469090310562585186871083362176824196148680316916052068483497010482488161771578008093666893614615520769833877611 = (6277030944022557777793564031600701709035976025318168737338753202306373109511498893670573234749524010407093824788031314436 : Int) * 6220337042469090310562585186871083362176824196148680316916052068483497010482488161771578008093666893614615520769833877611 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G024082E0LogY ^ 2) * q11EdgeS002G024082E0LogH1)) = q11EdgeS002G024082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082E0LogY ^ 2) 0 5 q11EdgeS002G024082E0LogH1 q11EdgeS002G024082E0LogH0 q11EdgeS002G024082E0LogH1_exact hBridge32
theorem q11EdgeS002G024082E0LogP0_exact : (q11EdgeS002G024082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G024082E0LogP0 := by
  have hBridge1 : q11EdgeS002G024082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G024082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G024082E0LogP1_exact : (q11EdgeS002G024082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G024082E0LogP1 := by
  have hBridge1 : q11EdgeS002G024082E0LogP1 = N3.frac (24001533173355680664225) (892245253677352230095521) := rfl
  have hBridge2 : q11EdgeS002G024082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G024082E0LogY = N3.frac (-154924282065) (944587345711) := rfl
  have hInt4 : (944587345711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (944587345711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (892245253677352230095521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-154924282065 : Int) * (-154924282065 : Int) * (892245253677352230095521 : Int) = (24001533173355680664225 : Int) * 944587345711 * 944587345711 := rfl
  have hBridge8 : (q11EdgeS002G024082E0LogY * q11EdgeS002G024082E0LogY) = N3.frac (24001533173355680664225) (892245253677352230095521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082E0LogY ^ 2) = (q11EdgeS002G024082E0LogY * q11EdgeS002G024082E0LogY) := pow_two q11EdgeS002G024082E0LogY
  have hBridge10 : (q11EdgeS002G024082E0LogY ^ 2) = N3.frac (24001533173355680664225) (892245253677352230095521) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (892245253677352230095521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (892245253677352230095521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (24001533173355680664225 : Int) * (892245253677352230095521 : Int) = (24001533173355680664225 : Int) * 1 * 892245253677352230095521 := rfl
  have hBridge15 : (q11EdgeS002G024082E0LogP0 * (q11EdgeS002G024082E0LogY ^ 2)) = N3.frac (24001533173355680664225) (892245253677352230095521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (892245253677352230095521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (892245253677352230095521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24001533173355680664225 : Int) * 892245253677352230095521 = (24001533173355680664225 : Int) * 892245253677352230095521 := rfl
  have hBridge19 : (q11EdgeS002G024082E0LogP0 * (q11EdgeS002G024082E0LogY ^ 2)) = q11EdgeS002G024082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082E0LogY ^ 2) 0 q11EdgeS002G024082E0LogP0 q11EdgeS002G024082E0LogP1 q11EdgeS002G024082E0LogP0_exact hBridge19
theorem q11EdgeS002G024082E0LogP2_exact : (q11EdgeS002G024082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G024082E0LogP2 := by
  have hBridge1 : q11EdgeS002G024082E0LogP2 = N3.frac (576073594671693210451908532406753537194850625) (796101592709762633282190741239001624732784261441) := rfl
  have hBridge2 : q11EdgeS002G024082E0LogP1 = N3.frac (24001533173355680664225) (892245253677352230095521) := rfl
  have hBridge3 : q11EdgeS002G024082E0LogY = N3.frac (-154924282065) (944587345711) := rfl
  have hInt4 : (944587345711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (944587345711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (892245253677352230095521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-154924282065 : Int) * (-154924282065 : Int) * (892245253677352230095521 : Int) = (24001533173355680664225 : Int) * 944587345711 * 944587345711 := rfl
  have hBridge8 : (q11EdgeS002G024082E0LogY * q11EdgeS002G024082E0LogY) = N3.frac (24001533173355680664225) (892245253677352230095521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082E0LogY ^ 2) = (q11EdgeS002G024082E0LogY * q11EdgeS002G024082E0LogY) := pow_two q11EdgeS002G024082E0LogY
  have hBridge10 : (q11EdgeS002G024082E0LogY ^ 2) = N3.frac (24001533173355680664225) (892245253677352230095521) := hBridge9.trans hBridge8
  have hInt11 : (892245253677352230095521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (892245253677352230095521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (796101592709762633282190741239001624732784261441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24001533173355680664225 : Int) * (24001533173355680664225 : Int) * (796101592709762633282190741239001624732784261441 : Int) = (576073594671693210451908532406753537194850625 : Int) * 892245253677352230095521 * 892245253677352230095521 := rfl
  have hBridge15 : (q11EdgeS002G024082E0LogP1 * (q11EdgeS002G024082E0LogY ^ 2)) = N3.frac (576073594671693210451908532406753537194850625) (796101592709762633282190741239001624732784261441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (796101592709762633282190741239001624732784261441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (796101592709762633282190741239001624732784261441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (576073594671693210451908532406753537194850625 : Int) * 796101592709762633282190741239001624732784261441 = (576073594671693210451908532406753537194850625 : Int) * 796101592709762633282190741239001624732784261441 := rfl
  have hBridge19 : (q11EdgeS002G024082E0LogP1 * (q11EdgeS002G024082E0LogY ^ 2)) = q11EdgeS002G024082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082E0LogY ^ 2) 1 q11EdgeS002G024082E0LogP1 q11EdgeS002G024082E0LogP2 q11EdgeS002G024082E0LogP1_exact hBridge19
theorem q11EdgeS002G024082E0LogP3_exact : (q11EdgeS002G024082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G024082E0LogP3 := by
  have hBridge1 : q11EdgeS002G024082E0LogP3 = N3.frac (13826649492806898873535664223621398091442675676702615838549656390625) (710317867540266305507368380972643892484453006024108437365064648867105761) := rfl
  have hBridge2 : q11EdgeS002G024082E0LogP2 = N3.frac (576073594671693210451908532406753537194850625) (796101592709762633282190741239001624732784261441) := rfl
  have hBridge3 : q11EdgeS002G024082E0LogY = N3.frac (-154924282065) (944587345711) := rfl
  have hInt4 : (944587345711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (944587345711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (892245253677352230095521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-154924282065 : Int) * (-154924282065 : Int) * (892245253677352230095521 : Int) = (24001533173355680664225 : Int) * 944587345711 * 944587345711 := rfl
  have hBridge8 : (q11EdgeS002G024082E0LogY * q11EdgeS002G024082E0LogY) = N3.frac (24001533173355680664225) (892245253677352230095521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082E0LogY ^ 2) = (q11EdgeS002G024082E0LogY * q11EdgeS002G024082E0LogY) := pow_two q11EdgeS002G024082E0LogY
  have hBridge10 : (q11EdgeS002G024082E0LogY ^ 2) = N3.frac (24001533173355680664225) (892245253677352230095521) := hBridge9.trans hBridge8
  have hInt11 : (796101592709762633282190741239001624732784261441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (892245253677352230095521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (710317867540266305507368380972643892484453006024108437365064648867105761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (576073594671693210451908532406753537194850625 : Int) * (24001533173355680664225 : Int) * (710317867540266305507368380972643892484453006024108437365064648867105761 : Int) = (13826649492806898873535664223621398091442675676702615838549656390625 : Int) * 796101592709762633282190741239001624732784261441 * 892245253677352230095521 := rfl
  have hBridge15 : (q11EdgeS002G024082E0LogP2 * (q11EdgeS002G024082E0LogY ^ 2)) = N3.frac (13826649492806898873535664223621398091442675676702615838549656390625) (710317867540266305507368380972643892484453006024108437365064648867105761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (710317867540266305507368380972643892484453006024108437365064648867105761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (710317867540266305507368380972643892484453006024108437365064648867105761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13826649492806898873535664223621398091442675676702615838549656390625 : Int) * 710317867540266305507368380972643892484453006024108437365064648867105761 = (13826649492806898873535664223621398091442675676702615838549656390625 : Int) * 710317867540266305507368380972643892484453006024108437365064648867105761 := rfl
  have hBridge19 : (q11EdgeS002G024082E0LogP2 * (q11EdgeS002G024082E0LogY ^ 2)) = q11EdgeS002G024082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082E0LogY ^ 2) 2 q11EdgeS002G024082E0LogP2 q11EdgeS002G024082E0LogP3 q11EdgeS002G024082E0LogP2_exact hBridge19
theorem q11EdgeS002G024082E0LogP4_exact : (q11EdgeS002G024082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G024082E0LogP4 := by
  have hBridge1 : q11EdgeS002G024082E0LogP4 = N3.frac (331860786477966280072030393812839845809684495490345535478025627826587730848788016062890625) (633777745915020789099891464299728067980374815615703558010867480389257669151051934183631839396481) := rfl
  have hBridge2 : q11EdgeS002G024082E0LogP3 = N3.frac (13826649492806898873535664223621398091442675676702615838549656390625) (710317867540266305507368380972643892484453006024108437365064648867105761) := rfl
  have hBridge3 : q11EdgeS002G024082E0LogY = N3.frac (-154924282065) (944587345711) := rfl
  have hInt4 : (944587345711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (944587345711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (892245253677352230095521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-154924282065 : Int) * (-154924282065 : Int) * (892245253677352230095521 : Int) = (24001533173355680664225 : Int) * 944587345711 * 944587345711 := rfl
  have hBridge8 : (q11EdgeS002G024082E0LogY * q11EdgeS002G024082E0LogY) = N3.frac (24001533173355680664225) (892245253677352230095521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082E0LogY ^ 2) = (q11EdgeS002G024082E0LogY * q11EdgeS002G024082E0LogY) := pow_two q11EdgeS002G024082E0LogY
  have hBridge10 : (q11EdgeS002G024082E0LogY ^ 2) = N3.frac (24001533173355680664225) (892245253677352230095521) := hBridge9.trans hBridge8
  have hInt11 : (710317867540266305507368380972643892484453006024108437365064648867105761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (892245253677352230095521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (633777745915020789099891464299728067980374815615703558010867480389257669151051934183631839396481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13826649492806898873535664223621398091442675676702615838549656390625 : Int) * (24001533173355680664225 : Int) * (633777745915020789099891464299728067980374815615703558010867480389257669151051934183631839396481 : Int) = (331860786477966280072030393812839845809684495490345535478025627826587730848788016062890625 : Int) * 710317867540266305507368380972643892484453006024108437365064648867105761 * 892245253677352230095521 := rfl
  have hBridge15 : (q11EdgeS002G024082E0LogP3 * (q11EdgeS002G024082E0LogY ^ 2)) = N3.frac (331860786477966280072030393812839845809684495490345535478025627826587730848788016062890625) (633777745915020789099891464299728067980374815615703558010867480389257669151051934183631839396481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (633777745915020789099891464299728067980374815615703558010867480389257669151051934183631839396481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (633777745915020789099891464299728067980374815615703558010867480389257669151051934183631839396481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (331860786477966280072030393812839845809684495490345535478025627826587730848788016062890625 : Int) * 633777745915020789099891464299728067980374815615703558010867480389257669151051934183631839396481 = (331860786477966280072030393812839845809684495490345535478025627826587730848788016062890625 : Int) * 633777745915020789099891464299728067980374815615703558010867480389257669151051934183631839396481 := rfl
  have hBridge19 : (q11EdgeS002G024082E0LogP3 * (q11EdgeS002G024082E0LogY ^ 2)) = q11EdgeS002G024082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082E0LogY ^ 2) 3 q11EdgeS002G024082E0LogP3 q11EdgeS002G024082E0LogP4 q11EdgeS002G024082E0LogP3_exact hBridge19
theorem q11EdgeS002G024082E0LogP5_exact : (q11EdgeS002G024082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G024082E0LogP5 := by
  have hBridge1 : q11EdgeS002G024082E0LogP5 = N3.frac (7965167675586813969688960271386301663853086669866432435301970635957584771558914381601858634797672031873525390625) (565485185679008210051144107897371214743347654195334574265095642589408819134771651070143455281242444874055956433621261601) := rfl
  have hBridge2 : q11EdgeS002G024082E0LogP4 = N3.frac (331860786477966280072030393812839845809684495490345535478025627826587730848788016062890625) (633777745915020789099891464299728067980374815615703558010867480389257669151051934183631839396481) := rfl
  have hBridge3 : q11EdgeS002G024082E0LogY = N3.frac (-154924282065) (944587345711) := rfl
  have hInt4 : (944587345711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (944587345711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (892245253677352230095521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-154924282065 : Int) * (-154924282065 : Int) * (892245253677352230095521 : Int) = (24001533173355680664225 : Int) * 944587345711 * 944587345711 := rfl
  have hBridge8 : (q11EdgeS002G024082E0LogY * q11EdgeS002G024082E0LogY) = N3.frac (24001533173355680664225) (892245253677352230095521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082E0LogY ^ 2) = (q11EdgeS002G024082E0LogY * q11EdgeS002G024082E0LogY) := pow_two q11EdgeS002G024082E0LogY
  have hBridge10 : (q11EdgeS002G024082E0LogY ^ 2) = N3.frac (24001533173355680664225) (892245253677352230095521) := hBridge9.trans hBridge8
  have hInt11 : (633777745915020789099891464299728067980374815615703558010867480389257669151051934183631839396481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (892245253677352230095521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (565485185679008210051144107897371214743347654195334574265095642589408819134771651070143455281242444874055956433621261601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (331860786477966280072030393812839845809684495490345535478025627826587730848788016062890625 : Int) * (24001533173355680664225 : Int) * (565485185679008210051144107897371214743347654195334574265095642589408819134771651070143455281242444874055956433621261601 : Int) = (7965167675586813969688960271386301663853086669866432435301970635957584771558914381601858634797672031873525390625 : Int) * 633777745915020789099891464299728067980374815615703558010867480389257669151051934183631839396481 * 892245253677352230095521 := rfl
  have hBridge15 : (q11EdgeS002G024082E0LogP4 * (q11EdgeS002G024082E0LogY ^ 2)) = N3.frac (7965167675586813969688960271386301663853086669866432435301970635957584771558914381601858634797672031873525390625) (565485185679008210051144107897371214743347654195334574265095642589408819134771651070143455281242444874055956433621261601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (565485185679008210051144107897371214743347654195334574265095642589408819134771651070143455281242444874055956433621261601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (565485185679008210051144107897371214743347654195334574265095642589408819134771651070143455281242444874055956433621261601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7965167675586813969688960271386301663853086669866432435301970635957584771558914381601858634797672031873525390625 : Int) * 565485185679008210051144107897371214743347654195334574265095642589408819134771651070143455281242444874055956433621261601 = (7965167675586813969688960271386301663853086669866432435301970635957584771558914381601858634797672031873525390625 : Int) * 565485185679008210051144107897371214743347654195334574265095642589408819134771651070143455281242444874055956433621261601 := rfl
  have hBridge19 : (q11EdgeS002G024082E0LogP4 * (q11EdgeS002G024082E0LogY ^ 2)) = q11EdgeS002G024082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082E0LogY ^ 2) 4 q11EdgeS002G024082E0LogP4 q11EdgeS002G024082E0LogP5 q11EdgeS002G024082E0LogP4_exact hBridge19
theorem q11EdgeS002G024082E0LogP6_exact : (q11EdgeS002G024082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G024082E0LogP6 := by
  have hBridge1 : q11EdgeS002G024082E0LogP6 = N3.frac (191176236196937273864385613754947880488731270742608766114618010471827166769779749874358610457520871614906120690324201585254902587890625) (504551472946951308771816203178044696301535897559153015672785591442340345488930811804695036209422430117516630182286811075274337588346656759389121) := rfl
  have hBridge2 : q11EdgeS002G024082E0LogP5 = N3.frac (7965167675586813969688960271386301663853086669866432435301970635957584771558914381601858634797672031873525390625) (565485185679008210051144107897371214743347654195334574265095642589408819134771651070143455281242444874055956433621261601) := rfl
  have hBridge3 : q11EdgeS002G024082E0LogY = N3.frac (-154924282065) (944587345711) := rfl
  have hInt4 : (944587345711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (944587345711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (892245253677352230095521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-154924282065 : Int) * (-154924282065 : Int) * (892245253677352230095521 : Int) = (24001533173355680664225 : Int) * 944587345711 * 944587345711 := rfl
  have hBridge8 : (q11EdgeS002G024082E0LogY * q11EdgeS002G024082E0LogY) = N3.frac (24001533173355680664225) (892245253677352230095521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082E0LogY ^ 2) = (q11EdgeS002G024082E0LogY * q11EdgeS002G024082E0LogY) := pow_two q11EdgeS002G024082E0LogY
  have hBridge10 : (q11EdgeS002G024082E0LogY ^ 2) = N3.frac (24001533173355680664225) (892245253677352230095521) := hBridge9.trans hBridge8
  have hInt11 : (565485185679008210051144107897371214743347654195334574265095642589408819134771651070143455281242444874055956433621261601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (892245253677352230095521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (504551472946951308771816203178044696301535897559153015672785591442340345488930811804695036209422430117516630182286811075274337588346656759389121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7965167675586813969688960271386301663853086669866432435301970635957584771558914381601858634797672031873525390625 : Int) * (24001533173355680664225 : Int) * (504551472946951308771816203178044696301535897559153015672785591442340345488930811804695036209422430117516630182286811075274337588346656759389121 : Int) = (191176236196937273864385613754947880488731270742608766114618010471827166769779749874358610457520871614906120690324201585254902587890625 : Int) * 565485185679008210051144107897371214743347654195334574265095642589408819134771651070143455281242444874055956433621261601 * 892245253677352230095521 := rfl
  have hBridge15 : (q11EdgeS002G024082E0LogP5 * (q11EdgeS002G024082E0LogY ^ 2)) = N3.frac (191176236196937273864385613754947880488731270742608766114618010471827166769779749874358610457520871614906120690324201585254902587890625) (504551472946951308771816203178044696301535897559153015672785591442340345488930811804695036209422430117516630182286811075274337588346656759389121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (504551472946951308771816203178044696301535897559153015672785591442340345488930811804695036209422430117516630182286811075274337588346656759389121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (504551472946951308771816203178044696301535897559153015672785591442340345488930811804695036209422430117516630182286811075274337588346656759389121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (191176236196937273864385613754947880488731270742608766114618010471827166769779749874358610457520871614906120690324201585254902587890625 : Int) * 504551472946951308771816203178044696301535897559153015672785591442340345488930811804695036209422430117516630182286811075274337588346656759389121 = (191176236196937273864385613754947880488731270742608766114618010471827166769779749874358610457520871614906120690324201585254902587890625 : Int) * 504551472946951308771816203178044696301535897559153015672785591442340345488930811804695036209422430117516630182286811075274337588346656759389121 := rfl
  have hBridge19 : (q11EdgeS002G024082E0LogP5 * (q11EdgeS002G024082E0LogY ^ 2)) = q11EdgeS002G024082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082E0LogY ^ 2) 5 q11EdgeS002G024082E0LogP5 q11EdgeS002G024082E0LogP6 q11EdgeS002G024082E0LogP5_exact hBridge19
def q11EdgeS002G024082E0LogPositive : QI := ⟨((1922415276825 : Rat) / 1099511627776), ((480603819277 : Rat) / 274877906944)⟩
theorem q11EdgeS002G024082E0LogPositive_exact : logPos q11EdgeS002G024082E0LogArgument q11EdgeS002G024082E0LogK = q11EdgeS002G024082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G024082E0LogArgument q11EdgeS002G024082E0LogK q11EdgeS002G024082E0LogDown q11EdgeS002G024082E0LogUp q11EdgeS002G024082E0LogY q11EdgeS002G024082E0LogH0 q11EdgeS002G024082E0LogP6 q11EdgeS002G024082E0LogPositive
    q11EdgeS002G024082E0LogDown_exact q11EdgeS002G024082E0LogUp_exact q11EdgeS002G024082E0LogY_exact q11EdgeS002G024082E0LogH0_exact q11EdgeS002G024082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082E0LogDown = N3.frac (394831531823) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G024082E0LogUp = N3.frac (789663063647) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G024082E0LogY = N3.frac (-154924282065) (944587345711) := rfl
  have hBridge7 : q11EdgeS002G024082E0LogH0 = N3.frac (6277030944022557777793564031600701709035976025318168737338753202306373109511498893670573234749524010407093824788031314436) (6220337042469090310562585186871083362176824196148680316916052068483497010482488161771578008093666893614615520769833877611) := rfl
  have hBridge8 : q11EdgeS002G024082E0LogP6 = N3.frac (191176236196937273864385613754947880488731270742608766114618010471827166769779749874358610457520871614906120690324201585254902587890625) (504551472946951308771816203178044696301535897559153015672785591442340345488930811804695036209422430117516630182286811075274337588346656759389121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (394831531823 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 394831531822 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G024082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (944587345711 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 944587345710 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-154924282065 : Int) * 1 < (0 : Int) * 944587345711 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 154924282064 rfl
  have hBridge16 : q11EdgeS002G024082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G024082E0LogY) = N3.frac (154924282065) (944587345711) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-154924282065) (944587345711))
  have hInt18 : (944587345711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6220337042469090310562585186871083362176824196148680316916052068483497010482488161771578008093666893614615520769833877611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5875651656373689898215061008812883558217620058479563169271203916577897638138857036174794450145177286108424289319761373810981319776421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-154924282065 : Int) * (6277030944022557777793564031600701709035976025318168737338753202306373109511498893670573234749524010407093824788031314436 : Int) * (5875651656373689898215061008812883558217620058479563169271203916577897638138857036174794450145177286108424289319761373810981319776421 : Int) = (-972464512502483966889649707373345685022617108978969554832733898569534556165090588963955331010574717412798599188380652193735570390340 : Int) * 944587345711 * 6220337042469090310562585186871083362176824196148680316916052068483497010482488161771578008093666893614615520769833877611 := rfl
  have hBridge22 : (q11EdgeS002G024082E0LogY * q11EdgeS002G024082E0LogH0) = N3.frac (-972464512502483966889649707373345685022617108978969554832733898569534556165090588963955331010574717412798599188380652193735570390340) (5875651656373689898215061008812883558217620058479563169271203916577897638138857036174794450145177286108424289319761373810981319776421) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5875651656373689898215061008812883558217620058479563169271203916577897638138857036174794450145177286108424289319761373810981319776421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5875651656373689898215061008812883558217620058479563169271203916577897638138857036174794450145177286108424289319761373810981319776421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-972464512502483966889649707373345685022617108978969554832733898569534556165090588963955331010574717412798599188380652193735570390340 : Int) * (5875651656373689898215061008812883558217620058479563169271203916577897638138857036174794450145177286108424289319761373810981319776421 : Int) = (-1944929025004967933779299414746691370045234217957939109665467797139069112330181177927910662021149434825597198376761304387471140780680 : Int) * 1 * 5875651656373689898215061008812883558217620058479563169271203916577897638138857036174794450145177286108424289319761373810981319776421 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G024082E0LogY * q11EdgeS002G024082E0LogH0)) = N3.frac (-1944929025004967933779299414746691370045234217957939109665467797139069112330181177927910662021149434825597198376761304387471140780680) (5875651656373689898215061008812883558217620058479563169271203916577897638138857036174794450145177286108424289319761373810981319776421) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (944587345711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (504551472946951308771816203178044696301535897559153015672785591442340345488930811804695036209422430117516630182286811075274337588346656759389121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (476592936605536159862327458724691122430388891967984350687657724718125543047275868053921349980875367993052419510787488961715904363730125473292146583199410031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (154924282065 : Int) * (191176236196937273864385613754947880488731270742608766114618010471827166769779749874358610457520871614906120690324201585254902587890625 : Int) * (476592936605536159862327458724691122430388891967984350687657724718125543047275868053921349980875367993052419510787488961715904363730125473292146583199410031 : Int) = (29617841140699373105278229383299689226210113442513802495482694774066475720571152887460281677482422214692367900322719122689950673450465640869140625 : Int) * 944587345711 * 504551472946951308771816203178044696301535897559153015672785591442340345488930811804695036209422430117516630182286811075274337588346656759389121 := rfl
  have hBridge32 : ((-q11EdgeS002G024082E0LogY) * q11EdgeS002G024082E0LogP6) = N3.frac (29617841140699373105278229383299689226210113442513802495482694774066475720571152887460281677482422214692367900322719122689950673450465640869140625) (476592936605536159862327458724691122430388891967984350687657724718125543047275868053921349980875367993052419510787488961715904363730125473292146583199410031) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (944587345711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (944587345711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (892245253677352230095521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-154924282065 : Int) * (-154924282065 : Int) * (892245253677352230095521 : Int) = (24001533173355680664225 : Int) * 944587345711 * 944587345711 := rfl
  have hBridge37 : (q11EdgeS002G024082E0LogY * q11EdgeS002G024082E0LogY) = N3.frac (24001533173355680664225) (892245253677352230095521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G024082E0LogY ^ 2) = (q11EdgeS002G024082E0LogY * q11EdgeS002G024082E0LogY) := pow_two q11EdgeS002G024082E0LogY
  have hBridge39 : (q11EdgeS002G024082E0LogY ^ 2) = N3.frac (24001533173355680664225) (892245253677352230095521) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (892245253677352230095521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (892245253677352230095521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 892245253677352230095521 - (24001533173355680664225 : Int) * 1) * (892245253677352230095521 : Int) = (868243720503996549431296 : Int) * 1 * 892245253677352230095521 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G024082E0LogY ^ 2)) = N3.frac (868243720503996549431296) (892245253677352230095521) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (476592936605536159862327458724691122430388891967984350687657724718125543047275868053921349980875367993052419510787488961715904363730125473292146583199410031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (892245253677352230095521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (463772514046851126165934959109322706465492532914399636150447678408214073709221143030744888400418574080168061514453795376755750011261700206916603169583661056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (868243720503996549431296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (29617841140699373105278229383299689226210113442513802495482694774066475720571152887460281677482422214692367900322719122689950673450465640869140625 : Int) * 892245253677352230095521 * (463772514046851126165934959109322706465492532914399636150447678408214073709221143030744888400418574080168061514453795376755750011261700206916603169583661056 : Int) = (29617841140699373105278229383299689226210113442513802495482694774066475720571152887460281677482422214692367900322719122689950673450465640869140625 : Int) * 476592936605536159862327458724691122430388891967984350687657724718125543047275868053921349980875367993052419510787488961715904363730125473292146583199410031 * (868243720503996549431296 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G024082E0LogY) * q11EdgeS002G024082E0LogP6) / ((1 : Rat) - (q11EdgeS002G024082E0LogY ^ 2))) = N3.frac (29617841140699373105278229383299689226210113442513802495482694774066475720571152887460281677482422214692367900322719122689950673450465640869140625) (463772514046851126165934959109322706465492532914399636150447678408214073709221143030744888400418574080168061514453795376755750011261700206916603169583661056) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (463772514046851126165934959109322706465492532914399636150447678408214073709221143030744888400418574080168061514453795376755750011261700206916603169583661056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (231886257023425563082967479554661353232746266457199818075223839204107036854610571515372444200209287040084030757226897688377875005630850103458301584791830528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (29617841140699373105278229383299689226210113442513802495482694774066475720571152887460281677482422214692367900322719122689950673450465640869140625 : Int) * (231886257023425563082967479554661353232746266457199818075223839204107036854610571515372444200209287040084030757226897688377875005630850103458301584791830528 : Int) = (29617841140699373105278229383299689226210113442513802495482694774066475720571152887460281677482422214692367900322719122689950673450465640869140625 : Int) * 1 * 463772514046851126165934959109322706465492532914399636150447678408214073709221143030744888400418574080168061514453795376755750011261700206916603169583661056 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G024082E0LogY) * q11EdgeS002G024082E0LogP6) / ((1 : Rat) - (q11EdgeS002G024082E0LogY ^ 2)))) = N3.frac (29617841140699373105278229383299689226210113442513802495482694774066475720571152887460281677482422214692367900322719122689950673450465640869140625) (231886257023425563082967479554661353232746266457199818075223839204107036854610571515372444200209287040084030757226897688377875005630850103458301584791830528) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS002G024082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS002G024082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G024082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G024082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((789663063647 : Int) * 549755813888 - (394831531823 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G024082E0LogUp - q11EdgeS002G024082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (789663063646 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (394831531823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (789663063646 : Int) = (1 : Int) * 1099511627776 * (394831531823 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G024082E0LogUp - q11EdgeS002G024082E0LogDown) / q11EdgeS002G024082E0LogDown) = N3.frac (1) (789663063646) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (5875651656373689898215061008812883558217620058479563169271203916577897638138857036174794450145177286108424289319761373810981319776421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (231886257023425563082967479554661353232746266457199818075223839204107036854610571515372444200209287040084030757226897688377875005630850103458301584791830528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2550748827257681193912642275101274885560208931029197998827462231245177405400716286669096886202302157440924338329495874572156625061939351138041317432710135808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1944929025004967933779299414746691370045234217957939109665467797139069112330181177927910662021149434825597198376761304387471140780680 : Int) * 231886257023425563082967479554661353232746266457199818075223839204107036854610571515372444200209287040084030757226897688377875005630850103458301584791830528 - (29617841140699373105278229383299689226210113442513802495482694774066475720571152887460281677482422214692367900322719122689950673450465640869140625 : Int) * 5875651656373689898215061008812883558217620058479563169271203916577897638138857036174794450145177286108424289319761373810981319776421) * (2550748827257681193912642275101274885560208931029197998827462231245177405400716286669096886202302157440924338329495874572156625061939351138041317432710135808 : Int) = (-844336206719058199945958723209290650944946384350591686363640923160382814463558672386236511318505733314024094257962180884513476921183939736582441553292627515 : Int) * 5875651656373689898215061008812883558217620058479563169271203916577897638138857036174794450145177286108424289319761373810981319776421 * 231886257023425563082967479554661353232746266457199818075223839204107036854610571515372444200209287040084030757226897688377875005630850103458301584791830528 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G024082E0LogY * q11EdgeS002G024082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G024082E0LogY) * q11EdgeS002G024082E0LogP6) / ((1 : Rat) - (q11EdgeS002G024082E0LogY ^ 2))))) = N3.frac (-844336206719058199945958723209290650944946384350591686363640923160382814463558672386236511318505733314024094257962180884513476921183939736582441553292627515) (2550748827257681193912642275101274885560208931029197998827462231245177405400716286669096886202302157440924338329495874572156625061939351138041317432710135808) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G024082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2550748827257681193912642275101274885560208931029197998827462231245177405400716286669096886202302157440924338329495874572156625061939351138041317432710135808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1216291822079506489712067735243451540737251725687598227895480266211117460918768065771625941373015478821241540112255036626890480547876048630734118191104000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-844336206719058199945958723209290650944946384350591686363640923160382814463558672386236511318505733314024094257962180884513476921183939736582441553292627515 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 2550748827257681193912642275101274885560208931029197998827462231245177405400716286669096886202302157440924338329495874572156625061939351138041317432710135808) * (1216291822079506489712067735243451540737251725687598227895480266211117460918768065771625941373015478821241540112255036626890480547876048630734118191104000000000000000000000 : Int) = (2126596864257663670885248801203955373690868778385670161766046805580294911294220601194627653204102707486034407462768950716326435934835248813814739437984110532171365516494729 : Int) * 2550748827257681193912642275101274885560208931029197998827462231245177405400716286669096886202302157440924338329495874572156625061939351138041317432710135808 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G024082E0LogY * q11EdgeS002G024082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G024082E0LogY) * q11EdgeS002G024082E0LogP6) / ((1 : Rat) - (q11EdgeS002G024082E0LogY ^ 2))))) + ((q11EdgeS002G024082E0LogK : Rat) * L2.lo)) = N3.frac (2126596864257663670885248801203955373690868778385670161766046805580294911294220601194627653204102707486034407462768950716326435934835248813814739437984110532171365516494729) (1216291822079506489712067735243451540737251725687598227895480266211117460918768065771625941373015478821241540112255036626890480547876048630734118191104000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (5875651656373689898215061008812883558217620058479563169271203916577897638138857036174794450145177286108424289319761373810981319776421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (231886257023425563082967479554661353232746266457199818075223839204107036854610571515372444200209287040084030757226897688377875005630850103458301584791830528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2550748827257681193912642275101274885560208931029197998827462231245177405400716286669096886202302157440924338329495874572156625061939351138041317432710135808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1944929025004967933779299414746691370045234217957939109665467797139069112330181177927910662021149434825597198376761304387471140780680 : Int) * 231886257023425563082967479554661353232746266457199818075223839204107036854610571515372444200209287040084030757226897688377875005630850103458301584791830528 + (29617841140699373105278229383299689226210113442513802495482694774066475720571152887460281677482422214692367900322719122689950673450465640869140625 : Int) * 5875651656373689898215061008812883558217620058479563169271203916577897638138857036174794450145177286108424289319761373810981319776421) * (2550748827257681193912642275101274885560208931029197998827462231245177405400716286669096886202302157440924338329495874572156625061939351138041317432710135808 : Int) = (-844336206067465694850572514893169604512353221373969190628337268259763529434096206533671147794379536409410805534730087077413656222005024920672197454171533765 : Int) * 5875651656373689898215061008812883558217620058479563169271203916577897638138857036174794450145177286108424289319761373810981319776421 * 231886257023425563082967479554661353232746266457199818075223839204107036854610571515372444200209287040084030757226897688377875005630850103458301584791830528 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G024082E0LogY * q11EdgeS002G024082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G024082E0LogY) * q11EdgeS002G024082E0LogP6) / ((1 : Rat) - (q11EdgeS002G024082E0LogY ^ 2))))) = N3.frac (-844336206067465694850572514893169604512353221373969190628337268259763529434096206533671147794379536409410805534730087077413656222005024920672197454171533765) (2550748827257681193912642275101274885560208931029197998827462231245177405400716286669096886202302157440924338329495874572156625061939351138041317432710135808) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2550748827257681193912642275101274885560208931029197998827462231245177405400716286669096886202302157440924338329495874572156625061939351138041317432710135808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (789663063646 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2550748827257681193912642275101274885560208931029197998827462231245177405400716286669096886202302157440924338329495874572156625061939351138041317432710135808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-844336206067465694850572514893169604512353221373969190628337268259763529434096206533671147794379536409410805534730087077413656222005024920672197454171533765 : Int) * 789663063646 + (1 : Int) * 2550748827257681193912642275101274885560208931029197998827462231245177405400716286669096886202302157440924338329495874572156625061939351138041317432710135808) * (2550748827257681193912642275101274885560208931029197998827462231245177405400716286669096886202302157440924338329495874572156625061939351138041317432710135808 : Int) = (-844336206064235521192100421700506659768993720232721089482465481853826130013136311161864167534899186828240138156047499246025442822063623876946546737124798917 : Int) * 2550748827257681193912642275101274885560208931029197998827462231245177405400716286669096886202302157440924338329495874572156625061939351138041317432710135808 * 789663063646 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G024082E0LogY * q11EdgeS002G024082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G024082E0LogY) * q11EdgeS002G024082E0LogP6) / ((1 : Rat) - (q11EdgeS002G024082E0LogY ^ 2))))) + ((q11EdgeS002G024082E0LogUp - q11EdgeS002G024082E0LogDown) / q11EdgeS002G024082E0LogDown)) = N3.frac (-844336206064235521192100421700506659768993720232721089482465481853826130013136311161864167534899186828240138156047499246025442822063623876946546737124798917) (2550748827257681193912642275101274885560208931029197998827462231245177405400716286669096886202302157440924338329495874572156625061939351138041317432710135808) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G024082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2550748827257681193912642275101274885560208931029197998827462231245177405400716286669096886202302157440924338329495874572156625061939351138041317432710135808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1216291822079506489712067735243451540737251725687598227895480266211117460918768065771625941373015478821241540112255036626890480547876048630734118191104000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-844336206064235521192100421700506659768993720232721089482465481853826130013136311161864167534899186828240138156047499246025442822063623876946546737124798917 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 2550748827257681193912642275101274885560208931029197998827462231245177405400716286669096886202302157440924338329495874572156625061939351138041317432710135808) * (1216291822079506489712067735243451540737251725687598227895480266211117460918768065771625941373015478821241540112255036626890480547876048630734118191104000000000000000000000 : Int) = (2126596864569907456152845307318227031042215076099509893715784386880860763672543559148132156454133556630870474071446618386962997859821517564650332037544679652299102539036791 : Int) * 2550748827257681193912642275101274885560208931029197998827462231245177405400716286669096886202302157440924338329495874572156625061939351138041317432710135808 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G024082E0LogY * q11EdgeS002G024082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G024082E0LogY) * q11EdgeS002G024082E0LogP6) / ((1 : Rat) - (q11EdgeS002G024082E0LogY ^ 2))))) + ((q11EdgeS002G024082E0LogUp - q11EdgeS002G024082E0LogDown) / q11EdgeS002G024082E0LogDown)) + ((q11EdgeS002G024082E0LogK : Rat) * L2.hi)) = N3.frac (2126596864569907456152845307318227031042215076099509893715784386880860763672543559148132156454133556630870474071446618386962997859821517564650332037544679652299102539036791) (1216291822079506489712067735243451540737251725687598227895480266211117460918768065771625941373015478821241540112255036626890480547876048630734118191104000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1216291822079506489712067735243451540737251725687598227895480266211117460918768065771625941373015478821241540112255036626890480547876048630734118191104000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1922415276825 : Int) * 1216291822079506489712067735243451540737251725687598227895480266211117460918768065771625941373015478821241540112255036626890480547876048630734118191104000000000000000000000 ≤ (2126596864257663670885248801203955373690868778385670161766046805580294911294220601194627653204102707486034407462768950716326435934835248813814739437984110532171365516494729 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 322981078570738527322899041632954723011694326950228957624990662493390082408289845709017566311492111442623306215423392288872991419525290235748362886443714817794460513992704 rfl
  have hInt115 : (2126596864257663670885248801203955373690868778385670161766046805580294911294220601194627653204102707486034407462768950716326435934835248813814739437984110532171365516494729 : Int) * 1099511627776 < ((1922415276825 : Int)+1) * 1216291822079506489712067735243451540737251725687598227895480266211117460918768065771625941373015478821241540112255036626890480547876048630734118191104000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 893310743508767962389168693610496817725557398737369270270489603717727378510478220062608375061523367378618233896831644338017489128350758394985755304660285182205539486007295 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G024082E0LogY * q11EdgeS002G024082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G024082E0LogY) * q11EdgeS002G024082E0LogP6) / ((1 : Rat) - (q11EdgeS002G024082E0LogY ^ 2))))) + ((q11EdgeS002G024082E0LogK : Rat) * L2.lo))) = N3.frac (1922415276825) 1099511627776 := root129_rdn_cert (1922415276825 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1216291822079506489712067735243451540737251725687598227895480266211117460918768065771625941373015478821241540112255036626890480547876048630734118191104000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1922415277108 : Int)-1) * 1216291822079506489712067735243451540737251725687598227895480266211117460918768065771625941373015478821241540112255036626890480547876048630734118191104000000000000000000000 < (2126596864569907456152845307318227031042215076099509893715784386880860763672543559148132156454133556630870474071446618386962997859821517564650332037544679652299102539036791 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 644359854664750613392964342019704779521738802287010922925855049329062579804637390298203364575328265432851382000279503747633837598324155669147728571723933520276655561506815 rfl
  have hInt119 : (2126596864569907456152845307318227031042215076099509893715784386880860763672543559148132156454133556630870474071446618386962997859821517564650332037544679652299102539036791 : Int) * 1099511627776 ≤ (1922415277108 : Int) * 1216291822079506489712067735243451540737251725687598227895480266211117460918768065771625941373015478821241540112255036626890480547876048630734118191104000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 571931967414755876319103393223746761215512923400587304969625216882054881114130675473422576797687213388390158111975532879256642949551892961586389619380066479723344438493184 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G024082E0LogY * q11EdgeS002G024082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G024082E0LogY) * q11EdgeS002G024082E0LogP6) / ((1 : Rat) - (q11EdgeS002G024082E0LogY ^ 2))))) + ((q11EdgeS002G024082E0LogUp - q11EdgeS002G024082E0LogDown) / q11EdgeS002G024082E0LogDown)) + ((q11EdgeS002G024082E0LogK : Rat) * L2.hi))) = N3.frac (1922415277108) 1099511627776 := root129_rup_cert (1922415277108 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G024082E0LogPositive.lo = N3.frac (1922415276825) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G024082E0LogPositive.hi = N3.frac (480603819277) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1922415276825 : Int) * 1099511627776 = (1922415276825 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G024082E0LogY * q11EdgeS002G024082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G024082E0LogY) * q11EdgeS002G024082E0LogP6) / ((1 : Rat) - (q11EdgeS002G024082E0LogY ^ 2))))) + ((q11EdgeS002G024082E0LogK : Rat) * L2.lo))) = q11EdgeS002G024082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1922415277108 : Int) * 274877906944 = (480603819277 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G024082E0LogY * q11EdgeS002G024082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G024082E0LogY) * q11EdgeS002G024082E0LogP6) / ((1 : Rat) - (q11EdgeS002G024082E0LogY ^ 2))))) + ((q11EdgeS002G024082E0LogUp - q11EdgeS002G024082E0LogDown) / q11EdgeS002G024082E0LogDown)) + ((q11EdgeS002G024082E0LogK : Rat) * L2.hi))) = q11EdgeS002G024082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G024082E0LogValue : QI := ⟨((1922415276825 : Rat) / 1099511627776), ((480603819277 : Rat) / 274877906944)⟩
theorem q11EdgeS002G024082E0LogValue_exact : logI q11EdgeS002G024082E0LogArgument = q11EdgeS002G024082E0LogValue := by
  refine q11LogI082_exact q11EdgeS002G024082E0LogArgument q11EdgeS002G024082E0LogK q11EdgeS002G024082E0LogPositive q11EdgeS002G024082E0LogValue q11EdgeS002G024082E0LogK_exact q11EdgeS002G024082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082E0LogArgument = N3.frac (14549828766414691254799550503500304538401) (2532362637831237526480028559360025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2532362637831237526480028559360025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2532362637831237526480028559360024999999 rfl
  have hInt7 : (0 : Int) * 2532362637831237526480028559360025000000 < (14549828766414691254799550503500304538401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14549828766414691254799550503500304538400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G024082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G024082E0LogPositive.lo = N3.frac (1922415276825) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G024082E0LogPositive.hi = N3.frac (480603819277) (274877906944) := rfl
  have hBridge11 : q11EdgeS002G024082E0LogValue.lo = N3.frac (1922415276825) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G024082E0LogValue.hi = N3.frac (480603819277) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1922415276825 : Int) * 1099511627776 = (1922415276825 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G024082E0LogPositive.lo = q11EdgeS002G024082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (480603819277 : Int) * 274877906944 = (480603819277 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS002G024082E0LogPositive.hi = q11EdgeS002G024082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G024082E0AtanMagnitude : Rat := ((120271547618461949201 : Rat) / 9196934265000000000)
def q11EdgeS002G024082E0AtanReduced : Rat := ((9196934265000000000 : Rat) / 120271547618461949201)
def q11EdgeS002G024082E0AtanRatio : Rat := ((9196934265000000000 : Rat) / 120271547618461949201)
def q11EdgeS002G024082E0AtanDown : Rat := ((84077542565 : Rat) / 1099511627776)
def q11EdgeS002G024082E0AtanUp : Rat := ((42038771283 : Rat) / 549755813888)
def q11EdgeS002G024082E0AtanIndex : Nat := 0
theorem q11EdgeS002G024082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G024082E0AtanArgument = q11EdgeS002G024082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS002G024082E0AtanArgument = N3.frac (120271547618461949201) (9196934265000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (9196934265000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9196934264999999999 rfl
  have hInt5 : (0 : Int) * 9196934265000000000 ≤ (120271547618461949201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 120271547618461949201 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G024082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G024082E0AtanMagnitude = N3.frac (120271547618461949201) (9196934265000000000) := rfl
  have hInt8 : (9196934265000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9196934265000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (120271547618461949201 : Int) * 9196934265000000000 = (120271547618461949201 : Int) * 9196934265000000000 := rfl
  have hBridge11 : q11EdgeS002G024082E0AtanArgument = q11EdgeS002G024082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G024082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS002G024082E0AtanMagnitude = q11EdgeS002G024082E0AtanReduced := by
  have hBridge1 : q11EdgeS002G024082E0AtanMagnitude = N3.frac (120271547618461949201) (9196934265000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (9196934265000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9196934264999999999 rfl
  have hInt5 : (1 : Int) * 9196934265000000000 < (120271547618461949201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 111074613353461949200 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G024082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (9196934265000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (120271547618461949201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (120271547618461949201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 9196934265000000000 * (120271547618461949201 : Int) = (9196934265000000000 : Int) * 1 * (120271547618461949201 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G024082E0AtanMagnitude) = N3.frac (9196934265000000000) (120271547618461949201) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G024082E0AtanReduced = N3.frac (9196934265000000000) (120271547618461949201) := rfl
  have hInt14 : (120271547618461949201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (120271547618461949201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9196934265000000000 : Int) * 120271547618461949201 = (9196934265000000000 : Int) * 120271547618461949201 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G024082E0AtanMagnitude) = q11EdgeS002G024082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G024082E0AtanIndex_exact : atIdx q11EdgeS002G024082E0AtanReduced = q11EdgeS002G024082E0AtanIndex := by
  have hBridge1 : q11EdgeS002G024082E0AtanReduced = N3.frac (9196934265000000000) (120271547618461949201) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (120271547618461949201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 120271547618461949200 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (9196934265000000000 : Int) * 8 < (1 : Int) * 120271547618461949201 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46696073498461949200 rfl
  have hBridge13 : q11EdgeS002G024082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G024082E0AtanIndex]
theorem q11EdgeS002G024082E0AtanRatio_exact : (q11EdgeS002G024082E0AtanReduced - (q11EdgeS002G024082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS002G024082E0AtanReduced * ((q11EdgeS002G024082E0AtanIndex : Rat) / 4)) = q11EdgeS002G024082E0AtanRatio := by
  have hBridge1 : q11EdgeS002G024082E0AtanReduced = N3.frac (9196934265000000000) (120271547618461949201) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G024082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G024082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G024082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G024082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (120271547618461949201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (120271547618461949201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((9196934265000000000 : Int) * 1 - (0 : Int) * 120271547618461949201) * (120271547618461949201 : Int) = (9196934265000000000 : Int) * 120271547618461949201 * 1 := rfl
  have hBridge16 : (q11EdgeS002G024082E0AtanReduced - ((q11EdgeS002G024082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (9196934265000000000) (120271547618461949201) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (120271547618461949201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9196934265000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 120271547618461949201 * 1 := rfl
  have hBridge22 : (q11EdgeS002G024082E0AtanReduced * ((q11EdgeS002G024082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G024082E0AtanReduced * ((q11EdgeS002G024082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (120271547618461949201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (120271547618461949201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (9196934265000000000 : Int) * 1 * (120271547618461949201 : Int) = (9196934265000000000 : Int) * 120271547618461949201 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G024082E0AtanReduced - ((q11EdgeS002G024082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G024082E0AtanReduced * ((q11EdgeS002G024082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (9196934265000000000) (120271547618461949201) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G024082E0AtanRatio = N3.frac (9196934265000000000) (120271547618461949201) := rfl
  have hInt35 : (120271547618461949201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (120271547618461949201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (9196934265000000000 : Int) * 120271547618461949201 = (9196934265000000000 : Int) * 120271547618461949201 := rfl
  have hBridge38 : ((q11EdgeS002G024082E0AtanReduced - ((q11EdgeS002G024082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G024082E0AtanReduced * ((q11EdgeS002G024082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G024082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G024082E0AtanDown_exact : rdn q11EdgeS002G024082E0AtanRatio = q11EdgeS002G024082E0AtanDown := by
  have hBridge1 : q11EdgeS002G024082E0AtanRatio = N3.frac (9196934265000000000) (120271547618461949201) := rfl
  have hInt2 : 0 < (120271547618461949201 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (84077542565 : Int) * 120271547618461949201 ≤ (9196934265000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9361230860054759435 rfl
  have hInt4 : (9196934265000000000 : Int) * 1099511627776 < ((84077542565 : Int)+1) * 120271547618461949201 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 110910316758407189765 rfl
  have hBridge5 : (rdn q11EdgeS002G024082E0AtanRatio) = N3.frac (84077542565) 1099511627776 := root129_rdn_cert (84077542565 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G024082E0AtanDown = N3.frac (84077542565) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (84077542565 : Int) * 1099511627776 = (84077542565 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G024082E0AtanRatio) = q11EdgeS002G024082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G024082E0AtanUp_exact : rup q11EdgeS002G024082E0AtanRatio = q11EdgeS002G024082E0AtanUp := by
  have hBridge1 : q11EdgeS002G024082E0AtanRatio = N3.frac (9196934265000000000) (120271547618461949201) := rfl
  have hInt2 : 0 < (120271547618461949201 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((84077542566 : Int)-1) * 120271547618461949201 < (9196934265000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9361230860054759434 rfl
  have hInt4 : (9196934265000000000 : Int) * 1099511627776 ≤ (84077542566 : Int) * 120271547618461949201 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 110910316758407189766 rfl
  have hBridge5 : (rup q11EdgeS002G024082E0AtanRatio) = N3.frac (84077542566) 1099511627776 := root129_rup_cert (84077542566 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G024082E0AtanUp = N3.frac (42038771283) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (84077542566 : Int) * 549755813888 = (42038771283 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G024082E0AtanRatio) = q11EdgeS002G024082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G024082E0AtanH0 : Rat := ((1786023398941445730024934881276682199075879778233698565825629519891122335785025000427256166813494148585551232628131337369593 : Rat) / (693 * 2 ^ 400))
def q11EdgeS002G024082E0AtanH1 : Rat := ((491689102633740680268711410853403214493991841119268256750888928938544219481151557882600686269829471 : Rat) / (693 * 2 ^ 320))
def q11EdgeS002G024082E0AtanH2 : Rat := ((1219334118295690936853840808995879435734981236533225463119291649894410750893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G024082E0AtanH3 : Rat := ((144033773156463975220481749479662539278424081086799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G024082E0AtanH4 : Rat := ((13234562717286996440754911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G024082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G024082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G024082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G024082E0AtanP1 : Rat := ((7069033163769386779225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G024082E0AtanP2 : Rat := ((49971229870471425884622524893396218891600625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G024082E0AtanP3 : Rat := ((353248281188705907626247364501973931926149423601328579273747015625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G024082E0AtanP4 : Rat := ((2497123814767495679394502821620091528594773061970696123326508504763777477824174500390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G024082E0AtanP5 : Rat := ((17652251060629750141268965198917940126828270481265144466310051718834062243436359949468020058996791473134765625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G024082E0AtanP6 : Rat := ((124784348162775036002643263555251228361041555447249067468589422044871759905054721984495116882776519139514517647481522313593994140625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G024082E0AtanH6_exact : hsum (-q11EdgeS002G024082E0AtanDown ^ 2) 6 0 = q11EdgeS002G024082E0AtanH6 := by
  have hBridge1 : q11EdgeS002G024082E0AtanDown = N3.frac (84077542565) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (84077542565 : Int) * (84077542565 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7069033163769386779225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G024082E0AtanDown * q11EdgeS002G024082E0AtanDown) = N3.frac (7069033163769386779225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082E0AtanDown ^ 2) = (q11EdgeS002G024082E0AtanDown * q11EdgeS002G024082E0AtanDown) := pow_two q11EdgeS002G024082E0AtanDown
  have hBridge8 : (q11EdgeS002G024082E0AtanDown ^ 2) = N3.frac (7069033163769386779225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082E0AtanDown ^ 2)) = N3.frac (-7069033163769386779225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7069033163769386779225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G024082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G024082E0AtanH5_exact : hsum (-q11EdgeS002G024082E0AtanDown ^ 2) 5 1 = q11EdgeS002G024082E0AtanH5 := by
  have hBridge1 : q11EdgeS002G024082E0AtanDown = N3.frac (84077542565) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (84077542565 : Int) * (84077542565 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7069033163769386779225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G024082E0AtanDown * q11EdgeS002G024082E0AtanDown) = N3.frac (7069033163769386779225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082E0AtanDown ^ 2) = (q11EdgeS002G024082E0AtanDown * q11EdgeS002G024082E0AtanDown) := pow_two q11EdgeS002G024082E0AtanDown
  have hBridge8 : (q11EdgeS002G024082E0AtanDown ^ 2) = N3.frac (7069033163769386779225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082E0AtanDown ^ 2)) = N3.frac (-7069033163769386779225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7069033163769386779225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-7069033163769386779225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G024082E0AtanDown ^ 2)) * q11EdgeS002G024082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G024082E0AtanDown ^ 2)) * q11EdgeS002G024082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G024082E0AtanDown ^ 2)) * q11EdgeS002G024082E0AtanH6)) = q11EdgeS002G024082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082E0AtanDown ^ 2) 5 0 q11EdgeS002G024082E0AtanH6 q11EdgeS002G024082E0AtanH5 q11EdgeS002G024082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_80366fa3eac3d030 : q11EdgeS002G024082E0AtanH4 = N3.frac (13234562717286996440754911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G024082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082E0AtanH4_exact : hsum (-q11EdgeS002G024082E0AtanDown ^ 2) 4 2 = q11EdgeS002G024082E0AtanH4 := by
  have hBridge1 : q11EdgeS002G024082E0AtanDown = N3.frac (84077542565) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (84077542565 : Int) * (84077542565 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7069033163769386779225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G024082E0AtanDown * q11EdgeS002G024082E0AtanDown) = N3.frac (7069033163769386779225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082E0AtanDown ^ 2) = (q11EdgeS002G024082E0AtanDown * q11EdgeS002G024082E0AtanDown) := pow_two q11EdgeS002G024082E0AtanDown
  have hBridge8 : (q11EdgeS002G024082E0AtanDown ^ 2) = N3.frac (7069033163769386779225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082E0AtanDown ^ 2)) = N3.frac (-7069033163769386779225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7069033163769386779225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082E0AtanH4 = N3.frac (13234562717286996440754911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_80366fa3eac3d030
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7069033163769386779225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-7069033163769386779225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G024082E0AtanDown ^ 2)) * q11EdgeS002G024082E0AtanH5) = N3.frac (-7069033163769386779225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-7069033163769386779225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13234562717286996440754911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G024082E0AtanDown ^ 2)) * q11EdgeS002G024082E0AtanH5)) = N3.frac (13234562717286996440754911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13234562717286996440754911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13234562717286996440754911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G024082E0AtanDown ^ 2)) * q11EdgeS002G024082E0AtanH5)) = q11EdgeS002G024082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082E0AtanDown ^ 2) 4 1 q11EdgeS002G024082E0AtanH5 q11EdgeS002G024082E0AtanH4 q11EdgeS002G024082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7fc351ff2b66acd5 : q11EdgeS002G024082E0AtanH3 = N3.frac (144033773156463975220481749479662539278424081086799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G024082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082E0AtanH3_exact : hsum (-q11EdgeS002G024082E0AtanDown ^ 2) 3 3 = q11EdgeS002G024082E0AtanH3 := by
  have hBridge1 : q11EdgeS002G024082E0AtanDown = N3.frac (84077542565) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (84077542565 : Int) * (84077542565 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7069033163769386779225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G024082E0AtanDown * q11EdgeS002G024082E0AtanDown) = N3.frac (7069033163769386779225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082E0AtanDown ^ 2) = (q11EdgeS002G024082E0AtanDown * q11EdgeS002G024082E0AtanDown) := pow_two q11EdgeS002G024082E0AtanDown
  have hBridge8 : (q11EdgeS002G024082E0AtanDown ^ 2) = N3.frac (7069033163769386779225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082E0AtanDown ^ 2)) = N3.frac (-7069033163769386779225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7069033163769386779225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082E0AtanH3 = N3.frac (144033773156463975220481749479662539278424081086799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7fc351ff2b66acd5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082E0AtanH4 = N3.frac (13234562717286996440754911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_80366fa3eac3d030
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-7069033163769386779225 : Int) * (13234562717286996440754911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-93555562756487668811864137035639952501891523975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G024082E0AtanDown ^ 2)) * q11EdgeS002G024082E0AtanH4) = N3.frac (-93555562756487668811864137035639952501891523975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-93555562756487668811864137035639952501891523975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144033773156463975220481749479662539278424081086799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G024082E0AtanDown ^ 2)) * q11EdgeS002G024082E0AtanH4)) = N3.frac (144033773156463975220481749479662539278424081086799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144033773156463975220481749479662539278424081086799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144033773156463975220481749479662539278424081086799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G024082E0AtanDown ^ 2)) * q11EdgeS002G024082E0AtanH4)) = q11EdgeS002G024082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082E0AtanDown ^ 2) 3 2 q11EdgeS002G024082E0AtanH4 q11EdgeS002G024082E0AtanH3 q11EdgeS002G024082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d47b36df1ebe63ca : q11EdgeS002G024082E0AtanH2 = N3.frac (1219334118295690936853840808995879435734981236533225463119291649894410750893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G024082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082E0AtanH2_exact : hsum (-q11EdgeS002G024082E0AtanDown ^ 2) 2 4 = q11EdgeS002G024082E0AtanH2 := by
  have hBridge1 : q11EdgeS002G024082E0AtanDown = N3.frac (84077542565) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (84077542565 : Int) * (84077542565 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7069033163769386779225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G024082E0AtanDown * q11EdgeS002G024082E0AtanDown) = N3.frac (7069033163769386779225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082E0AtanDown ^ 2) = (q11EdgeS002G024082E0AtanDown * q11EdgeS002G024082E0AtanDown) := pow_two q11EdgeS002G024082E0AtanDown
  have hBridge8 : (q11EdgeS002G024082E0AtanDown ^ 2) = N3.frac (7069033163769386779225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082E0AtanDown ^ 2)) = N3.frac (-7069033163769386779225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7069033163769386779225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082E0AtanH2 = N3.frac (1219334118295690936853840808995879435734981236533225463119291649894410750893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d47b36df1ebe63ca
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082E0AtanH3 = N3.frac (144033773156463975220481749479662539278424081086799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7fc351ff2b66acd5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-7069033163769386779225 : Int) * (144033773156463975220481749479662539278424081086799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1018179519145880709476871803792619146693020800315694971796289520274950775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G024082E0AtanDown ^ 2)) * q11EdgeS002G024082E0AtanH3) = N3.frac (-1018179519145880709476871803792619146693020800315694971796289520274950775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1018179519145880709476871803792619146693020800315694971796289520274950775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1219334118295690936853840808995879435734981236533225463119291649894410750893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G024082E0AtanDown ^ 2)) * q11EdgeS002G024082E0AtanH3)) = N3.frac (1219334118295690936853840808995879435734981236533225463119291649894410750893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1219334118295690936853840808995879435734981236533225463119291649894410750893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1219334118295690936853840808995879435734981236533225463119291649894410750893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G024082E0AtanDown ^ 2)) * q11EdgeS002G024082E0AtanH3)) = q11EdgeS002G024082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082E0AtanDown ^ 2) 2 3 q11EdgeS002G024082E0AtanH3 q11EdgeS002G024082E0AtanH2 q11EdgeS002G024082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e9cfadc7236727cd : q11EdgeS002G024082E0AtanH1 = N3.frac (491689102633740680268711410853403214493991841119268256750888928938544219481151557882600686269829471) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G024082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082E0AtanH1_exact : hsum (-q11EdgeS002G024082E0AtanDown ^ 2) 1 5 = q11EdgeS002G024082E0AtanH1 := by
  have hBridge1 : q11EdgeS002G024082E0AtanDown = N3.frac (84077542565) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (84077542565 : Int) * (84077542565 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7069033163769386779225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G024082E0AtanDown * q11EdgeS002G024082E0AtanDown) = N3.frac (7069033163769386779225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082E0AtanDown ^ 2) = (q11EdgeS002G024082E0AtanDown * q11EdgeS002G024082E0AtanDown) := pow_two q11EdgeS002G024082E0AtanDown
  have hBridge8 : (q11EdgeS002G024082E0AtanDown ^ 2) = N3.frac (7069033163769386779225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082E0AtanDown ^ 2)) = N3.frac (-7069033163769386779225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7069033163769386779225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082E0AtanH1 = N3.frac (491689102633740680268711410853403214493991841119268256750888928938544219481151557882600686269829471) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e9cfadc7236727cd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082E0AtanH2 = N3.frac (1219334118295690936853840808995879435734981236533225463119291649894410750893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d47b36df1ebe63ca
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-7069033163769386779225 : Int) * (1219334118295690936853840808995879435734981236533225463119291649894410750893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-1723902663989548764538603271763323979232903545118533106877682468388537174176409172703555812519585 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G024082E0AtanDown ^ 2)) * q11EdgeS002G024082E0AtanH2) = N3.frac (-1723902663989548764538603271763323979232903545118533106877682468388537174176409172703555812519585) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-1723902663989548764538603271763323979232903545118533106877682468388537174176409172703555812519585 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (491689102633740680268711410853403214493991841119268256750888928938544219481151557882600686269829471 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G024082E0AtanDown ^ 2)) * q11EdgeS002G024082E0AtanH2)) = N3.frac (491689102633740680268711410853403214493991841119268256750888928938544219481151557882600686269829471) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (491689102633740680268711410853403214493991841119268256750888928938544219481151557882600686269829471 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (491689102633740680268711410853403214493991841119268256750888928938544219481151557882600686269829471 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G024082E0AtanDown ^ 2)) * q11EdgeS002G024082E0AtanH2)) = q11EdgeS002G024082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082E0AtanDown ^ 2) 1 4 q11EdgeS002G024082E0AtanH2 q11EdgeS002G024082E0AtanH1 q11EdgeS002G024082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5463281ccad9f813 : q11EdgeS002G024082E0AtanH0 = N3.frac (1786023398941445730024934881276682199075879778233698565825629519891122335785025000427256166813494148585551232628131337369593) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G024082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082E0AtanH0_exact : hsum (-q11EdgeS002G024082E0AtanDown ^ 2) 0 6 = q11EdgeS002G024082E0AtanH0 := by
  have hBridge1 : q11EdgeS002G024082E0AtanDown = N3.frac (84077542565) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (84077542565 : Int) * (84077542565 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7069033163769386779225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G024082E0AtanDown * q11EdgeS002G024082E0AtanDown) = N3.frac (7069033163769386779225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082E0AtanDown ^ 2) = (q11EdgeS002G024082E0AtanDown * q11EdgeS002G024082E0AtanDown) := pow_two q11EdgeS002G024082E0AtanDown
  have hBridge8 : (q11EdgeS002G024082E0AtanDown ^ 2) = N3.frac (7069033163769386779225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082E0AtanDown ^ 2)) = N3.frac (-7069033163769386779225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7069033163769386779225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082E0AtanH0 = N3.frac (1786023398941445730024934881276682199075879778233698565825629519891122335785025000427256166813494148585551232628131337369593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5463281ccad9f813
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082E0AtanH1 = N3.frac (491689102633740680268711410853403214493991841119268256750888928938544219481151557882600686269829471) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e9cfadc7236727cd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-7069033163769386779225 : Int) * (491689102633740680268711410853403214493991841119268256750888928938544219481151557882600686269829471 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-3475766572781922606617104921405029834606336196953328566017414191546466272645947451088063009641368599529665548982675539975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G024082E0AtanDown ^ 2)) * q11EdgeS002G024082E0AtanH1) = N3.frac (-3475766572781922606617104921405029834606336196953328566017414191546466272645947451088063009641368599529665548982675539975) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-3475766572781922606617104921405029834606336196953328566017414191546466272645947451088063009641368599529665548982675539975 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1786023398941445730024934881276682199075879778233698565825629519891122335785025000427256166813494148585551232628131337369593 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G024082E0AtanDown ^ 2)) * q11EdgeS002G024082E0AtanH1)) = N3.frac (1786023398941445730024934881276682199075879778233698565825629519891122335785025000427256166813494148585551232628131337369593) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1786023398941445730024934881276682199075879778233698565825629519891122335785025000427256166813494148585551232628131337369593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1786023398941445730024934881276682199075879778233698565825629519891122335785025000427256166813494148585551232628131337369593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G024082E0AtanDown ^ 2)) * q11EdgeS002G024082E0AtanH1)) = q11EdgeS002G024082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082E0AtanDown ^ 2) 0 5 q11EdgeS002G024082E0AtanH1 q11EdgeS002G024082E0AtanH0 q11EdgeS002G024082E0AtanH1_exact hBridge33
theorem q11EdgeS002G024082E0AtanP0_exact : (q11EdgeS002G024082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G024082E0AtanP0 := by
  have hBridge1 : q11EdgeS002G024082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G024082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_20dc2290999610f4 : q11EdgeS002G024082E0AtanP1 = N3.frac (7069033163769386779225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G024082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082E0AtanP1_exact : (q11EdgeS002G024082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G024082E0AtanP1 := by
  have hBridge1 : q11EdgeS002G024082E0AtanP1 = N3.frac (7069033163769386779225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_20dc2290999610f4
  have hBridge2 : q11EdgeS002G024082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G024082E0AtanDown = N3.frac (84077542565) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (84077542565 : Int) * (84077542565 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7069033163769386779225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G024082E0AtanDown * q11EdgeS002G024082E0AtanDown) = N3.frac (7069033163769386779225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082E0AtanDown ^ 2) = (q11EdgeS002G024082E0AtanDown * q11EdgeS002G024082E0AtanDown) := pow_two q11EdgeS002G024082E0AtanDown
  have hBridge10 : (q11EdgeS002G024082E0AtanDown ^ 2) = N3.frac (7069033163769386779225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7069033163769386779225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7069033163769386779225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082E0AtanP0 * (q11EdgeS002G024082E0AtanDown ^ 2)) = N3.frac (7069033163769386779225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7069033163769386779225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (7069033163769386779225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082E0AtanP0 * (q11EdgeS002G024082E0AtanDown ^ 2)) = q11EdgeS002G024082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082E0AtanDown ^ 2) 0 q11EdgeS002G024082E0AtanP0 q11EdgeS002G024082E0AtanP1 q11EdgeS002G024082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_63da0e6ad5f63a0a : q11EdgeS002G024082E0AtanP2 = N3.frac (49971229870471425884622524893396218891600625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G024082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082E0AtanP2_exact : (q11EdgeS002G024082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G024082E0AtanP2 := by
  have hBridge1 : q11EdgeS002G024082E0AtanP2 = N3.frac (49971229870471425884622524893396218891600625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_63da0e6ad5f63a0a
  have hBridge2 : q11EdgeS002G024082E0AtanP1 = N3.frac (7069033163769386779225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_20dc2290999610f4
  have hBridge3 : q11EdgeS002G024082E0AtanDown = N3.frac (84077542565) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (84077542565 : Int) * (84077542565 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7069033163769386779225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G024082E0AtanDown * q11EdgeS002G024082E0AtanDown) = N3.frac (7069033163769386779225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082E0AtanDown ^ 2) = (q11EdgeS002G024082E0AtanDown * q11EdgeS002G024082E0AtanDown) := pow_two q11EdgeS002G024082E0AtanDown
  have hBridge10 : (q11EdgeS002G024082E0AtanDown ^ 2) = N3.frac (7069033163769386779225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7069033163769386779225 : Int) * (7069033163769386779225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (49971229870471425884622524893396218891600625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082E0AtanP1 * (q11EdgeS002G024082E0AtanDown ^ 2)) = N3.frac (49971229870471425884622524893396218891600625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (49971229870471425884622524893396218891600625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (49971229870471425884622524893396218891600625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082E0AtanP1 * (q11EdgeS002G024082E0AtanDown ^ 2)) = q11EdgeS002G024082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082E0AtanDown ^ 2) 1 q11EdgeS002G024082E0AtanP1 q11EdgeS002G024082E0AtanP2 q11EdgeS002G024082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_bcd7c2030af4f25a : q11EdgeS002G024082E0AtanP3 = N3.frac (353248281188705907626247364501973931926149423601328579273747015625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G024082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082E0AtanP3_exact : (q11EdgeS002G024082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G024082E0AtanP3 := by
  have hBridge1 : q11EdgeS002G024082E0AtanP3 = N3.frac (353248281188705907626247364501973931926149423601328579273747015625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bcd7c2030af4f25a
  have hBridge2 : q11EdgeS002G024082E0AtanP2 = N3.frac (49971229870471425884622524893396218891600625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_63da0e6ad5f63a0a
  have hBridge3 : q11EdgeS002G024082E0AtanDown = N3.frac (84077542565) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (84077542565 : Int) * (84077542565 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7069033163769386779225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G024082E0AtanDown * q11EdgeS002G024082E0AtanDown) = N3.frac (7069033163769386779225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082E0AtanDown ^ 2) = (q11EdgeS002G024082E0AtanDown * q11EdgeS002G024082E0AtanDown) := pow_two q11EdgeS002G024082E0AtanDown
  have hBridge10 : (q11EdgeS002G024082E0AtanDown ^ 2) = N3.frac (7069033163769386779225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (49971229870471425884622524893396218891600625 : Int) * (7069033163769386779225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (353248281188705907626247364501973931926149423601328579273747015625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082E0AtanP2 * (q11EdgeS002G024082E0AtanDown ^ 2)) = N3.frac (353248281188705907626247364501973931926149423601328579273747015625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (353248281188705907626247364501973931926149423601328579273747015625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (353248281188705907626247364501973931926149423601328579273747015625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082E0AtanP2 * (q11EdgeS002G024082E0AtanDown ^ 2)) = q11EdgeS002G024082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082E0AtanDown ^ 2) 2 q11EdgeS002G024082E0AtanP2 q11EdgeS002G024082E0AtanP3 q11EdgeS002G024082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b16f0de0979769e7 : q11EdgeS002G024082E0AtanP4 = N3.frac (2497123814767495679394502821620091528594773061970696123326508504763777477824174500390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G024082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082E0AtanP4_exact : (q11EdgeS002G024082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G024082E0AtanP4 := by
  have hBridge1 : q11EdgeS002G024082E0AtanP4 = N3.frac (2497123814767495679394502821620091528594773061970696123326508504763777477824174500390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b16f0de0979769e7
  have hBridge2 : q11EdgeS002G024082E0AtanP3 = N3.frac (353248281188705907626247364501973931926149423601328579273747015625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bcd7c2030af4f25a
  have hBridge3 : q11EdgeS002G024082E0AtanDown = N3.frac (84077542565) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (84077542565 : Int) * (84077542565 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7069033163769386779225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G024082E0AtanDown * q11EdgeS002G024082E0AtanDown) = N3.frac (7069033163769386779225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082E0AtanDown ^ 2) = (q11EdgeS002G024082E0AtanDown * q11EdgeS002G024082E0AtanDown) := pow_two q11EdgeS002G024082E0AtanDown
  have hBridge10 : (q11EdgeS002G024082E0AtanDown ^ 2) = N3.frac (7069033163769386779225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (353248281188705907626247364501973931926149423601328579273747015625 : Int) * (7069033163769386779225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2497123814767495679394502821620091528594773061970696123326508504763777477824174500390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082E0AtanP3 * (q11EdgeS002G024082E0AtanDown ^ 2)) = N3.frac (2497123814767495679394502821620091528594773061970696123326508504763777477824174500390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2497123814767495679394502821620091528594773061970696123326508504763777477824174500390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2497123814767495679394502821620091528594773061970696123326508504763777477824174500390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082E0AtanP3 * (q11EdgeS002G024082E0AtanDown ^ 2)) = q11EdgeS002G024082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082E0AtanDown ^ 2) 3 q11EdgeS002G024082E0AtanP3 q11EdgeS002G024082E0AtanP4 q11EdgeS002G024082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c5194bca3d6a24a3 : q11EdgeS002G024082E0AtanP5 = N3.frac (17652251060629750141268965198917940126828270481265144466310051718834062243436359949468020058996791473134765625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G024082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082E0AtanP5_exact : (q11EdgeS002G024082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G024082E0AtanP5 := by
  have hBridge1 : q11EdgeS002G024082E0AtanP5 = N3.frac (17652251060629750141268965198917940126828270481265144466310051718834062243436359949468020058996791473134765625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c5194bca3d6a24a3
  have hBridge2 : q11EdgeS002G024082E0AtanP4 = N3.frac (2497123814767495679394502821620091528594773061970696123326508504763777477824174500390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b16f0de0979769e7
  have hBridge3 : q11EdgeS002G024082E0AtanDown = N3.frac (84077542565) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (84077542565 : Int) * (84077542565 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7069033163769386779225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G024082E0AtanDown * q11EdgeS002G024082E0AtanDown) = N3.frac (7069033163769386779225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082E0AtanDown ^ 2) = (q11EdgeS002G024082E0AtanDown * q11EdgeS002G024082E0AtanDown) := pow_two q11EdgeS002G024082E0AtanDown
  have hBridge10 : (q11EdgeS002G024082E0AtanDown ^ 2) = N3.frac (7069033163769386779225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2497123814767495679394502821620091528594773061970696123326508504763777477824174500390625 : Int) * (7069033163769386779225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (17652251060629750141268965198917940126828270481265144466310051718834062243436359949468020058996791473134765625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082E0AtanP4 * (q11EdgeS002G024082E0AtanDown ^ 2)) = N3.frac (17652251060629750141268965198917940126828270481265144466310051718834062243436359949468020058996791473134765625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17652251060629750141268965198917940126828270481265144466310051718834062243436359949468020058996791473134765625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (17652251060629750141268965198917940126828270481265144466310051718834062243436359949468020058996791473134765625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082E0AtanP4 * (q11EdgeS002G024082E0AtanDown ^ 2)) = q11EdgeS002G024082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082E0AtanDown ^ 2) 4 q11EdgeS002G024082E0AtanP4 q11EdgeS002G024082E0AtanP5 q11EdgeS002G024082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_25cf0d408f028cac : q11EdgeS002G024082E0AtanP6 = N3.frac (124784348162775036002643263555251228361041555447249067468589422044871759905054721984495116882776519139514517647481522313593994140625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G024082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082E0AtanP6_exact : (q11EdgeS002G024082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G024082E0AtanP6 := by
  have hBridge1 : q11EdgeS002G024082E0AtanP6 = N3.frac (124784348162775036002643263555251228361041555447249067468589422044871759905054721984495116882776519139514517647481522313593994140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_25cf0d408f028cac
  have hBridge2 : q11EdgeS002G024082E0AtanP5 = N3.frac (17652251060629750141268965198917940126828270481265144466310051718834062243436359949468020058996791473134765625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c5194bca3d6a24a3
  have hBridge3 : q11EdgeS002G024082E0AtanDown = N3.frac (84077542565) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (84077542565 : Int) * (84077542565 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7069033163769386779225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G024082E0AtanDown * q11EdgeS002G024082E0AtanDown) = N3.frac (7069033163769386779225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082E0AtanDown ^ 2) = (q11EdgeS002G024082E0AtanDown * q11EdgeS002G024082E0AtanDown) := pow_two q11EdgeS002G024082E0AtanDown
  have hBridge10 : (q11EdgeS002G024082E0AtanDown ^ 2) = N3.frac (7069033163769386779225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17652251060629750141268965198917940126828270481265144466310051718834062243436359949468020058996791473134765625 : Int) * (7069033163769386779225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (124784348162775036002643263555251228361041555447249067468589422044871759905054721984495116882776519139514517647481522313593994140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082E0AtanP5 * (q11EdgeS002G024082E0AtanDown ^ 2)) = N3.frac (124784348162775036002643263555251228361041555447249067468589422044871759905054721984495116882776519139514517647481522313593994140625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (124784348162775036002643263555251228361041555447249067468589422044871759905054721984495116882776519139514517647481522313593994140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (124784348162775036002643263555251228361041555447249067468589422044871759905054721984495116882776519139514517647481522313593994140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082E0AtanP5 * (q11EdgeS002G024082E0AtanDown ^ 2)) = q11EdgeS002G024082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082E0AtanDown ^ 2) 5 q11EdgeS002G024082E0AtanP5 q11EdgeS002G024082E0AtanP6 q11EdgeS002G024082E0AtanP5_exact hBridge19
def q11EdgeS002G024082E0AtanSeries : QI := ⟨((2359989981487216173643148670975073935699013675286184813559911080980197056370074253105919939069772969485742052882163296311436415442396139870336715701475010435335 : Rat) / (9009 * 2 ^ 520)), ((2359989981515354547636968369663317057004191801462331100720280074027327195600469653327207677347899186770672260412306199539586052725962548547331618511819398162169 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS002G024082E0AtanShifted : QI := ⟨((2359989981487216173643148670975073935699013675286184813559911080980197056370074253105919939069772969485742052882163296311436415442396139870336715701475010435335 : Rat) / (9009 * 2 ^ 520)), ((2359989981515354547636968369663317057004191801462331100720280074027327195600469653327207677347899186770672260412306199539586052725962548547331618511819398162169 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS002G024082E0AtanPositive : QI := ⟨((4407208412457373953824014924450097946905353744806350378418655243675117989972332552608893919285089013307029249056124059019948479359993508796679198370044411580870503080950686807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4407208412460057438297093852824248678813280112272652960768081498862592024788452910454276050349141588010137136041611092238582683600495011434746060741972436429532183164434062249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G024082E0AtanValue : QI := ⟨((1643194588473 : Rat) / 1099511627776), ((1643194588475 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_2a64f72039212201 : q11EdgeS002G024082E0AtanSeries.lo = N3.frac (2359989981487216173643148670975073935699013675286184813559911080980197056370074253105919939069772969485742052882163296311436415442396139870336715701475010435335) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G024082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_458ea8b01ecc4618 : q11EdgeS002G024082E0AtanSeries.hi = N3.frac (2359989981515354547636968369663317057004191801462331100720280074027327195600469653327207677347899186770672260412306199539586052725962548547331618511819398162169) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G024082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082E0AtanSeries_exact : atser q11EdgeS002G024082E0AtanRatio = q11EdgeS002G024082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G024082E0AtanRatio q11EdgeS002G024082E0AtanDown q11EdgeS002G024082E0AtanUp q11EdgeS002G024082E0AtanH0 q11EdgeS002G024082E0AtanP6 q11EdgeS002G024082E0AtanSeries
    q11EdgeS002G024082E0AtanDown_exact q11EdgeS002G024082E0AtanUp_exact q11EdgeS002G024082E0AtanH0_exact q11EdgeS002G024082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082E0AtanDown = N3.frac (84077542565) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G024082E0AtanUp = N3.frac (42038771283) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G024082E0AtanH0 = N3.frac (1786023398941445730024934881276682199075879778233698565825629519891122335785025000427256166813494148585551232628131337369593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5463281ccad9f813
  have hBridge7 : q11EdgeS002G024082E0AtanP6 = N3.frac (124784348162775036002643263555251228361041555447249067468589422044871759905054721984495116882776519139514517647481522313593994140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_25cf0d408f028cac
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (84077542565 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 84077542565 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G024082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (84077542565 : Int) * (1786023398941445730024934881276682199075879778233698565825629519891122335785025000427256166813494148585551232628131337369593 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (150164458346585379308808960991893469134780085719266551685583820326566352352587662163011773551420294694080118305279929334102330594226045 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G024082E0AtanDown * q11EdgeS002G024082E0AtanH0) = N3.frac (150164458346585379308808960991893469134780085719266551685583820326566352352587662163011773551420294694080118305279929334102330594226045) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (84077542565 : Int) * (124784348162775036002643263555251228361041555447249067468589422044871759905054721984495116882776519139514517647481522313593994140625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (10491561344101497638031646444077148381794006565849891082246883932486454733383698746305629459746292903335069030941571357372196320486759033203125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G024082E0AtanDown * q11EdgeS002G024082E0AtanP6) = N3.frac (10491561344101497638031646444077148381794006565849891082246883932486454733383698746305629459746292903335069030941571357372196320486759033203125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (10491561344101497638031646444077148381794006565849891082246883932486454733383698746305629459746292903335069030941571357372196320486759033203125 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (10491561344101497638031646444077148381794006565849891082246883932486454733383698746305629459746292903335069030941571357372196320486759033203125 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G024082E0AtanDown * q11EdgeS002G024082E0AtanP6) / (13 : Rat)) = N3.frac (10491561344101497638031646444077148381794006565849891082246883932486454733383698746305629459746292903335069030941571357372196320486759033203125) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((150164458346585379308808960991893469134780085719266551685583820326566352352587662163011773551420294694080118305279929334102330594226045 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (10491561344101497638031646444077148381794006565849891082246883932486454733383698746305629459746292903335069030941571357372196320486759033203125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2359989981487216173643148670975073935699013675286184813559911080980197056370074253105919939069772969485742052882163296311436415442396139870336715701475010435335 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G024082E0AtanDown * q11EdgeS002G024082E0AtanH0) - ((q11EdgeS002G024082E0AtanDown * q11EdgeS002G024082E0AtanP6) / (13 : Rat))) = N3.frac (2359989981487216173643148670975073935699013675286184813559911080980197056370074253105919939069772969485742052882163296311436415442396139870336715701475010435335) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((150164458346585379308808960991893469134780085719266551685583820326566352352587662163011773551420294694080118305279929334102330594226045 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (10491561344101497638031646444077148381794006565849891082246883932486454733383698746305629459746292903335069030941571357372196320486759033203125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2359989981487230714947171595650800247560985166213841980053011348929237050551204679332180408876235349088173261244127318717113300460297457734436910349495029966585 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G024082E0AtanDown * q11EdgeS002G024082E0AtanH0) + ((q11EdgeS002G024082E0AtanDown * q11EdgeS002G024082E0AtanP6) / (13 : Rat))) = N3.frac (2359989981487230714947171595650800247560985166213841980053011348929237050551204679332180408876235349088173261244127318717113300460297457734436910349495029966585) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((42038771283 : Int) * 1099511627776 - (84077542565 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G024082E0AtanUp - q11EdgeS002G024082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((2359989981487230714947171595650800247560985166213841980053011348929237050551204679332180408876235349088173261244127318717113300460297457734436910349495029966585 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2359989981515354547636968369663317057004191801462331100720280074027327195600469653327207677347899186770672260412306199539586052725962548547331618511819398162169 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G024082E0AtanDown * q11EdgeS002G024082E0AtanH0) + ((q11EdgeS002G024082E0AtanDown * q11EdgeS002G024082E0AtanP6) / (13 : Rat))) + (q11EdgeS002G024082E0AtanUp - q11EdgeS002G024082E0AtanDown)) = N3.frac (2359989981515354547636968369663317057004191801462331100720280074027327195600469653327207677347899186770672260412306199539586052725962548547331618511819398162169) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G024082E0AtanSeries.lo = N3.frac (2359989981487216173643148670975073935699013675286184813559911080980197056370074253105919939069772969485742052882163296311436415442396139870336715701475010435335) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2a64f72039212201
  have hBridge52 : q11EdgeS002G024082E0AtanSeries.hi = N3.frac (2359989981515354547636968369663317057004191801462331100720280074027327195600469653327207677347899186770672260412306199539586052725962548547331618511819398162169) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_458ea8b01ecc4618
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (2359989981487216173643148670975073935699013675286184813559911080980197056370074253105919939069772969485742052882163296311436415442396139870336715701475010435335 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2359989981487216173643148670975073935699013675286184813559911080980197056370074253105919939069772969485742052882163296311436415442396139870336715701475010435335 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G024082E0AtanDown * q11EdgeS002G024082E0AtanH0) - ((q11EdgeS002G024082E0AtanDown * q11EdgeS002G024082E0AtanP6) / (13 : Rat))) = q11EdgeS002G024082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (2359989981515354547636968369663317057004191801462331100720280074027327195600469653327207677347899186770672260412306199539586052725962548547331618511819398162169 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2359989981515354547636968369663317057004191801462331100720280074027327195600469653327207677347899186770672260412306199539586052725962548547331618511819398162169 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G024082E0AtanDown * q11EdgeS002G024082E0AtanH0) + ((q11EdgeS002G024082E0AtanDown * q11EdgeS002G024082E0AtanP6) / (13 : Rat))) + (q11EdgeS002G024082E0AtanUp - q11EdgeS002G024082E0AtanDown)) = q11EdgeS002G024082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e353ba9a0466bc53 : q11EdgeS002G024082E0AtanShifted.lo = N3.frac (2359989981487216173643148670975073935699013675286184813559911080980197056370074253105919939069772969485742052882163296311436415442396139870336715701475010435335) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G024082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_20f4b7c831ddf35c : q11EdgeS002G024082E0AtanShifted.hi = N3.frac (2359989981515354547636968369663317057004191801462331100720280074027327195600469653327207677347899186770672260412306199539586052725962548547331618511819398162169) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G024082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082E0AtanShifted_exact : atanS q11EdgeS002G024082E0AtanReduced = q11EdgeS002G024082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G024082E0AtanReduced q11EdgeS002G024082E0AtanRatio q11EdgeS002G024082E0AtanIndex q11EdgeS002G024082E0AtanSeries q11EdgeS002G024082E0AtanShifted
    q11EdgeS002G024082E0AtanIndex_exact q11EdgeS002G024082E0AtanRatio_exact q11EdgeS002G024082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082E0AtanSeries.lo = N3.frac (2359989981487216173643148670975073935699013675286184813559911080980197056370074253105919939069772969485742052882163296311436415442396139870336715701475010435335) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2a64f72039212201
  have hBridge5 : q11EdgeS002G024082E0AtanSeries.hi = N3.frac (2359989981515354547636968369663317057004191801462331100720280074027327195600469653327207677347899186770672260412306199539586052725962548547331618511819398162169) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_458ea8b01ecc4618
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (2359989981487216173643148670975073935699013675286184813559911080980197056370074253105919939069772969485742052882163296311436415442396139870336715701475010435335 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2359989981487216173643148670975073935699013675286184813559911080980197056370074253105919939069772969485742052882163296311436415442396139870336715701475010435335 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G024082E0AtanSeries.lo) = N3.frac (2359989981487216173643148670975073935699013675286184813559911080980197056370074253105919939069772969485742052882163296311436415442396139870336715701475010435335) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (2359989981515354547636968369663317057004191801462331100720280074027327195600469653327207677347899186770672260412306199539586052725962548547331618511819398162169 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2359989981515354547636968369663317057004191801462331100720280074027327195600469653327207677347899186770672260412306199539586052725962548547331618511819398162169 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G024082E0AtanSeries.hi) = N3.frac (2359989981515354547636968369663317057004191801462331100720280074027327195600469653327207677347899186770672260412306199539586052725962548547331618511819398162169) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G024082E0AtanShifted.lo = N3.frac (2359989981487216173643148670975073935699013675286184813559911080980197056370074253105919939069772969485742052882163296311436415442396139870336715701475010435335) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e353ba9a0466bc53
  have hBridge17 : q11EdgeS002G024082E0AtanShifted.hi = N3.frac (2359989981515354547636968369663317057004191801462331100720280074027327195600469653327207677347899186770672260412306199539586052725962548547331618511819398162169) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_20f4b7c831ddf35c
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (2359989981487216173643148670975073935699013675286184813559911080980197056370074253105919939069772969485742052882163296311436415442396139870336715701475010435335 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2359989981487216173643148670975073935699013675286184813559911080980197056370074253105919939069772969485742052882163296311436415442396139870336715701475010435335 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G024082E0AtanSeries.lo) = q11EdgeS002G024082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (2359989981515354547636968369663317057004191801462331100720280074027327195600469653327207677347899186770672260412306199539586052725962548547331618511819398162169 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2359989981515354547636968369663317057004191801462331100720280074027327195600469653327207677347899186770672260412306199539586052725962548547331618511819398162169 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G024082E0AtanSeries.hi) = q11EdgeS002G024082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G024082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d109cf3207dff887 : q11EdgeS002G024082E0AtanPositive.lo = N3.frac (4407208412457373953824014924450097946905353744806350378418655243675117989972332552608893919285089013307029249056124059019948479359993508796679198370044411580870503080950686807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G024082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f289757503527e9c : q11EdgeS002G024082E0AtanPositive.hi = N3.frac (4407208412460057438297093852824248678813280112272652960768081498862592024788452910454276050349141588010137136041611092238582683600495011434746060741972436429532183164434062249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G024082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082E0AtanPositive_exact : atanP q11EdgeS002G024082E0AtanMagnitude = q11EdgeS002G024082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G024082E0AtanMagnitude q11EdgeS002G024082E0AtanReduced q11EdgeS002G024082E0AtanShifted q11EdgeS002G024082E0AtanPositive
    q11EdgeS002G024082E0AtanReduced_exact q11EdgeS002G024082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082E0AtanMagnitude = N3.frac (120271547618461949201) (9196934265000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (9196934265000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9196934264999999999 rfl
  have hInt7 : (1 : Int) * 9196934265000000000 < (120271547618461949201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 111074613353461949200 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G024082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G024082E0AtanShifted.lo = N3.frac (2359989981487216173643148670975073935699013675286184813559911080980197056370074253105919939069772969485742052882163296311436415442396139870336715701475010435335) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e353ba9a0466bc53
  have hBridge24 : q11EdgeS002G024082E0AtanShifted.hi = N3.frac (2359989981515354547636968369663317057004191801462331100720280074027327195600469653327207677347899186770672260412306199539586052725962548547331618511819398162169) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_20f4b7c831ddf35c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (2359989981515354547636968369663317057004191801462331100720280074027327195600469653327207677347899186770672260412306199539586052725962548547331618511819398162169 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4407208412457373953824014924450097946905353744806350378418655243675117989972332552608893919285089013307029249056124059019948479359993508796679198370044411580870503080950686807 : Int) * 100000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G024082E0AtanShifted.hi) = N3.frac (4407208412457373953824014924450097946905353744806350378418655243675117989972332552608893919285089013307029249056124059019948479359993508796679198370044411580870503080950686807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (2359989981487216173643148670975073935699013675286184813559911080980197056370074253105919939069772969485742052882163296311436415442396139870336715701475010435335 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4407208412460057438297093852824248678813280112272652960768081498862592024788452910454276050349141588010137136041611092238582683600495011434746060741972436429532183164434062249 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G024082E0AtanShifted.lo) = N3.frac (4407208412460057438297093852824248678813280112272652960768081498862592024788452910454276050349141588010137136041611092238582683600495011434746060741972436429532183164434062249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G024082E0AtanPositive.lo = N3.frac (4407208412457373953824014924450097946905353744806350378418655243675117989972332552608893919285089013307029249056124059019948479359993508796679198370044411580870503080950686807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d109cf3207dff887
  have hBridge46 : q11EdgeS002G024082E0AtanPositive.hi = N3.frac (4407208412460057438297093852824248678813280112272652960768081498862592024788452910454276050349141588010137136041611092238582683600495011434746060741972436429532183164434062249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f289757503527e9c
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4407208412457373953824014924450097946905353744806350378418655243675117989972332552608893919285089013307029249056124059019948479359993508796679198370044411580870503080950686807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4407208412457373953824014924450097946905353744806350378418655243675117989972332552608893919285089013307029249056124059019948479359993508796679198370044411580870503080950686807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G024082E0AtanShifted.hi) = q11EdgeS002G024082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4407208412460057438297093852824248678813280112272652960768081498862592024788452910454276050349141588010137136041611092238582683600495011434746060741972436429532183164434062249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4407208412460057438297093852824248678813280112272652960768081498862592024788452910454276050349141588010137136041611092238582683600495011434746060741972436429532183164434062249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G024082E0AtanShifted.lo) = q11EdgeS002G024082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G024082E0AtanValue_exact : atanI q11EdgeS002G024082E0AtanArgument = q11EdgeS002G024082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G024082E0AtanArgument q11EdgeS002G024082E0AtanMagnitude q11EdgeS002G024082E0AtanPositive q11EdgeS002G024082E0AtanValue
    q11EdgeS002G024082E0AtanMagnitude_exact q11EdgeS002G024082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082E0AtanArgument = N3.frac (120271547618461949201) (9196934265000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (9196934265000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9196934264999999999 rfl
  have hInt7 : (0 : Int) * 9196934265000000000 ≤ (120271547618461949201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 120271547618461949201 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G024082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G024082E0AtanPositive.lo = N3.frac (4407208412457373953824014924450097946905353744806350378418655243675117989972332552608893919285089013307029249056124059019948479359993508796679198370044411580870503080950686807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d109cf3207dff887
  have hBridge10 : q11EdgeS002G024082E0AtanPositive.hi = N3.frac (4407208412460057438297093852824248678813280112272652960768081498862592024788452910454276050349141588010137136041611092238582683600495011434746060741972436429532183164434062249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f289757503527e9c
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1643194588473 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4407208412457373953824014924450097946905353744806350378418655243675117989972332552608893919285089013307029249056124059019948479359993508796679198370044411580870503080950686807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1564346474735923644540835604535480499082587856971597656617696324789901421213183460560286492576933861121587536072561236079019465621382450988600081776292542400112748749737951232 rfl
  have hInt13 : (4407208412457373953824014924450097946905353744806350378418655243675117989972332552608893919285089013307029249056124059019948479359993508796679198370044411580870503080950686807 : Int) * 1099511627776 < ((1643194588473 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1384651123917710566154046993336503577149384962308599412227800868727905515967787845934051533599473194055646277657957631893184360800805699613143588728976295999887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G024082E0AtanPositive.lo) = N3.frac (1643194588473) 1099511627776 := root129_rdn_cert (1643194588473 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1643194588475 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4407208412460057438297093852824248678813280112272652960768081498862592024788452910454276050349141588010137136041611092238582683600495011434746060741972436429532183164434062249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1565871257188923621034137408329398872475696184861348848623739197679085983739931205046169797458519551501047304703520768091064591354048328870403340135603627705878453218101428223 rfl
  have hInt17 : (4407208412460057438297093852824248678813280112272652960768081498862592024788452910454276050349141588010137136041611092238582683600495011434746060741972436429532183164434062249 : Int) * 1099511627776 ≤ (1643194588475 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1383126341464710589660745189542585203756276634418848220221757995838720953441040101448168228717887503676186509026998099881139235068139821731340330369665210694121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G024082E0AtanPositive.hi) = N3.frac (1643194588475) 1099511627776 := root129_rup_cert (1643194588475 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G024082E0AtanValue.lo = N3.frac (1643194588473) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G024082E0AtanValue.hi = N3.frac (1643194588475) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1643194588473 : Int) * 1099511627776 = (1643194588473 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G024082E0AtanPositive.lo) = q11EdgeS002G024082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1643194588475 : Int) * 1099511627776 = (1643194588475 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G024082E0AtanPositive.hi) = q11EdgeS002G024082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G024082E0 : EV := ⟨⟨((-944954813 : Rat) / 34359738368), ((-7559638419 : Rat) / 274877906944)⟩, ⟨((1922415276825 : Rat) / 2199023255552), ((480603819277 : Rat) / 549755813888)⟩, ⟨((1643194588473 : Rat) / 1099511627776), ((1643194588475 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G024082E0AtU_exact : edge q11EdgeS002G024082E0U q11EdgeS002G024082Y = q11EdgeS002G024082E0 := by
  refine q11Edge082_exact q11EdgeS002G024082E0U q11EdgeS002G024082Y q11EdgeS002G024082E0LogArgument q11EdgeS002G024082E0AtanArgument q11EdgeS002G024082E0LogValue q11EdgeS002G024082E0AtanValue q11EdgeS002G024082E0
    q11EdgeS002G024082E0LogArgument_exact q11EdgeS002G024082E0AtanArgument_exact q11EdgeS002G024082E0LogValue_exact q11EdgeS002G024082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082E0U = N3.frac (120271547618461949201) (50322585762570245000) := rfl
  have hBridge5 : q11EdgeS002G024082Y = N3.frac (1839386853000000) (10064517152514049) := rfl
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
  have hInt17 : 0 < (50322585762570245000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50322585762570244999 rfl
  have hInt18 : (0 : Int) * 50322585762570245000 ≤ (120271547618461949201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 120271547618461949201 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G024082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (10064517152514049 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10064517152514048 rfl
  have hInt22 : (0 : Int) * 10064517152514049 ≤ (1839386853000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1839386853000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G024082E0LogValue.lo = N3.frac (1922415276825) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G024082E0LogValue.hi = N3.frac (480603819277) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1922415276825 : Int) * (2199023255552 : Int) = (1922415276825 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082E0LogValue.lo) = N3.frac (1922415276825) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (480603819277 : Int) * (549755813888 : Int) = (480603819277 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082E0LogValue.hi) = N3.frac (480603819277) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G024082E0AtanValue.lo = N3.frac (1643194588473) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G024082E0AtanValue.hi = N3.frac (1643194588475) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1922415276825 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-276607978727 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082E0LogValue.lo) - (1 : Rat)) = N3.frac (-276607978727) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (110660536371401944666986250240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (120271547618461949201 : Int) * (-276607978727 : Int) * (110660536371401944666986250240000 : Int) = (-33268069685110890357049162647127 : Int) * 50322585762570245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G024082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082E0LogValue.lo) - (1 : Rat))) = N3.frac (-33268069685110890357049162647127) (110660536371401944666986250240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (10064517152514049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (172907088080315538542166016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1839386853000000 : Int) * (1643194588473 : Int) * (172907088080315538542166016 : Int) = (47226101921218461647953125 : Int) * 10064517152514049 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G024082Y * q11EdgeS002G024082E0AtanValue.lo) = N3.frac (47226101921218461647953125) (172907088080315538542166016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (110660536371401944666986250240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (172907088080315538542166016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (110660536371401944666986250240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-33268069685110890357049162647127 : Int) * 172907088080315538542166016 + (47226101921218461647953125 : Int) * 110660536371401944666986250240000) * (110660536371401944666986250240000 : Int) = (-3043364455531074902359162647127 : Int) * 110660536371401944666986250240000 * 172907088080315538542166016 := rfl
  have hBridge57 : ((q11EdgeS002G024082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082E0AtanValue.lo)) = N3.frac (-3043364455531074902359162647127) (110660536371401944666986250240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((480603819277 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-69151994611 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082E0LogValue.hi) - (1 : Rat)) = N3.frac (-69151994611) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (27665134092850486166746562560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (120271547618461949201 : Int) * (-69151994611 : Int) * (27665134092850486166746562560000 : Int) = (-8317017412768510595256107755811 : Int) * 50322585762570245000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS002G024082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082E0LogValue.hi) - (1 : Rat))) = N3.frac (-8317017412768510595256107755811) (27665134092850486166746562560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (10064517152514049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (172907088080315538542166016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1839386853000000 : Int) * (1643194588475 : Int) * (172907088080315538542166016 : Int) = (47226101921275942487109375 : Int) * 10064517152514049 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G024082Y * q11EdgeS002G024082E0AtanValue.hi) = N3.frac (47226101921275942487109375) (172907088080315538542166016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (27665134092850486166746562560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (172907088080315538542166016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (27665134092850486166746562560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-8317017412768510595256107755811 : Int) * 172907088080315538542166016 + (47226101921275942487109375 : Int) * 27665134092850486166746562560000) * (27665134092850486166746562560000 : Int) = (-760841105364359797318607755811 : Int) * 27665134092850486166746562560000 * 172907088080315538542166016 := rfl
  have hBridge77 : ((q11EdgeS002G024082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082E0AtanValue.hi)) = N3.frac (-760841105364359797318607755811) (27665134092850486166746562560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (110660536371401944666986250240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-30238554016 : Int) * 110660536371401944666986250240000 ≤ (-3043364455531074902359162647127 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89578209016203675080588104040448 rfl
  have hInt80 : (-3043364455531074902359162647127 : Int) * 1099511627776 < ((-30238554016 : Int)+1) * 110660536371401944666986250240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21082327355198269586398146199551 rfl
  have hBridge81 : (rdn ((q11EdgeS002G024082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082E0AtanValue.lo))) = N3.frac (-30238554016) 1099511627776 := root129_rdn_cert (-30238554016 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (27665134092850486166746562560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-30238553676 : Int)-1) * 27665134092850486166746562560000 < (-760841105364359797318607755811 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10003761562796050739987600113663 rfl
  have hInt84 : (-760841105364359797318607755811 : Int) * 1099511627776 ≤ (-30238553676 : Int) * 27665134092850486166746562560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17661372530054435426758962446336 rfl
  have hBridge85 : (rup ((q11EdgeS002G024082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082E0AtanValue.hi))) = N3.frac (-30238553676) 1099511627776 := root129_rup_cert (-30238553676 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G024082E0.g.lo = N3.frac (-944954813) (34359738368) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-30238554016 : Int) * 34359738368 = (-944954813 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G024082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082E0AtanValue.lo))) = q11EdgeS002G024082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G024082E0.g.hi = N3.frac (-7559638419) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-30238553676 : Int) * 274877906944 = (-7559638419 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G024082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082E0AtanValue.hi))) = q11EdgeS002G024082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G024082E0.l.lo = N3.frac (1922415276825) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1922415276825 : Int) * 2199023255552 = (1922415276825 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082E0LogValue.lo) = q11EdgeS002G024082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G024082E0.l.hi = N3.frac (480603819277) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (480603819277 : Int) * 549755813888 = (480603819277 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082E0LogValue.hi) = q11EdgeS002G024082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G024082E0.a.lo = N3.frac (1643194588473) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1643194588473 : Int) * 1099511627776 = (1643194588473 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G024082E0AtanValue.lo = q11EdgeS002G024082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G024082E0.a.hi = N3.frac (1643194588475) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1643194588475 : Int) * 1099511627776 = (1643194588475 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G024082E0AtanValue.hi = q11EdgeS002G024082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G024082E0_exact : edge (q11EdgeS002G024082X) q11EdgeS002G024082Y = q11EdgeS002G024082E0 := by
  rw [q11EdgeS002G024082E0U_exact]
  exact q11EdgeS002G024082E0AtU_exact

end Li2Lean.P0.Q11Data
end
