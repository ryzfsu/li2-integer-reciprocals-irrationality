/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G005.Coordinates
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
def q11EdgeS003G005082P00U : Rat := ((107633446744559764239 : Rat) / 50466150063568805000)
def q11EdgeS003G005082P00LogArgument : Rat := ((11707185735532041425376517711635263249121 : Rat) / 2546832302238645700942492969128025000000)
def q11EdgeS003G005082P00AtanArgument : Rat := ((11959271860506640471 : Rat) / 1228402945000000000)
theorem q11EdgeS003G005082P00U_exact : q11EdgeS003G005082X - pinnedEdge 0 = q11EdgeS003G005082P00U := by
  have hBridge1 : q11EdgeS003G005082X = N3.frac (120249984260451965489) (50466150063568805000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((120249984260451965489 : Int) * 32 - (8 : Int) * 50466150063568805000) * (50466150063568805000 : Int) = (107633446744559764239 : Int) * 50466150063568805000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G005082X - pinnedEdge 0) = N3.frac (107633446744559764239) (50466150063568805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G005082P00U = N3.frac (107633446744559764239) (50466150063568805000) := rfl
  have hInt9 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (107633446744559764239 : Int) * 50466150063568805000 = (107633446744559764239 : Int) * 50466150063568805000 := rfl
  have hBridge12 : (q11EdgeS003G005082X - pinnedEdge 0) = q11EdgeS003G005082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G005082P00LogArgument_exact : q11EdgeS003G005082P00U ^ 2 + q11EdgeS003G005082Y ^ 2 = q11EdgeS003G005082P00LogArgument := by
  have hBridge1 : q11EdgeS003G005082P00U = N3.frac (107633446744559764239) (50466150063568805000) := rfl
  have hInt2 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2546832302238645700942492969128025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (107633446744559764239 : Int) * (107633446744559764239 : Int) * (2546832302238645700942492969128025000000 : Int) = (11584958858113982910351517711635263249121 : Int) * 50466150063568805000 * 50466150063568805000 := rfl
  have hBridge6 : (q11EdgeS003G005082P00U * q11EdgeS003G005082P00U) = N3.frac (11584958858113982910351517711635263249121) (2546832302238645700942492969128025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P00U ^ 2) = (q11EdgeS003G005082P00U * q11EdgeS003G005082P00U) := pow_two q11EdgeS003G005082P00U
  have hBridge8 : (q11EdgeS003G005082P00U ^ 2) = N3.frac (11584958858113982910351517711635263249121) (2546832302238645700942492969128025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082Y = N3.frac (2211125301000000) (10093230012713761) := rfl
  have hInt10 : (10093230012713761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10093230012713761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101873292089545828037699718765121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2211125301000000 : Int) * (2211125301000000 : Int) * (101873292089545828037699718765121 : Int) = (4889075096722340601000000000000 : Int) * 10093230012713761 * 10093230012713761 := rfl
  have hBridge14 : (q11EdgeS003G005082Y * q11EdgeS003G005082Y) = N3.frac (4889075096722340601000000000000) (101873292089545828037699718765121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G005082Y ^ 2) = (q11EdgeS003G005082Y * q11EdgeS003G005082Y) := pow_two q11EdgeS003G005082Y
  have hBridge16 : (q11EdgeS003G005082Y ^ 2) = N3.frac (4889075096722340601000000000000) (101873292089545828037699718765121) := hBridge15.trans hBridge14
  have hInt17 : (2546832302238645700942492969128025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (101873292089545828037699718765121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2546832302238645700942492969128025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((11584958858113982910351517711635263249121 : Int) * 101873292089545828037699718765121 + (4889075096722340601000000000000 : Int) * 2546832302238645700942492969128025000000) * (2546832302238645700942492969128025000000 : Int) = (11707185735532041425376517711635263249121 : Int) * 2546832302238645700942492969128025000000 * 101873292089545828037699718765121 := rfl
  have hBridge21 : ((q11EdgeS003G005082P00U ^ 2) + (q11EdgeS003G005082Y ^ 2)) = N3.frac (11707185735532041425376517711635263249121) (2546832302238645700942492969128025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G005082P00LogArgument = N3.frac (11707185735532041425376517711635263249121) (2546832302238645700942492969128025000000) := rfl
  have hInt23 : (2546832302238645700942492969128025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2546832302238645700942492969128025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11707185735532041425376517711635263249121 : Int) * 2546832302238645700942492969128025000000 = (11707185735532041425376517711635263249121 : Int) * 2546832302238645700942492969128025000000 := rfl
  have hBridge26 : ((q11EdgeS003G005082P00U ^ 2) + (q11EdgeS003G005082Y ^ 2)) = q11EdgeS003G005082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G005082P00AtanArgument_exact : q11EdgeS003G005082P00U / q11EdgeS003G005082Y = q11EdgeS003G005082P00AtanArgument := by
  have hBridge1 : q11EdgeS003G005082P00U = N3.frac (107633446744559764239) (50466150063568805000) := rfl
  have hBridge2 : q11EdgeS003G005082Y = N3.frac (2211125301000000) (10093230012713761) := rfl
  have hInt3 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10093230012713761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1228402945000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2211125301000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (107633446744559764239 : Int) * 10093230012713761 * (1228402945000000000 : Int) = (11959271860506640471 : Int) * 50466150063568805000 * (2211125301000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G005082P00U / q11EdgeS003G005082Y) = N3.frac (11959271860506640471) (1228402945000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G005082P00AtanArgument = N3.frac (11959271860506640471) (1228402945000000000) := rfl
  have hInt10 : (1228402945000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1228402945000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (11959271860506640471 : Int) * 1228402945000000000 = (11959271860506640471 : Int) * 1228402945000000000 := rfl
  have hBridge13 : (q11EdgeS003G005082P00U / q11EdgeS003G005082Y) = q11EdgeS003G005082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G005082P00LogK : Int := 2
def q11EdgeS003G005082P00LogDown : Rat := ((315887181535 : Rat) / 274877906944)
def q11EdgeS003G005082P00LogUp : Rat := ((1263548726141 : Rat) / 1099511627776)
def q11EdgeS003G005082P00LogY : Rat := ((41009274591 : Rat) / 590765088479)
theorem q11EdgeS003G005082P00LogK_exact : logRed q11EdgeS003G005082P00LogArgument = q11EdgeS003G005082P00LogK := by
  have hBridge1 : q11EdgeS003G005082P00LogArgument = N3.frac (11707185735532041425376517711635263249121) (2546832302238645700942492969128025000000) := rfl
  have hInt2 : (2546832302238645700942492969128025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-280407851438524215499850370230234842719 : Int) * 11707185735532041425376517711635263249121 + (1288968573080659674114010194106373100094 : Int) * 2546832302238645700942492969128025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G005082P00LogArgument.num = (11707185735532041425376517711635263249121 : Int) ∧ q11EdgeS003G005082P00LogArgument.den = (2546832302238645700942492969128025000000 : Nat) := N3.canonical hInt2 (-280407851438524215499850370230234842719) (1288968573080659674114010194106373100094) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 11707185735532041425376517711635263249121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (11707185735532041425376517711635263249121 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 11707185735532041425376517711635263249121 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 2546832302238645700942492969128025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2546832302238645700942492969128025000000 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2546832302238645700942492969128025000000 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (2546832302238645700942492969128025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (20374658417909165607539943753024200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11707185735532041425376517711635263249121 : Int) * 1 * (20374658417909165607539943753024200000000 : Int) = (11707185735532041425376517711635263249121 : Int) * 2546832302238645700942492969128025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS003G005082P00LogArgument / pow2z (3 : Int)) = N3.frac (11707185735532041425376517711635263249121) (20374658417909165607539943753024200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (20374658417909165607539943753024200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20374658417909165607539943753024199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (11707185735532041425376517711635263249121 : Int) * 3 ≤ (4 : Int) * 20374658417909165607539943753024200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46377076465040538154030221877191010252637 rfl
  have hBridge42 : (q11EdgeS003G005082P00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (20374658417909165607539943753024200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20374658417909165607539943753024199999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (11707185735532041425376517711635263249121 : Int) * 3 < (2 : Int) * 20374658417909165607539943753024200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5627759629222206938950334371142610252636 rfl
  have hBridge46 : (q11EdgeS003G005082P00LogArgument / pow2z (3 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (133 : Int) - 130 = 3 := rfl
  have he : (Nat.log2 q11EdgeS003G005082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G005082P00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 11707185735532041425376517711635263249121 : Int) - (Nat.log2 2546832302238645700942492969128025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS003G005082P00LogArgument 3 he hBridge42 hBridge46
theorem q11EdgeS003G005082P00LogDown_exact : rdn (q11EdgeS003G005082P00LogArgument / pow2z q11EdgeS003G005082P00LogK) = q11EdgeS003G005082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G005082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G005082P00LogK]
  have hBridge8 : pow2z q11EdgeS003G005082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082P00LogArgument = N3.frac (11707185735532041425376517711635263249121) (2546832302238645700942492969128025000000) := rfl
  have hInt10 : (2546832302238645700942492969128025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10187329208954582803769971876512100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11707185735532041425376517711635263249121 : Int) * 1 * (10187329208954582803769971876512100000000 : Int) = (11707185735532041425376517711635263249121 : Int) * 2546832302238645700942492969128025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082P00LogArgument / pow2z q11EdgeS003G005082P00LogK) = N3.frac (11707185735532041425376517711635263249121) (10187329208954582803769971876512100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (10187329208954582803769971876512100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1263548726140 : Int) * 10187329208954582803769971876512100000000 ≤ (11707185735532041425376517711635263249121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7425726201300668656093528547007311184896 rfl
  have hInt18 : (11707185735532041425376517711635263249121 : Int) * 1099511627776 < ((1263548726140 : Int)+1) * 10187329208954582803769971876512100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2761603007653914147676443329504788815103 rfl
  have hBridge19 : (rdn (q11EdgeS003G005082P00LogArgument / pow2z q11EdgeS003G005082P00LogK)) = N3.frac (1263548726140) 1099511627776 := root129_rdn_cert (1263548726140 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G005082P00LogDown = N3.frac (315887181535) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1263548726140 : Int) * 274877906944 = (315887181535 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G005082P00LogArgument / pow2z q11EdgeS003G005082P00LogK)) = q11EdgeS003G005082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G005082P00LogUp_exact : rup (q11EdgeS003G005082P00LogArgument / pow2z q11EdgeS003G005082P00LogK) = q11EdgeS003G005082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G005082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G005082P00LogK]
  have hBridge8 : pow2z q11EdgeS003G005082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082P00LogArgument = N3.frac (11707185735532041425376517711635263249121) (2546832302238645700942492969128025000000) := rfl
  have hInt10 : (2546832302238645700942492969128025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10187329208954582803769971876512100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11707185735532041425376517711635263249121 : Int) * 1 * (10187329208954582803769971876512100000000 : Int) = (11707185735532041425376517711635263249121 : Int) * 2546832302238645700942492969128025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082P00LogArgument / pow2z q11EdgeS003G005082P00LogK) = N3.frac (11707185735532041425376517711635263249121) (10187329208954582803769971876512100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (10187329208954582803769971876512100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1263548726141 : Int)-1) * 10187329208954582803769971876512100000000 < (11707185735532041425376517711635263249121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7425726201300668656093528547007311184895 rfl
  have hInt18 : (11707185735532041425376517711635263249121 : Int) * 1099511627776 ≤ (1263548726141 : Int) * 10187329208954582803769971876512100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2761603007653914147676443329504788815104 rfl
  have hBridge19 : (rup (q11EdgeS003G005082P00LogArgument / pow2z q11EdgeS003G005082P00LogK)) = N3.frac (1263548726141) 1099511627776 := root129_rup_cert (1263548726141 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G005082P00LogUp = N3.frac (1263548726141) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1263548726141 : Int) * 1099511627776 = (1263548726141 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G005082P00LogArgument / pow2z q11EdgeS003G005082P00LogK)) = q11EdgeS003G005082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G005082P00LogY_exact : logCoordinate q11EdgeS003G005082P00LogDown = q11EdgeS003G005082P00LogY := by
  have hBridge1 : q11EdgeS003G005082P00LogDown = N3.frac (315887181535) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((315887181535 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (41009274591 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS003G005082P00LogDown - (1 : Rat)) = N3.frac (41009274591) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((315887181535 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (590765088479 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS003G005082P00LogDown + (1 : Rat)) = N3.frac (590765088479) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (590765088479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (590765088479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41009274591 : Int) * 274877906944 * (590765088479 : Int) = (41009274591 : Int) * 274877906944 * (590765088479 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G005082P00LogDown - (1 : Rat)) / (q11EdgeS003G005082P00LogDown + (1 : Rat))) = N3.frac (41009274591) (590765088479) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G005082P00LogDown = ((q11EdgeS003G005082P00LogDown - (1 : Rat)) / (q11EdgeS003G005082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G005082P00LogDown = N3.frac (41009274591) (590765088479) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G005082P00LogY = N3.frac (41009274591) (590765088479) := rfl
  have hInt23 : (590765088479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (590765088479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (41009274591 : Int) * 590765088479 = (41009274591 : Int) * 590765088479 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G005082P00LogDown = q11EdgeS003G005082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G005082P00LogH0 : Rat := ((1996677858332862446599086954490622533299129161775745966616791945987941217469055085119764738861430187845253080104487208972 : Rat) / 1993466561891958558196217568076673131977750644775981551404725849477839556071549984555098911039997188614545655448346632385)
def q11EdgeS003G005082P00LogH1 : Rat := ((5728454637660603287560238871240259374613924501763021661470008958150831033915180651953571031730081 : Rat) / 17135649283213151301337668373930275822687901194242623811932480906965092731834266941877430050221955)
def q11EdgeS003G005082P00LogH2 : Rat := ((3284562466219825246999492878861626112502770121571935272294023400932043872 : Rat) / 16366268242381902395679315224239914067240264180380051879185087933425771585)
def q11EdgeS003G005082P00LogH3 : Rat := ((1344878424047753100822374149181220663018317506231 : Rat) / 9378859187226744477109609858865292228951038137037)
def q11EdgeS003G005082P00LogH4 : Rat := ((3854173132843928027823380 : Rat) / 34551335586794469154810659)
def q11EdgeS003G005082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G005082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G005082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G005082P00LogP1 : Rat := ((1681760602480038217281 : Rat) / 349003389765600698533441)
def q11EdgeS003G005082P00LogP2 : Rat := ((2828318724054021126785439416374320567032961 : Rat) / 121803366067879798404020907257990808168195300481)
def q11EdgeS003G005082P00LogP3 : Rat := ((4756555001370663528900763792557799229778891770788637658006799041 : Rat) / 42509787642550395832933286296727049525299387481506628257623605021885121)
def q11EdgeS003G005082P00LogP4 : Rat := ((7999386804834566104760590745937414625006803788750119375942603368085429449418860427521 : Rat) / 14836059985465931862630015908164740972024156878132141828512970482220859508081616399893878831361)
def q11EdgeS003G005082P00LogP5 : Rat := ((13453053572369447783884905943819757743059269103650684802504460786162002978076987065752021448727738350190401 : Rat) / 5177835225693398852457707969030319823318832843573978055596690518124258587198831128714542626077914775622196507658043201)
def q11EdgeS003G005082P00LogP6 : Rat := ((22624815481064272925299863552078220371217114975999043662811470620970284317775926233701622970944568887784034063541818182958519681 : Rat) / 1807082045414730340118374356427021275915821326535463152071459332919987665166212292530712192028065388153940052395117496636248536241368521184641)
theorem q11EdgeS003G005082P00LogH6_exact : hsum (q11EdgeS003G005082P00LogY ^ 2) 6 0 = q11EdgeS003G005082P00LogH6 := by
  have hBridge1 : q11EdgeS003G005082P00LogY = N3.frac (41009274591) (590765088479) := rfl
  have hInt2 : (590765088479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (590765088479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (349003389765600698533441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (41009274591 : Int) * (41009274591 : Int) * (349003389765600698533441 : Int) = (1681760602480038217281 : Int) * 590765088479 * 590765088479 := rfl
  have hBridge6 : (q11EdgeS003G005082P00LogY * q11EdgeS003G005082P00LogY) = N3.frac (1681760602480038217281) (349003389765600698533441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P00LogY ^ 2) = (q11EdgeS003G005082P00LogY * q11EdgeS003G005082P00LogY) := pow_two q11EdgeS003G005082P00LogY
  have hBridge8 : (q11EdgeS003G005082P00LogY ^ 2) = N3.frac (1681760602480038217281) (349003389765600698533441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G005082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G005082P00LogH5_exact : hsum (q11EdgeS003G005082P00LogY ^ 2) 5 1 = q11EdgeS003G005082P00LogH5 := by
  have hBridge1 : q11EdgeS003G005082P00LogY = N3.frac (41009274591) (590765088479) := rfl
  have hInt2 : (590765088479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (590765088479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (349003389765600698533441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (41009274591 : Int) * (41009274591 : Int) * (349003389765600698533441 : Int) = (1681760602480038217281 : Int) * 590765088479 * 590765088479 := rfl
  have hBridge6 : (q11EdgeS003G005082P00LogY * q11EdgeS003G005082P00LogY) = N3.frac (1681760602480038217281) (349003389765600698533441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P00LogY ^ 2) = (q11EdgeS003G005082P00LogY * q11EdgeS003G005082P00LogY) := pow_two q11EdgeS003G005082P00LogY
  have hBridge8 : (q11EdgeS003G005082P00LogY ^ 2) = N3.frac (1681760602480038217281) (349003389765600698533441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (349003389765600698533441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1681760602480038217281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 349003389765600698533441 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G005082P00LogY ^ 2) * q11EdgeS003G005082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G005082P00LogY ^ 2) * q11EdgeS003G005082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G005082P00LogY ^ 2) * q11EdgeS003G005082P00LogH6)) = q11EdgeS003G005082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082P00LogY ^ 2) 5 0 q11EdgeS003G005082P00LogH6 q11EdgeS003G005082P00LogH5 q11EdgeS003G005082P00LogH6_exact hBridge32
theorem q11EdgeS003G005082P00LogH4_exact : hsum (q11EdgeS003G005082P00LogY ^ 2) 4 2 = q11EdgeS003G005082P00LogH4 := by
  have hBridge1 : q11EdgeS003G005082P00LogY = N3.frac (41009274591) (590765088479) := rfl
  have hInt2 : (590765088479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (590765088479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (349003389765600698533441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (41009274591 : Int) * (41009274591 : Int) * (349003389765600698533441 : Int) = (1681760602480038217281 : Int) * 590765088479 * 590765088479 := rfl
  have hBridge6 : (q11EdgeS003G005082P00LogY * q11EdgeS003G005082P00LogY) = N3.frac (1681760602480038217281) (349003389765600698533441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P00LogY ^ 2) = (q11EdgeS003G005082P00LogY * q11EdgeS003G005082P00LogY) := pow_two q11EdgeS003G005082P00LogY
  have hBridge8 : (q11EdgeS003G005082P00LogY ^ 2) = N3.frac (1681760602480038217281) (349003389765600698533441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082P00LogH4 = N3.frac (3854173132843928027823380) (34551335586794469154810659) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (349003389765600698533441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3839037287421607683867851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1681760602480038217281 : Int) * (1 : Int) * (3839037287421607683867851 : Int) = (1681760602480038217281 : Int) * 349003389765600698533441 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G005082P00LogY ^ 2) * q11EdgeS003G005082P00LogH5) = N3.frac (1681760602480038217281) (3839037287421607683867851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3839037287421607683867851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34551335586794469154810659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3839037287421607683867851 + (1681760602480038217281 : Int) * 9) * (34551335586794469154810659 : Int) = (3854173132843928027823380 : Int) * 9 * 3839037287421607683867851 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G005082P00LogY ^ 2) * q11EdgeS003G005082P00LogH5)) = N3.frac (3854173132843928027823380) (34551335586794469154810659) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (34551335586794469154810659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34551335586794469154810659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3854173132843928027823380 : Int) * 34551335586794469154810659 = (3854173132843928027823380 : Int) * 34551335586794469154810659 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G005082P00LogY ^ 2) * q11EdgeS003G005082P00LogH5)) = q11EdgeS003G005082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082P00LogY ^ 2) 4 1 q11EdgeS003G005082P00LogH5 q11EdgeS003G005082P00LogH4 q11EdgeS003G005082P00LogH5_exact hBridge32
theorem q11EdgeS003G005082P00LogH3_exact : hsum (q11EdgeS003G005082P00LogY ^ 2) 3 3 = q11EdgeS003G005082P00LogH3 := by
  have hBridge1 : q11EdgeS003G005082P00LogY = N3.frac (41009274591) (590765088479) := rfl
  have hInt2 : (590765088479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (590765088479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (349003389765600698533441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (41009274591 : Int) * (41009274591 : Int) * (349003389765600698533441 : Int) = (1681760602480038217281 : Int) * 590765088479 * 590765088479 := rfl
  have hBridge6 : (q11EdgeS003G005082P00LogY * q11EdgeS003G005082P00LogY) = N3.frac (1681760602480038217281) (349003389765600698533441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P00LogY ^ 2) = (q11EdgeS003G005082P00LogY * q11EdgeS003G005082P00LogY) := pow_two q11EdgeS003G005082P00LogY
  have hBridge8 : (q11EdgeS003G005082P00LogY ^ 2) = N3.frac (1681760602480038217281) (349003389765600698533441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082P00LogH3 = N3.frac (1344878424047753100822374149181220663018317506231) (9378859187226744477109609858865292228951038137037) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082P00LogH4 = N3.frac (3854173132843928027823380) (34551335586794469154810659) := rfl
  have hInt19 : (349003389765600698533441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (34551335586794469154810659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1339837026746677782444229979837898889850148305291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1681760602480038217281 : Int) * (3854173132843928027823380 : Int) * (1339837026746677782444229979837898889850148305291 : Int) = (720199614439331196877738477617396166881314420 : Int) * 349003389765600698533441 * 34551335586794469154810659 := rfl
  have hBridge23 : ((q11EdgeS003G005082P00LogY ^ 2) * q11EdgeS003G005082P00LogH4) = N3.frac (720199614439331196877738477617396166881314420) (1339837026746677782444229979837898889850148305291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1339837026746677782444229979837898889850148305291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9378859187226744477109609858865292228951038137037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1339837026746677782444229979837898889850148305291 + (720199614439331196877738477617396166881314420 : Int) * 7) * (9378859187226744477109609858865292228951038137037 : Int) = (1344878424047753100822374149181220663018317506231 : Int) * 7 * 1339837026746677782444229979837898889850148305291 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G005082P00LogY ^ 2) * q11EdgeS003G005082P00LogH4)) = N3.frac (1344878424047753100822374149181220663018317506231) (9378859187226744477109609858865292228951038137037) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9378859187226744477109609858865292228951038137037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9378859187226744477109609858865292228951038137037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1344878424047753100822374149181220663018317506231 : Int) * 9378859187226744477109609858865292228951038137037 = (1344878424047753100822374149181220663018317506231 : Int) * 9378859187226744477109609858865292228951038137037 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G005082P00LogY ^ 2) * q11EdgeS003G005082P00LogH4)) = q11EdgeS003G005082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082P00LogY ^ 2) 3 2 q11EdgeS003G005082P00LogH4 q11EdgeS003G005082P00LogH3 q11EdgeS003G005082P00LogH4_exact hBridge32
theorem q11EdgeS003G005082P00LogH2_exact : hsum (q11EdgeS003G005082P00LogY ^ 2) 2 4 = q11EdgeS003G005082P00LogH2 := by
  have hBridge1 : q11EdgeS003G005082P00LogY = N3.frac (41009274591) (590765088479) := rfl
  have hInt2 : (590765088479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (590765088479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (349003389765600698533441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (41009274591 : Int) * (41009274591 : Int) * (349003389765600698533441 : Int) = (1681760602480038217281 : Int) * 590765088479 * 590765088479 := rfl
  have hBridge6 : (q11EdgeS003G005082P00LogY * q11EdgeS003G005082P00LogY) = N3.frac (1681760602480038217281) (349003389765600698533441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P00LogY ^ 2) = (q11EdgeS003G005082P00LogY * q11EdgeS003G005082P00LogY) := pow_two q11EdgeS003G005082P00LogY
  have hBridge8 : (q11EdgeS003G005082P00LogY ^ 2) = N3.frac (1681760602480038217281) (349003389765600698533441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082P00LogH2 = N3.frac (3284562466219825246999492878861626112502770121571935272294023400932043872) (16366268242381902395679315224239914067240264180380051879185087933425771585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082P00LogH3 = N3.frac (1344878424047753100822374149181220663018317506231) (9378859187226744477109609858865292228951038137037) := rfl
  have hInt19 : (349003389765600698533441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9378859187226744477109609858865292228951038137037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3273253648476380479135863044847982813448052836076010375837017586685154317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1681760602480038217281 : Int) * (1344878424047753100822374149181220663018317506231 : Int) * (3273253648476380479135863044847982813448052836076010375837017586685154317 : Int) = (2261763548688953572725966802728659810943457099184979291401162849377911 : Int) * 349003389765600698533441 * 9378859187226744477109609858865292228951038137037 := rfl
  have hBridge23 : ((q11EdgeS003G005082P00LogY ^ 2) * q11EdgeS003G005082P00LogH3) = N3.frac (2261763548688953572725966802728659810943457099184979291401162849377911) (3273253648476380479135863044847982813448052836076010375837017586685154317) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3273253648476380479135863044847982813448052836076010375837017586685154317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16366268242381902395679315224239914067240264180380051879185087933425771585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3273253648476380479135863044847982813448052836076010375837017586685154317 + (2261763548688953572725966802728659810943457099184979291401162849377911 : Int) * 5) * (16366268242381902395679315224239914067240264180380051879185087933425771585 : Int) = (3284562466219825246999492878861626112502770121571935272294023400932043872 : Int) * 5 * 3273253648476380479135863044847982813448052836076010375837017586685154317 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G005082P00LogY ^ 2) * q11EdgeS003G005082P00LogH3)) = N3.frac (3284562466219825246999492878861626112502770121571935272294023400932043872) (16366268242381902395679315224239914067240264180380051879185087933425771585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16366268242381902395679315224239914067240264180380051879185087933425771585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16366268242381902395679315224239914067240264180380051879185087933425771585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3284562466219825246999492878861626112502770121571935272294023400932043872 : Int) * 16366268242381902395679315224239914067240264180380051879185087933425771585 = (3284562466219825246999492878861626112502770121571935272294023400932043872 : Int) * 16366268242381902395679315224239914067240264180380051879185087933425771585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G005082P00LogY ^ 2) * q11EdgeS003G005082P00LogH3)) = q11EdgeS003G005082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082P00LogY ^ 2) 2 3 q11EdgeS003G005082P00LogH3 q11EdgeS003G005082P00LogH2 q11EdgeS003G005082P00LogH3_exact hBridge32
theorem q11EdgeS003G005082P00LogH1_exact : hsum (q11EdgeS003G005082P00LogY ^ 2) 1 5 = q11EdgeS003G005082P00LogH1 := by
  have hBridge1 : q11EdgeS003G005082P00LogY = N3.frac (41009274591) (590765088479) := rfl
  have hInt2 : (590765088479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (590765088479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (349003389765600698533441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (41009274591 : Int) * (41009274591 : Int) * (349003389765600698533441 : Int) = (1681760602480038217281 : Int) * 590765088479 * 590765088479 := rfl
  have hBridge6 : (q11EdgeS003G005082P00LogY * q11EdgeS003G005082P00LogY) = N3.frac (1681760602480038217281) (349003389765600698533441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P00LogY ^ 2) = (q11EdgeS003G005082P00LogY * q11EdgeS003G005082P00LogY) := pow_two q11EdgeS003G005082P00LogY
  have hBridge8 : (q11EdgeS003G005082P00LogY ^ 2) = N3.frac (1681760602480038217281) (349003389765600698533441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082P00LogH1 = N3.frac (5728454637660603287560238871240259374613924501763021661470008958150831033915180651953571031730081) (17135649283213151301337668373930275822687901194242623811932480906965092731834266941877430050221955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082P00LogH2 = N3.frac (3284562466219825246999492878861626112502770121571935272294023400932043872) (16366268242381902395679315224239914067240264180380051879185087933425771585) := rfl
  have hInt19 : (349003389765600698533441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16366268242381902395679315224239914067240264180380051879185087933425771585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5711883094404383767112556124643425274229300398080874603977493635655030910611422313959143350073985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1681760602480038217281 : Int) * (3284562466219825246999492878861626112502770121571935272294023400932043872 : Int) * (5711883094404383767112556124643425274229300398080874603977493635655030910611422313959143350073985 : Int) = (5523847752073173482560915532278033461541367894049019164171774165266707767919445998142560552032 : Int) * 349003389765600698533441 * 16366268242381902395679315224239914067240264180380051879185087933425771585 := rfl
  have hBridge23 : ((q11EdgeS003G005082P00LogY ^ 2) * q11EdgeS003G005082P00LogH2) = N3.frac (5523847752073173482560915532278033461541367894049019164171774165266707767919445998142560552032) (5711883094404383767112556124643425274229300398080874603977493635655030910611422313959143350073985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5711883094404383767112556124643425274229300398080874603977493635655030910611422313959143350073985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17135649283213151301337668373930275822687901194242623811932480906965092731834266941877430050221955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5711883094404383767112556124643425274229300398080874603977493635655030910611422313959143350073985 + (5523847752073173482560915532278033461541367894049019164171774165266707767919445998142560552032 : Int) * 3) * (17135649283213151301337668373930275822687901194242623811932480906965092731834266941877430050221955 : Int) = (5728454637660603287560238871240259374613924501763021661470008958150831033915180651953571031730081 : Int) * 3 * 5711883094404383767112556124643425274229300398080874603977493635655030910611422313959143350073985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G005082P00LogY ^ 2) * q11EdgeS003G005082P00LogH2)) = N3.frac (5728454637660603287560238871240259374613924501763021661470008958150831033915180651953571031730081) (17135649283213151301337668373930275822687901194242623811932480906965092731834266941877430050221955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17135649283213151301337668373930275822687901194242623811932480906965092731834266941877430050221955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17135649283213151301337668373930275822687901194242623811932480906965092731834266941877430050221955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5728454637660603287560238871240259374613924501763021661470008958150831033915180651953571031730081 : Int) * 17135649283213151301337668373930275822687901194242623811932480906965092731834266941877430050221955 = (5728454637660603287560238871240259374613924501763021661470008958150831033915180651953571031730081 : Int) * 17135649283213151301337668373930275822687901194242623811932480906965092731834266941877430050221955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G005082P00LogY ^ 2) * q11EdgeS003G005082P00LogH2)) = q11EdgeS003G005082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082P00LogY ^ 2) 1 4 q11EdgeS003G005082P00LogH2 q11EdgeS003G005082P00LogH1 q11EdgeS003G005082P00LogH2_exact hBridge32
theorem q11EdgeS003G005082P00LogH0_exact : hsum (q11EdgeS003G005082P00LogY ^ 2) 0 6 = q11EdgeS003G005082P00LogH0 := by
  have hBridge1 : q11EdgeS003G005082P00LogY = N3.frac (41009274591) (590765088479) := rfl
  have hInt2 : (590765088479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (590765088479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (349003389765600698533441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (41009274591 : Int) * (41009274591 : Int) * (349003389765600698533441 : Int) = (1681760602480038217281 : Int) * 590765088479 * 590765088479 := rfl
  have hBridge6 : (q11EdgeS003G005082P00LogY * q11EdgeS003G005082P00LogY) = N3.frac (1681760602480038217281) (349003389765600698533441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P00LogY ^ 2) = (q11EdgeS003G005082P00LogY * q11EdgeS003G005082P00LogY) := pow_two q11EdgeS003G005082P00LogY
  have hBridge8 : (q11EdgeS003G005082P00LogY ^ 2) = N3.frac (1681760602480038217281) (349003389765600698533441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082P00LogH0 = N3.frac (1996677858332862446599086954490622533299129161775745966616791945987941217469055085119764738861430187845253080104487208972) (1993466561891958558196217568076673131977750644775981551404725849477839556071549984555098911039997188614545655448346632385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082P00LogH1 = N3.frac (5728454637660603287560238871240259374613924501763021661470008958150831033915180651953571031730081) (17135649283213151301337668373930275822687901194242623811932480906965092731834266941877430050221955) := rfl
  have hInt19 : (349003389765600698533441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17135649283213151301337668373930275822687901194242623811932480906965092731834266941877430050221955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1993466561891958558196217568076673131977750644775981551404725849477839556071549984555098911039997188614545655448346632385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1681760602480038217281 : Int) * (5728454637660603287560238871240259374613924501763021661470008958150831033915180651953571031730081 : Int) * (1993466561891958558196217568076673131977750644775981551404725849477839556071549984555098911039997188614545655448346632385 : Int) = (3211296440903888402869386413949401321378516999764415212066096510101661397505100564665827821432999230707424656140576587 : Int) * 349003389765600698533441 * 17135649283213151301337668373930275822687901194242623811932480906965092731834266941877430050221955 := rfl
  have hBridge23 : ((q11EdgeS003G005082P00LogY ^ 2) * q11EdgeS003G005082P00LogH1) = N3.frac (3211296440903888402869386413949401321378516999764415212066096510101661397505100564665827821432999230707424656140576587) (1993466561891958558196217568076673131977750644775981551404725849477839556071549984555098911039997188614545655448346632385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1993466561891958558196217568076673131977750644775981551404725849477839556071549984555098911039997188614545655448346632385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1993466561891958558196217568076673131977750644775981551404725849477839556071549984555098911039997188614545655448346632385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1993466561891958558196217568076673131977750644775981551404725849477839556071549984555098911039997188614545655448346632385 + (3211296440903888402869386413949401321378516999764415212066096510101661397505100564665827821432999230707424656140576587 : Int) * 1) * (1993466561891958558196217568076673131977750644775981551404725849477839556071549984555098911039997188614545655448346632385 : Int) = (1996677858332862446599086954490622533299129161775745966616791945987941217469055085119764738861430187845253080104487208972 : Int) * 1 * 1993466561891958558196217568076673131977750644775981551404725849477839556071549984555098911039997188614545655448346632385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G005082P00LogY ^ 2) * q11EdgeS003G005082P00LogH1)) = N3.frac (1996677858332862446599086954490622533299129161775745966616791945987941217469055085119764738861430187845253080104487208972) (1993466561891958558196217568076673131977750644775981551404725849477839556071549984555098911039997188614545655448346632385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1993466561891958558196217568076673131977750644775981551404725849477839556071549984555098911039997188614545655448346632385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1993466561891958558196217568076673131977750644775981551404725849477839556071549984555098911039997188614545655448346632385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1996677858332862446599086954490622533299129161775745966616791945987941217469055085119764738861430187845253080104487208972 : Int) * 1993466561891958558196217568076673131977750644775981551404725849477839556071549984555098911039997188614545655448346632385 = (1996677858332862446599086954490622533299129161775745966616791945987941217469055085119764738861430187845253080104487208972 : Int) * 1993466561891958558196217568076673131977750644775981551404725849477839556071549984555098911039997188614545655448346632385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G005082P00LogY ^ 2) * q11EdgeS003G005082P00LogH1)) = q11EdgeS003G005082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082P00LogY ^ 2) 0 5 q11EdgeS003G005082P00LogH1 q11EdgeS003G005082P00LogH0 q11EdgeS003G005082P00LogH1_exact hBridge32
theorem q11EdgeS003G005082P00LogP0_exact : (q11EdgeS003G005082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G005082P00LogP0 := by
  have hBridge1 : q11EdgeS003G005082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G005082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G005082P00LogP1_exact : (q11EdgeS003G005082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G005082P00LogP1 := by
  have hBridge1 : q11EdgeS003G005082P00LogP1 = N3.frac (1681760602480038217281) (349003389765600698533441) := rfl
  have hBridge2 : q11EdgeS003G005082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G005082P00LogY = N3.frac (41009274591) (590765088479) := rfl
  have hInt4 : (590765088479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (590765088479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (349003389765600698533441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (41009274591 : Int) * (41009274591 : Int) * (349003389765600698533441 : Int) = (1681760602480038217281 : Int) * 590765088479 * 590765088479 := rfl
  have hBridge8 : (q11EdgeS003G005082P00LogY * q11EdgeS003G005082P00LogY) = N3.frac (1681760602480038217281) (349003389765600698533441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P00LogY ^ 2) = (q11EdgeS003G005082P00LogY * q11EdgeS003G005082P00LogY) := pow_two q11EdgeS003G005082P00LogY
  have hBridge10 : (q11EdgeS003G005082P00LogY ^ 2) = N3.frac (1681760602480038217281) (349003389765600698533441) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (349003389765600698533441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (349003389765600698533441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1681760602480038217281 : Int) * (349003389765600698533441 : Int) = (1681760602480038217281 : Int) * 1 * 349003389765600698533441 := rfl
  have hBridge15 : (q11EdgeS003G005082P00LogP0 * (q11EdgeS003G005082P00LogY ^ 2)) = N3.frac (1681760602480038217281) (349003389765600698533441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (349003389765600698533441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (349003389765600698533441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1681760602480038217281 : Int) * 349003389765600698533441 = (1681760602480038217281 : Int) * 349003389765600698533441 := rfl
  have hBridge19 : (q11EdgeS003G005082P00LogP0 * (q11EdgeS003G005082P00LogY ^ 2)) = q11EdgeS003G005082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P00LogY ^ 2) 0 q11EdgeS003G005082P00LogP0 q11EdgeS003G005082P00LogP1 q11EdgeS003G005082P00LogP0_exact hBridge19
theorem q11EdgeS003G005082P00LogP2_exact : (q11EdgeS003G005082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G005082P00LogP2 := by
  have hBridge1 : q11EdgeS003G005082P00LogP2 = N3.frac (2828318724054021126785439416374320567032961) (121803366067879798404020907257990808168195300481) := rfl
  have hBridge2 : q11EdgeS003G005082P00LogP1 = N3.frac (1681760602480038217281) (349003389765600698533441) := rfl
  have hBridge3 : q11EdgeS003G005082P00LogY = N3.frac (41009274591) (590765088479) := rfl
  have hInt4 : (590765088479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (590765088479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (349003389765600698533441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (41009274591 : Int) * (41009274591 : Int) * (349003389765600698533441 : Int) = (1681760602480038217281 : Int) * 590765088479 * 590765088479 := rfl
  have hBridge8 : (q11EdgeS003G005082P00LogY * q11EdgeS003G005082P00LogY) = N3.frac (1681760602480038217281) (349003389765600698533441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P00LogY ^ 2) = (q11EdgeS003G005082P00LogY * q11EdgeS003G005082P00LogY) := pow_two q11EdgeS003G005082P00LogY
  have hBridge10 : (q11EdgeS003G005082P00LogY ^ 2) = N3.frac (1681760602480038217281) (349003389765600698533441) := hBridge9.trans hBridge8
  have hInt11 : (349003389765600698533441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (349003389765600698533441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (121803366067879798404020907257990808168195300481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1681760602480038217281 : Int) * (1681760602480038217281 : Int) * (121803366067879798404020907257990808168195300481 : Int) = (2828318724054021126785439416374320567032961 : Int) * 349003389765600698533441 * 349003389765600698533441 := rfl
  have hBridge15 : (q11EdgeS003G005082P00LogP1 * (q11EdgeS003G005082P00LogY ^ 2)) = N3.frac (2828318724054021126785439416374320567032961) (121803366067879798404020907257990808168195300481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (121803366067879798404020907257990808168195300481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (121803366067879798404020907257990808168195300481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2828318724054021126785439416374320567032961 : Int) * 121803366067879798404020907257990808168195300481 = (2828318724054021126785439416374320567032961 : Int) * 121803366067879798404020907257990808168195300481 := rfl
  have hBridge19 : (q11EdgeS003G005082P00LogP1 * (q11EdgeS003G005082P00LogY ^ 2)) = q11EdgeS003G005082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P00LogY ^ 2) 1 q11EdgeS003G005082P00LogP1 q11EdgeS003G005082P00LogP2 q11EdgeS003G005082P00LogP1_exact hBridge19
theorem q11EdgeS003G005082P00LogP3_exact : (q11EdgeS003G005082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G005082P00LogP3 := by
  have hBridge1 : q11EdgeS003G005082P00LogP3 = N3.frac (4756555001370663528900763792557799229778891770788637658006799041) (42509787642550395832933286296727049525299387481506628257623605021885121) := rfl
  have hBridge2 : q11EdgeS003G005082P00LogP2 = N3.frac (2828318724054021126785439416374320567032961) (121803366067879798404020907257990808168195300481) := rfl
  have hBridge3 : q11EdgeS003G005082P00LogY = N3.frac (41009274591) (590765088479) := rfl
  have hInt4 : (590765088479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (590765088479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (349003389765600698533441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (41009274591 : Int) * (41009274591 : Int) * (349003389765600698533441 : Int) = (1681760602480038217281 : Int) * 590765088479 * 590765088479 := rfl
  have hBridge8 : (q11EdgeS003G005082P00LogY * q11EdgeS003G005082P00LogY) = N3.frac (1681760602480038217281) (349003389765600698533441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P00LogY ^ 2) = (q11EdgeS003G005082P00LogY * q11EdgeS003G005082P00LogY) := pow_two q11EdgeS003G005082P00LogY
  have hBridge10 : (q11EdgeS003G005082P00LogY ^ 2) = N3.frac (1681760602480038217281) (349003389765600698533441) := hBridge9.trans hBridge8
  have hInt11 : (121803366067879798404020907257990808168195300481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (349003389765600698533441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (42509787642550395832933286296727049525299387481506628257623605021885121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2828318724054021126785439416374320567032961 : Int) * (1681760602480038217281 : Int) * (42509787642550395832933286296727049525299387481506628257623605021885121 : Int) = (4756555001370663528900763792557799229778891770788637658006799041 : Int) * 121803366067879798404020907257990808168195300481 * 349003389765600698533441 := rfl
  have hBridge15 : (q11EdgeS003G005082P00LogP2 * (q11EdgeS003G005082P00LogY ^ 2)) = N3.frac (4756555001370663528900763792557799229778891770788637658006799041) (42509787642550395832933286296727049525299387481506628257623605021885121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (42509787642550395832933286296727049525299387481506628257623605021885121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (42509787642550395832933286296727049525299387481506628257623605021885121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4756555001370663528900763792557799229778891770788637658006799041 : Int) * 42509787642550395832933286296727049525299387481506628257623605021885121 = (4756555001370663528900763792557799229778891770788637658006799041 : Int) * 42509787642550395832933286296727049525299387481506628257623605021885121 := rfl
  have hBridge19 : (q11EdgeS003G005082P00LogP2 * (q11EdgeS003G005082P00LogY ^ 2)) = q11EdgeS003G005082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P00LogY ^ 2) 2 q11EdgeS003G005082P00LogP2 q11EdgeS003G005082P00LogP3 q11EdgeS003G005082P00LogP2_exact hBridge19
theorem q11EdgeS003G005082P00LogP4_exact : (q11EdgeS003G005082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G005082P00LogP4 := by
  have hBridge1 : q11EdgeS003G005082P00LogP4 = N3.frac (7999386804834566104760590745937414625006803788750119375942603368085429449418860427521) (14836059985465931862630015908164740972024156878132141828512970482220859508081616399893878831361) := rfl
  have hBridge2 : q11EdgeS003G005082P00LogP3 = N3.frac (4756555001370663528900763792557799229778891770788637658006799041) (42509787642550395832933286296727049525299387481506628257623605021885121) := rfl
  have hBridge3 : q11EdgeS003G005082P00LogY = N3.frac (41009274591) (590765088479) := rfl
  have hInt4 : (590765088479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (590765088479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (349003389765600698533441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (41009274591 : Int) * (41009274591 : Int) * (349003389765600698533441 : Int) = (1681760602480038217281 : Int) * 590765088479 * 590765088479 := rfl
  have hBridge8 : (q11EdgeS003G005082P00LogY * q11EdgeS003G005082P00LogY) = N3.frac (1681760602480038217281) (349003389765600698533441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P00LogY ^ 2) = (q11EdgeS003G005082P00LogY * q11EdgeS003G005082P00LogY) := pow_two q11EdgeS003G005082P00LogY
  have hBridge10 : (q11EdgeS003G005082P00LogY ^ 2) = N3.frac (1681760602480038217281) (349003389765600698533441) := hBridge9.trans hBridge8
  have hInt11 : (42509787642550395832933286296727049525299387481506628257623605021885121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (349003389765600698533441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14836059985465931862630015908164740972024156878132141828512970482220859508081616399893878831361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4756555001370663528900763792557799229778891770788637658006799041 : Int) * (1681760602480038217281 : Int) * (14836059985465931862630015908164740972024156878132141828512970482220859508081616399893878831361 : Int) = (7999386804834566104760590745937414625006803788750119375942603368085429449418860427521 : Int) * 42509787642550395832933286296727049525299387481506628257623605021885121 * 349003389765600698533441 := rfl
  have hBridge15 : (q11EdgeS003G005082P00LogP3 * (q11EdgeS003G005082P00LogY ^ 2)) = N3.frac (7999386804834566104760590745937414625006803788750119375942603368085429449418860427521) (14836059985465931862630015908164740972024156878132141828512970482220859508081616399893878831361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14836059985465931862630015908164740972024156878132141828512970482220859508081616399893878831361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14836059985465931862630015908164740972024156878132141828512970482220859508081616399893878831361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7999386804834566104760590745937414625006803788750119375942603368085429449418860427521 : Int) * 14836059985465931862630015908164740972024156878132141828512970482220859508081616399893878831361 = (7999386804834566104760590745937414625006803788750119375942603368085429449418860427521 : Int) * 14836059985465931862630015908164740972024156878132141828512970482220859508081616399893878831361 := rfl
  have hBridge19 : (q11EdgeS003G005082P00LogP3 * (q11EdgeS003G005082P00LogY ^ 2)) = q11EdgeS003G005082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P00LogY ^ 2) 3 q11EdgeS003G005082P00LogP3 q11EdgeS003G005082P00LogP4 q11EdgeS003G005082P00LogP3_exact hBridge19
theorem q11EdgeS003G005082P00LogP5_exact : (q11EdgeS003G005082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G005082P00LogP5 := by
  have hBridge1 : q11EdgeS003G005082P00LogP5 = N3.frac (13453053572369447783884905943819757743059269103650684802504460786162002978076987065752021448727738350190401) (5177835225693398852457707969030319823318832843573978055596690518124258587198831128714542626077914775622196507658043201) := rfl
  have hBridge2 : q11EdgeS003G005082P00LogP4 = N3.frac (7999386804834566104760590745937414625006803788750119375942603368085429449418860427521) (14836059985465931862630015908164740972024156878132141828512970482220859508081616399893878831361) := rfl
  have hBridge3 : q11EdgeS003G005082P00LogY = N3.frac (41009274591) (590765088479) := rfl
  have hInt4 : (590765088479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (590765088479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (349003389765600698533441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (41009274591 : Int) * (41009274591 : Int) * (349003389765600698533441 : Int) = (1681760602480038217281 : Int) * 590765088479 * 590765088479 := rfl
  have hBridge8 : (q11EdgeS003G005082P00LogY * q11EdgeS003G005082P00LogY) = N3.frac (1681760602480038217281) (349003389765600698533441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P00LogY ^ 2) = (q11EdgeS003G005082P00LogY * q11EdgeS003G005082P00LogY) := pow_two q11EdgeS003G005082P00LogY
  have hBridge10 : (q11EdgeS003G005082P00LogY ^ 2) = N3.frac (1681760602480038217281) (349003389765600698533441) := hBridge9.trans hBridge8
  have hInt11 : (14836059985465931862630015908164740972024156878132141828512970482220859508081616399893878831361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (349003389765600698533441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5177835225693398852457707969030319823318832843573978055596690518124258587198831128714542626077914775622196507658043201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7999386804834566104760590745937414625006803788750119375942603368085429449418860427521 : Int) * (1681760602480038217281 : Int) * (5177835225693398852457707969030319823318832843573978055596690518124258587198831128714542626077914775622196507658043201 : Int) = (13453053572369447783884905943819757743059269103650684802504460786162002978076987065752021448727738350190401 : Int) * 14836059985465931862630015908164740972024156878132141828512970482220859508081616399893878831361 * 349003389765600698533441 := rfl
  have hBridge15 : (q11EdgeS003G005082P00LogP4 * (q11EdgeS003G005082P00LogY ^ 2)) = N3.frac (13453053572369447783884905943819757743059269103650684802504460786162002978076987065752021448727738350190401) (5177835225693398852457707969030319823318832843573978055596690518124258587198831128714542626077914775622196507658043201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5177835225693398852457707969030319823318832843573978055596690518124258587198831128714542626077914775622196507658043201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5177835225693398852457707969030319823318832843573978055596690518124258587198831128714542626077914775622196507658043201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13453053572369447783884905943819757743059269103650684802504460786162002978076987065752021448727738350190401 : Int) * 5177835225693398852457707969030319823318832843573978055596690518124258587198831128714542626077914775622196507658043201 = (13453053572369447783884905943819757743059269103650684802504460786162002978076987065752021448727738350190401 : Int) * 5177835225693398852457707969030319823318832843573978055596690518124258587198831128714542626077914775622196507658043201 := rfl
  have hBridge19 : (q11EdgeS003G005082P00LogP4 * (q11EdgeS003G005082P00LogY ^ 2)) = q11EdgeS003G005082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P00LogY ^ 2) 4 q11EdgeS003G005082P00LogP4 q11EdgeS003G005082P00LogP5 q11EdgeS003G005082P00LogP4_exact hBridge19
theorem q11EdgeS003G005082P00LogP6_exact : (q11EdgeS003G005082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G005082P00LogP6 := by
  have hBridge1 : q11EdgeS003G005082P00LogP6 = N3.frac (22624815481064272925299863552078220371217114975999043662811470620970284317775926233701622970944568887784034063541818182958519681) (1807082045414730340118374356427021275915821326535463152071459332919987665166212292530712192028065388153940052395117496636248536241368521184641) := rfl
  have hBridge2 : q11EdgeS003G005082P00LogP5 = N3.frac (13453053572369447783884905943819757743059269103650684802504460786162002978076987065752021448727738350190401) (5177835225693398852457707969030319823318832843573978055596690518124258587198831128714542626077914775622196507658043201) := rfl
  have hBridge3 : q11EdgeS003G005082P00LogY = N3.frac (41009274591) (590765088479) := rfl
  have hInt4 : (590765088479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (590765088479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (349003389765600698533441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (41009274591 : Int) * (41009274591 : Int) * (349003389765600698533441 : Int) = (1681760602480038217281 : Int) * 590765088479 * 590765088479 := rfl
  have hBridge8 : (q11EdgeS003G005082P00LogY * q11EdgeS003G005082P00LogY) = N3.frac (1681760602480038217281) (349003389765600698533441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P00LogY ^ 2) = (q11EdgeS003G005082P00LogY * q11EdgeS003G005082P00LogY) := pow_two q11EdgeS003G005082P00LogY
  have hBridge10 : (q11EdgeS003G005082P00LogY ^ 2) = N3.frac (1681760602480038217281) (349003389765600698533441) := hBridge9.trans hBridge8
  have hInt11 : (5177835225693398852457707969030319823318832843573978055596690518124258587198831128714542626077914775622196507658043201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (349003389765600698533441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1807082045414730340118374356427021275915821326535463152071459332919987665166212292530712192028065388153940052395117496636248536241368521184641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13453053572369447783884905943819757743059269103650684802504460786162002978076987065752021448727738350190401 : Int) * (1681760602480038217281 : Int) * (1807082045414730340118374356427021275915821326535463152071459332919987665166212292530712192028065388153940052395117496636248536241368521184641 : Int) = (22624815481064272925299863552078220371217114975999043662811470620970284317775926233701622970944568887784034063541818182958519681 : Int) * 5177835225693398852457707969030319823318832843573978055596690518124258587198831128714542626077914775622196507658043201 * 349003389765600698533441 := rfl
  have hBridge15 : (q11EdgeS003G005082P00LogP5 * (q11EdgeS003G005082P00LogY ^ 2)) = N3.frac (22624815481064272925299863552078220371217114975999043662811470620970284317775926233701622970944568887784034063541818182958519681) (1807082045414730340118374356427021275915821326535463152071459332919987665166212292530712192028065388153940052395117496636248536241368521184641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1807082045414730340118374356427021275915821326535463152071459332919987665166212292530712192028065388153940052395117496636248536241368521184641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1807082045414730340118374356427021275915821326535463152071459332919987665166212292530712192028065388153940052395117496636248536241368521184641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22624815481064272925299863552078220371217114975999043662811470620970284317775926233701622970944568887784034063541818182958519681 : Int) * 1807082045414730340118374356427021275915821326535463152071459332919987665166212292530712192028065388153940052395117496636248536241368521184641 = (22624815481064272925299863552078220371217114975999043662811470620970284317775926233701622970944568887784034063541818182958519681 : Int) * 1807082045414730340118374356427021275915821326535463152071459332919987665166212292530712192028065388153940052395117496636248536241368521184641 := rfl
  have hBridge19 : (q11EdgeS003G005082P00LogP5 * (q11EdgeS003G005082P00LogY ^ 2)) = q11EdgeS003G005082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P00LogY ^ 2) 5 q11EdgeS003G005082P00LogP5 q11EdgeS003G005082P00LogP6 q11EdgeS003G005082P00LogP5_exact hBridge19
def q11EdgeS003G005082P00LogPositive : QI := ⟨((838571386505 : Rat) / 549755813888), ((1677142773011 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G005082P00LogPositive_exact : logPos q11EdgeS003G005082P00LogArgument q11EdgeS003G005082P00LogK = q11EdgeS003G005082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G005082P00LogArgument q11EdgeS003G005082P00LogK q11EdgeS003G005082P00LogDown q11EdgeS003G005082P00LogUp q11EdgeS003G005082P00LogY q11EdgeS003G005082P00LogH0 q11EdgeS003G005082P00LogP6 q11EdgeS003G005082P00LogPositive
    q11EdgeS003G005082P00LogDown_exact q11EdgeS003G005082P00LogUp_exact q11EdgeS003G005082P00LogY_exact q11EdgeS003G005082P00LogH0_exact q11EdgeS003G005082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082P00LogDown = N3.frac (315887181535) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G005082P00LogUp = N3.frac (1263548726141) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G005082P00LogY = N3.frac (41009274591) (590765088479) := rfl
  have hBridge7 : q11EdgeS003G005082P00LogH0 = N3.frac (1996677858332862446599086954490622533299129161775745966616791945987941217469055085119764738861430187845253080104487208972) (1993466561891958558196217568076673131977750644775981551404725849477839556071549984555098911039997188614545655448346632385) := rfl
  have hBridge8 : q11EdgeS003G005082P00LogP6 = N3.frac (22624815481064272925299863552078220371217114975999043662811470620970284317775926233701622970944568887784034063541818182958519681) (1807082045414730340118374356427021275915821326535463152071459332919987665166212292530712192028065388153940052395117496636248536241368521184641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (315887181535 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 315887181534 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G005082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (590765088479 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 590765088478 rfl
  have hInt15 : (0 : Int) * 590765088479 ≤ (41009274591 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41009274591 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G005082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (590765088479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1993466561891958558196217568076673131977750644775981551404725849477839556071549984555098911039997188614545655448346632385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1177670449816030827271389742247950008668797903920482040349684553205514321292375308280364091631140489039783315567327546695186211792415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (41009274591 : Int) * (1996677858332862446599086954490622533299129161775745966616791945987941217469055085119764738861430187845253080104487208972 : Int) * (1177670449816030827271389742247950008668797903920482040349684553205514321292375308280364091631140489039783315567327546695186211792415 : Int) = (81882310562142153551614031006591860002596028936437227508848740184536722161955326030981310297287799272322694177893434923979946830452 : Int) * 590765088479 * 1993466561891958558196217568076673131977750644775981551404725849477839556071549984555098911039997188614545655448346632385 := rfl
  have hBridge21 : (q11EdgeS003G005082P00LogY * q11EdgeS003G005082P00LogH0) = N3.frac (81882310562142153551614031006591860002596028936437227508848740184536722161955326030981310297287799272322694177893434923979946830452) (1177670449816030827271389742247950008668797903920482040349684553205514321292375308280364091631140489039783315567327546695186211792415) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1177670449816030827271389742247950008668797903920482040349684553205514321292375308280364091631140489039783315567327546695186211792415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1177670449816030827271389742247950008668797903920482040349684553205514321292375308280364091631140489039783315567327546695186211792415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (81882310562142153551614031006591860002596028936437227508848740184536722161955326030981310297287799272322694177893434923979946830452 : Int) * (1177670449816030827271389742247950008668797903920482040349684553205514321292375308280364091631140489039783315567327546695186211792415 : Int) = (163764621124284307103228062013183720005192057872874455017697480369073444323910652061962620594575598544645388355786869847959893660904 : Int) * 1 * 1177670449816030827271389742247950008668797903920482040349684553205514321292375308280364091631140489039783315567327546695186211792415 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G005082P00LogY * q11EdgeS003G005082P00LogH0)) = N3.frac (163764621124284307103228062013183720005192057872874455017697480369073444323910652061962620594575598544645388355786869847959893660904) (1177670449816030827271389742247950008668797903920482040349684553205514321292375308280364091631140489039783315567327546695186211792415) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (590765088479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1807082045414730340118374356427021275915821326535463152071459332919987665166212292530712192028065388153940052395117496636248536241368521184641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1067560984448245465629957190008253906372825657726678039564739904943126830439506031238203618948344087483959873525663483767914351391266312517689826260851039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (41009274591 : Int) * (22624815481064272925299863552078220371217114975999043662811470620970284317775926233701622970944568887784034063541818182958519681 : Int) * (1067560984448245465629957190008253906372825657726678039564739904943126830439506031238203618948344087483959873525663483767914351391266312517689826260851039 : Int) = (927827270633672529313388935422008367913852620929563156121634013759899672439014061327230294777819040159250918417483963876342610361006725471 : Int) * 590765088479 * 1807082045414730340118374356427021275915821326535463152071459332919987665166212292530712192028065388153940052395117496636248536241368521184641 := rfl
  have hBridge31 : (q11EdgeS003G005082P00LogY * q11EdgeS003G005082P00LogP6) = N3.frac (927827270633672529313388935422008367913852620929563156121634013759899672439014061327230294777819040159250918417483963876342610361006725471) (1067560984448245465629957190008253906372825657726678039564739904943126830439506031238203618948344087483959873525663483767914351391266312517689826260851039) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (590765088479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (590765088479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (349003389765600698533441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (41009274591 : Int) * (41009274591 : Int) * (349003389765600698533441 : Int) = (1681760602480038217281 : Int) * 590765088479 * 590765088479 := rfl
  have hBridge36 : (q11EdgeS003G005082P00LogY * q11EdgeS003G005082P00LogY) = N3.frac (1681760602480038217281) (349003389765600698533441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G005082P00LogY ^ 2) = (q11EdgeS003G005082P00LogY * q11EdgeS003G005082P00LogY) := pow_two q11EdgeS003G005082P00LogY
  have hBridge38 : (q11EdgeS003G005082P00LogY ^ 2) = N3.frac (1681760602480038217281) (349003389765600698533441) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (349003389765600698533441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (349003389765600698533441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 349003389765600698533441 - (1681760602480038217281 : Int) * 1) * (349003389765600698533441 : Int) = (347321629163120660316160 : Int) * 1 * 349003389765600698533441 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G005082P00LogY ^ 2)) = N3.frac (347321629163120660316160) (349003389765600698533441) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1067560984448245465629957190008253906372825657726678039564739904943126830439506031238203618948344087483959873525663483767914351391266312517689826260851039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (349003389765600698533441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1062416673369789502989446303662700049725322284237971997284023199737566708679849499795929782058770947829210938454178858186738385560899892201723611725168640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (347321629163120660316160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (927827270633672529313388935422008367913852620929563156121634013759899672439014061327230294777819040159250918417483963876342610361006725471 : Int) * 349003389765600698533441 * (1062416673369789502989446303662700049725322284237971997284023199737566708679849499795929782058770947829210938454178858186738385560899892201723611725168640 : Int) = (927827270633672529313388935422008367913852620929563156121634013759899672439014061327230294777819040159250918417483963876342610361006725471 : Int) * 1067560984448245465629957190008253906372825657726678039564739904943126830439506031238203618948344087483959873525663483767914351391266312517689826260851039 * (347321629163120660316160 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G005082P00LogY * q11EdgeS003G005082P00LogP6) / ((1 : Rat) - (q11EdgeS003G005082P00LogY ^ 2))) = N3.frac (927827270633672529313388935422008367913852620929563156121634013759899672439014061327230294777819040159250918417483963876342610361006725471) (1062416673369789502989446303662700049725322284237971997284023199737566708679849499795929782058770947829210938454178858186738385560899892201723611725168640) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1062416673369789502989446303662700049725322284237971997284023199737566708679849499795929782058770947829210938454178858186738385560899892201723611725168640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (531208336684894751494723151831350024862661142118985998642011599868783354339924749897964891029385473914605469227089429093369192780449946100861805862584320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (927827270633672529313388935422008367913852620929563156121634013759899672439014061327230294777819040159250918417483963876342610361006725471 : Int) * (531208336684894751494723151831350024862661142118985998642011599868783354339924749897964891029385473914605469227089429093369192780449946100861805862584320 : Int) = (927827270633672529313388935422008367913852620929563156121634013759899672439014061327230294777819040159250918417483963876342610361006725471 : Int) * 1 * 1062416673369789502989446303662700049725322284237971997284023199737566708679849499795929782058770947829210938454178858186738385560899892201723611725168640 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G005082P00LogY * q11EdgeS003G005082P00LogP6) / ((1 : Rat) - (q11EdgeS003G005082P00LogY ^ 2)))) = N3.frac (927827270633672529313388935422008367913852620929563156121634013759899672439014061327230294777819040159250918417483963876342610361006725471) (531208336684894751494723151831350024862661142118985998642011599868783354339924749897964891029385473914605469227089429093369192780449946100861805862584320) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS003G005082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G005082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G005082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G005082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1263548726141 : Int) * 274877906944 - (315887181535 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS003G005082P00LogUp - q11EdgeS003G005082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1263548726140 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (315887181535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1263548726140 : Int) = (1 : Int) * 1099511627776 * (315887181535 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G005082P00LogUp - q11EdgeS003G005082P00LogDown) / q11EdgeS003G005082P00LogDown) = N3.frac (1) (1263548726140) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1177670449816030827271389742247950008668797903920482040349684553205514321292375308280364091631140489039783315567327546695186211792415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (531208336684894751494723151831350024862661142118985998642011599868783354339924749897964891029385473914605469227089429093369192780449946100861805862584320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (40903041924736895865093682691013951914424907943161921895434893189896318284174205742143296609262681491424621130485886040189427844094645849766359051418992640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((163764621124284307103228062013183720005192057872874455017697480369073444323910652061962620594575598544645388355786869847959893660904 : Int) * 531208336684894751494723151831350024862661142118985998642011599868783354339924749897964891029385473914605469227089429093369192780449946100861805862584320 - (927827270633672529313388935422008367913852620929563156121634013759899672439014061327230294777819040159250918417483963876342610361006725471 : Int) * 1177670449816030827271389742247950008668797903920482040349684553205514321292375308280364091631140489039783315567327546695186211792415) * (40903041924736895865093682691013951914424907943161921895434893189896318284174205742143296609262681491424621130485886040189427844094645849766359051418992640 : Int) = (5687899500816691570945007454605939393887096024641603378653879516406700862156639542194110778401501880547615277208722103962458614181866038743349868129279597 : Int) * 1177670449816030827271389742247950008668797903920482040349684553205514321292375308280364091631140489039783315567327546695186211792415 * 531208336684894751494723151831350024862661142118985998642011599868783354339924749897964891029385473914605469227089429093369192780449946100861805862584320 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G005082P00LogY * q11EdgeS003G005082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G005082P00LogY * q11EdgeS003G005082P00LogP6) / ((1 : Rat) - (q11EdgeS003G005082P00LogY ^ 2))))) = N3.frac (5687899500816691570945007454605939393887096024641603378653879516406700862156639542194110778401501880547615277208722103962458614181866038743349868129279597) (40903041924736895865093682691013951914424907943161921895434893189896318284174205742143296609262681491424621130485886040189427844094645849766359051418992640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G005082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (40903041924736895865093682691013951914424907943161921895434893189896318284174205742143296609262681491424621130485886040189427844094645849766359051418992640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3900818054650964342603081006146807853167048258129303159278382605542785480897350858892755185056942128317319977806652645129149231347527108170162110464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((5687899500816691570945007454605939393887096024641603378653879516406700862156639542194110778401501880547615277208722103962458614181866038743349868129279597 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 40903041924736895865093682691013951914424907943161921895434893189896318284174205742143296609262681491424621130485886040189427844094645849766359051418992640) * (3900818054650964342603081006146807853167048258129303159278382605542785480897350858892755185056942128317319977806652645129149231347527108170162110464000000000000000000000 : Int) = (5950122439740174076644740047815340395201606518758717101740538454332898393465223157841592551885487905868335169547260952297556624100472739160480895233850166618553475707101 : Int) * 40903041924736895865093682691013951914424907943161921895434893189896318284174205742143296609262681491424621130485886040189427844094645849766359051418992640 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G005082P00LogY * q11EdgeS003G005082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G005082P00LogY * q11EdgeS003G005082P00LogP6) / ((1 : Rat) - (q11EdgeS003G005082P00LogY ^ 2))))) + ((q11EdgeS003G005082P00LogK : Rat) * L2.lo)) = N3.frac (5950122439740174076644740047815340395201606518758717101740538454332898393465223157841592551885487905868335169547260952297556624100472739160480895233850166618553475707101) (3900818054650964342603081006146807853167048258129303159278382605542785480897350858892755185056942128317319977806652645129149231347527108170162110464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1177670449816030827271389742247950008668797903920482040349684553205514321292375308280364091631140489039783315567327546695186211792415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (531208336684894751494723151831350024862661142118985998642011599868783354339924749897964891029385473914605469227089429093369192780449946100861805862584320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (40903041924736895865093682691013951914424907943161921895434893189896318284174205742143296609262681491424621130485886040189427844094645849766359051418992640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((163764621124284307103228062013183720005192057872874455017697480369073444323910652061962620594575598544645388355786869847959893660904 : Int) * 531208336684894751494723151831350024862661142118985998642011599868783354339924749897964891029385473914605469227089429093369192780449946100861805862584320 + (927827270633672529313388935422008367913852620929563156121634013759899672439014061327230294777819040159250918417483963876342610361006725471 : Int) * 1177670449816030827271389742247950008668797903920482040349684553205514321292375308280364091631140489039783315567327546695186211792415) * (40903041924736895865093682691013951914424907943161921895434893189896318284174205742143296609262681491424621130485886040189427844094645849766359051418992640 : Int) = (5687899500816834456344685040175453655783151013930262111957502669132743593794758566743666386566946274013011061340906628603894906712302995505345463165002131 : Int) * 1177670449816030827271389742247950008668797903920482040349684553205514321292375308280364091631140489039783315567327546695186211792415 * 531208336684894751494723151831350024862661142118985998642011599868783354339924749897964891029385473914605469227089429093369192780449946100861805862584320 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G005082P00LogY * q11EdgeS003G005082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G005082P00LogY * q11EdgeS003G005082P00LogP6) / ((1 : Rat) - (q11EdgeS003G005082P00LogY ^ 2))))) = N3.frac (5687899500816834456344685040175453655783151013930262111957502669132743593794758566743666386566946274013011061340906628603894906712302995505345463165002131) (40903041924736895865093682691013951914424907943161921895434893189896318284174205742143296609262681491424621130485886040189427844094645849766359051418992640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (40903041924736895865093682691013951914424907943161921895434893189896318284174205742143296609262681491424621130485886040189427844094645849766359051418992640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1263548726140 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (40903041924736895865093682691013951914424907943161921895434893189896318284174205742143296609262681491424621130485886040189427844094645849766359051418992640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((5687899500816834456344685040175453655783151013930262111957502669132743593794758566743666386566946274013011061340906628603894906712302995505345463165002131 : Int) * 1263548726140 + (1 : Int) * 40903041924736895865093682691013951914424907943161921895434893189896318284174205742143296609262681491424621130485886040189427844094645849766359051418992640) * (40903041924736895865093682691013951914424907943161921895434893189896318284174205742143296609262681491424621130485886040189427844094645849766359051418992640 : Int) = (5687899500849206015176207994541267696483469828716024694312522320639029978178336524995252872347567597357193433792793449616938871507027716531128195746505107 : Int) * 40903041924736895865093682691013951914424907943161921895434893189896318284174205742143296609262681491424621130485886040189427844094645849766359051418992640 * 1263548726140 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G005082P00LogY * q11EdgeS003G005082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G005082P00LogY * q11EdgeS003G005082P00LogP6) / ((1 : Rat) - (q11EdgeS003G005082P00LogY ^ 2))))) + ((q11EdgeS003G005082P00LogUp - q11EdgeS003G005082P00LogDown) / q11EdgeS003G005082P00LogDown)) = N3.frac (5687899500849206015176207994541267696483469828716024694312522320639029978178336524995252872347567597357193433792793449616938871507027716531128195746505107) (40903041924736895865093682691013951914424907943161921895434893189896318284174205742143296609262681491424621130485886040189427844094645849766359051418992640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G005082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (40903041924736895865093682691013951914424907943161921895434893189896318284174205742143296609262681491424621130485886040189427844094645849766359051418992640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (3900818054650964342603081006146807853167048258129303159278382605542785480897350858892755185056942128317319977806652645129149231347527108170162110464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((5687899500849206015176207994541267696483469828716024694312522320639029978178336524995252872347567597357193433792793449616938871507027716531128195746505107 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 40903041924736895865093682691013951914424907943161921895434893189896318284174205742143296609262681491424621130485886040189427844094645849766359051418992640) * (3900818054650964342603081006146807853167048258129303159278382605542785480897350858892755185056942128317319977806652645129149231347527108170162110464000000000000000000000 : Int) = (5950122439743274895690093615299700336143089174232087579368053543379248201186605944514273857819861201489622014735649462871642765647307060169941075831671860201043702271779 : Int) * 40903041924736895865093682691013951914424907943161921895434893189896318284174205742143296609262681491424621130485886040189427844094645849766359051418992640 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G005082P00LogY * q11EdgeS003G005082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G005082P00LogY * q11EdgeS003G005082P00LogP6) / ((1 : Rat) - (q11EdgeS003G005082P00LogY ^ 2))))) + ((q11EdgeS003G005082P00LogUp - q11EdgeS003G005082P00LogDown) / q11EdgeS003G005082P00LogDown)) + ((q11EdgeS003G005082P00LogK : Rat) * L2.hi)) = N3.frac (5950122439743274895690093615299700336143089174232087579368053543379248201186605944514273857819861201489622014735649462871642765647307060169941075831671860201043702271779) (3900818054650964342603081006146807853167048258129303159278382605542785480897350858892755185056942128317319977806652645129149231347527108170162110464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (3900818054650964342603081006146807853167048258129303159278382605542785480897350858892755185056942128317319977806652645129149231347527108170162110464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1677142773010 : Int) * 3900818054650964342603081006146807853167048258129303159278382605542785480897350858892755185056942128317319977806652645129149231347527108170162110464000000000000000000000 ≤ (5950122439740174076644740047815340395201606518758717101740538454332898393465223157841592551885487905868335169547260952297556624100472739160480895233850166618553475707101 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 431204289292954023102812571417296735179943833128125122511915155213432879199756214314909496053392213936759745177559427940500002801899924693419097814549757217093112037376 rfl
  have hInt114 : (5950122439740174076644740047815340395201606518758717101740538454332898393465223157841592551885487905868335169547260952297556624100472739160480895233850166618553475707101 : Int) * 1099511627776 < ((1677142773010 : Int)+1) * 3900818054650964342603081006146807853167048258129303159278382605542785480897350858892755185056942128317319977806652645129149231347527108170162110464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3469613765358010319500268434729511117987104425001178036766467450329352601697594644577845689003549914380560232629093217188649228545627183476743012649450242782906887962623 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G005082P00LogY * q11EdgeS003G005082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G005082P00LogY * q11EdgeS003G005082P00LogP6) / ((1 : Rat) - (q11EdgeS003G005082P00LogY ^ 2))))) + ((q11EdgeS003G005082P00LogK : Rat) * L2.lo))) = N3.frac (1677142773010) 1099511627776 := root129_rdn_cert (1677142773010 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (3900818054650964342603081006146807853167048258129303159278382605542785480897350858892755185056942128317319977806652645129149231347527108170162110464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1677142773011 : Int)-1) * 3900818054650964342603081006146807853167048258129303159278382605542785480897350858892755185056942128317319977806652645129149231347527108170162110464000000000000000000000 < (5950122439743274895690093615299700336143089174232087579368053543379248201186605944514273857819861201489622014735649462871642765647307060169941075831671860201043702271779 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3840590885288477377280076657474117217576513510459831285865579754055634135266537812703140395040144602837524380787201163743446835697178588859282208503471698957237437333503 rfl
  have hInt118 : (5950122439743274895690093615299700336143089174232087579368053543379248201186605944514273857819861201489622014735649462871642765647307060169941075831671860201043702271779 : Int) * 1099511627776 ≤ (1677142773011 : Int) * 3900818054650964342603081006146807853167048258129303159278382605542785480897350858892755185056942128317319977806652645129149231347527108170162110464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60227169362486965323004348672690635590534747669471873412802851487151345630813046189614790016797525479795597019451481385702395650348519310879901960528301042762562666496 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G005082P00LogY * q11EdgeS003G005082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G005082P00LogY * q11EdgeS003G005082P00LogP6) / ((1 : Rat) - (q11EdgeS003G005082P00LogY ^ 2))))) + ((q11EdgeS003G005082P00LogUp - q11EdgeS003G005082P00LogDown) / q11EdgeS003G005082P00LogDown)) + ((q11EdgeS003G005082P00LogK : Rat) * L2.hi))) = N3.frac (1677142773011) 1099511627776 := root129_rup_cert (1677142773011 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G005082P00LogPositive.lo = N3.frac (838571386505) (549755813888) := rfl
  have hBridge121 : q11EdgeS003G005082P00LogPositive.hi = N3.frac (1677142773011) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1677142773010 : Int) * 549755813888 = (838571386505 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G005082P00LogY * q11EdgeS003G005082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G005082P00LogY * q11EdgeS003G005082P00LogP6) / ((1 : Rat) - (q11EdgeS003G005082P00LogY ^ 2))))) + ((q11EdgeS003G005082P00LogK : Rat) * L2.lo))) = q11EdgeS003G005082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1677142773011 : Int) * 1099511627776 = (1677142773011 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G005082P00LogY * q11EdgeS003G005082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G005082P00LogY * q11EdgeS003G005082P00LogP6) / ((1 : Rat) - (q11EdgeS003G005082P00LogY ^ 2))))) + ((q11EdgeS003G005082P00LogUp - q11EdgeS003G005082P00LogDown) / q11EdgeS003G005082P00LogDown)) + ((q11EdgeS003G005082P00LogK : Rat) * L2.hi))) = q11EdgeS003G005082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G005082P00LogValue : QI := ⟨((838571386505 : Rat) / 549755813888), ((1677142773011 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G005082P00LogValue_exact : logI q11EdgeS003G005082P00LogArgument = q11EdgeS003G005082P00LogValue := by
  refine q11LogI082_exact q11EdgeS003G005082P00LogArgument q11EdgeS003G005082P00LogK q11EdgeS003G005082P00LogPositive q11EdgeS003G005082P00LogValue q11EdgeS003G005082P00LogK_exact q11EdgeS003G005082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082P00LogArgument = N3.frac (11707185735532041425376517711635263249121) (2546832302238645700942492969128025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2546832302238645700942492969128025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2546832302238645700942492969128024999999 rfl
  have hInt7 : (0 : Int) * 2546832302238645700942492969128025000000 < (11707185735532041425376517711635263249121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11707185735532041425376517711635263249120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G005082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G005082P00LogPositive.lo = N3.frac (838571386505) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G005082P00LogPositive.hi = N3.frac (1677142773011) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G005082P00LogValue.lo = N3.frac (838571386505) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G005082P00LogValue.hi = N3.frac (1677142773011) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (838571386505 : Int) * 549755813888 = (838571386505 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G005082P00LogPositive.lo = q11EdgeS003G005082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1677142773011 : Int) * 1099511627776 = (1677142773011 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G005082P00LogPositive.hi = q11EdgeS003G005082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G005082P00AtanMagnitude : Rat := ((11959271860506640471 : Rat) / 1228402945000000000)
def q11EdgeS003G005082P00AtanReduced : Rat := ((1228402945000000000 : Rat) / 11959271860506640471)
def q11EdgeS003G005082P00AtanRatio : Rat := ((1228402945000000000 : Rat) / 11959271860506640471)
def q11EdgeS003G005082P00AtanDown : Rat := ((14117114919 : Rat) / 137438953472)
def q11EdgeS003G005082P00AtanUp : Rat := ((112936919353 : Rat) / 1099511627776)
def q11EdgeS003G005082P00AtanIndex : Nat := 0
theorem q11EdgeS003G005082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G005082P00AtanArgument = q11EdgeS003G005082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS003G005082P00AtanArgument = N3.frac (11959271860506640471) (1228402945000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1228402945000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1228402944999999999 rfl
  have hInt5 : (0 : Int) * 1228402945000000000 ≤ (11959271860506640471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11959271860506640471 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G005082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G005082P00AtanMagnitude = N3.frac (11959271860506640471) (1228402945000000000) := rfl
  have hInt8 : (1228402945000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1228402945000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (11959271860506640471 : Int) * 1228402945000000000 = (11959271860506640471 : Int) * 1228402945000000000 := rfl
  have hBridge11 : q11EdgeS003G005082P00AtanArgument = q11EdgeS003G005082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G005082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS003G005082P00AtanMagnitude = q11EdgeS003G005082P00AtanReduced := by
  have hBridge1 : q11EdgeS003G005082P00AtanMagnitude = N3.frac (11959271860506640471) (1228402945000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1228402945000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1228402944999999999 rfl
  have hInt5 : (1 : Int) * 1228402945000000000 < (11959271860506640471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10730868915506640470 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G005082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1228402945000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11959271860506640471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (11959271860506640471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1228402945000000000 * (11959271860506640471 : Int) = (1228402945000000000 : Int) * 1 * (11959271860506640471 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G005082P00AtanMagnitude) = N3.frac (1228402945000000000) (11959271860506640471) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G005082P00AtanReduced = N3.frac (1228402945000000000) (11959271860506640471) := rfl
  have hInt14 : (11959271860506640471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11959271860506640471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1228402945000000000 : Int) * 11959271860506640471 = (1228402945000000000 : Int) * 11959271860506640471 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G005082P00AtanMagnitude) = q11EdgeS003G005082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G005082P00AtanIndex_exact : atIdx q11EdgeS003G005082P00AtanReduced = q11EdgeS003G005082P00AtanIndex := by
  have hBridge1 : q11EdgeS003G005082P00AtanReduced = N3.frac (1228402945000000000) (11959271860506640471) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (11959271860506640471 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11959271860506640470 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1228402945000000000 : Int) * 8 < (1 : Int) * 11959271860506640471 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2132048300506640470 rfl
  have hBridge13 : q11EdgeS003G005082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G005082P00AtanIndex]
theorem q11EdgeS003G005082P00AtanRatio_exact : (q11EdgeS003G005082P00AtanReduced - (q11EdgeS003G005082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS003G005082P00AtanReduced * ((q11EdgeS003G005082P00AtanIndex : Rat) / 4)) = q11EdgeS003G005082P00AtanRatio := by
  have hBridge1 : q11EdgeS003G005082P00AtanReduced = N3.frac (1228402945000000000) (11959271860506640471) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G005082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G005082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G005082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G005082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (11959271860506640471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11959271860506640471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1228402945000000000 : Int) * 1 - (0 : Int) * 11959271860506640471) * (11959271860506640471 : Int) = (1228402945000000000 : Int) * 11959271860506640471 * 1 := rfl
  have hBridge16 : (q11EdgeS003G005082P00AtanReduced - ((q11EdgeS003G005082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (1228402945000000000) (11959271860506640471) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (11959271860506640471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1228402945000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 11959271860506640471 * 1 := rfl
  have hBridge22 : (q11EdgeS003G005082P00AtanReduced * ((q11EdgeS003G005082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G005082P00AtanReduced * ((q11EdgeS003G005082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (11959271860506640471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11959271860506640471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1228402945000000000 : Int) * 1 * (11959271860506640471 : Int) = (1228402945000000000 : Int) * 11959271860506640471 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G005082P00AtanReduced - ((q11EdgeS003G005082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G005082P00AtanReduced * ((q11EdgeS003G005082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1228402945000000000) (11959271860506640471) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G005082P00AtanRatio = N3.frac (1228402945000000000) (11959271860506640471) := rfl
  have hInt35 : (11959271860506640471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (11959271860506640471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1228402945000000000 : Int) * 11959271860506640471 = (1228402945000000000 : Int) * 11959271860506640471 := rfl
  have hBridge38 : ((q11EdgeS003G005082P00AtanReduced - ((q11EdgeS003G005082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G005082P00AtanReduced * ((q11EdgeS003G005082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G005082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G005082P00AtanDown_exact : rdn q11EdgeS003G005082P00AtanRatio = q11EdgeS003G005082P00AtanDown := by
  have hBridge1 : q11EdgeS003G005082P00AtanRatio = N3.frac (1228402945000000000) (11959271860506640471) := rfl
  have hInt2 : 0 < (11959271860506640471 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (112936919352 : Int) * 11959271860506640471 ≤ (1228402945000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3100751586213705208 rfl
  have hInt4 : (1228402945000000000 : Int) * 1099511627776 < ((112936919352 : Int)+1) * 11959271860506640471 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8858520274292935262 rfl
  have hBridge5 : (rdn q11EdgeS003G005082P00AtanRatio) = N3.frac (112936919352) 1099511627776 := root129_rdn_cert (112936919352 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G005082P00AtanDown = N3.frac (14117114919) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (112936919352 : Int) * 137438953472 = (14117114919 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G005082P00AtanRatio) = q11EdgeS003G005082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G005082P00AtanUp_exact : rup q11EdgeS003G005082P00AtanRatio = q11EdgeS003G005082P00AtanUp := by
  have hBridge1 : q11EdgeS003G005082P00AtanRatio = N3.frac (1228402945000000000) (11959271860506640471) := rfl
  have hInt2 : 0 < (11959271860506640471 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((112936919353 : Int)-1) * 11959271860506640471 < (1228402945000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3100751586213705207 rfl
  have hInt4 : (1228402945000000000 : Int) * 1099511627776 ≤ (112936919353 : Int) * 11959271860506640471 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8858520274292935263 rfl
  have hBridge5 : (rup q11EdgeS003G005082P00AtanRatio) = N3.frac (112936919353) 1099511627776 := root129_rup_cert (112936919353 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G005082P00AtanUp = N3.frac (112936919353) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (112936919353 : Int) * 1099511627776 = (112936919353 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G005082P00AtanRatio) = q11EdgeS003G005082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G005082P00AtanH0 : Rat := ((922653693747381776733096769173974722901056297276417264017329077998351768422623552943718835248889771358088762198733 : Rat) / (385 * 2 ^ 370))
def q11EdgeS003G005082P00AtanH1 : Rat := ((48708210968684926240188515082085661737758549312759942579101473244330970993322197266631480361 : Rat) / (1155 * 2 ^ 296))
def q11EdgeS003G005082P00AtanH2 : Rat := ((515099734922102362615425391598921786310095767473057647163594790092653 : Rat) / (385 * 2 ^ 222))
def q11EdgeS003G005082P00AtanH3 : Rat := ((3893001472523660673578817365155462997556029991 : Rat) / (77 * 2 ^ 148))
def q11EdgeS003G005082P00AtanH4 : Rat := ((205990488843538118013575 : Rat) / (99 * 2 ^ 74))
def q11EdgeS003G005082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G005082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G005082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G005082P00AtanP1 : Rat := ((199292933636252376561 : Rat) / (1 * 2 ^ 74))
def q11EdgeS003G005082P00AtanP2 : Rat := ((39717673397343693910941373505520542186721 : Rat) / (1 * 2 ^ 148))
def q11EdgeS003G005082P00AtanP3 : Rat := ((7915451648563163259099279232326674117770866362399496065846481 : Rat) / (1 * 2 ^ 222))
def q11EdgeS003G005082P00AtanP4 : Rat := ((1577493580098062964615732280918125918875741444258318215409118788622366280428731841 : Rat) / (1 * 2 ^ 296))
def q11EdgeS003G005082P00AtanP5 : Rat := ((314383323370097435184057276876330161099549461922838629956526550877006565598680419145590068823622778801 : Rat) / (1 * 2 ^ 370))
def q11EdgeS003G005082P00AtanP6 : Rat := ((62654374800741298998978034446664016952802772732846668304512693929789626826609627832954961278448929624571059882911060083361 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS003G005082P00AtanH6_exact : hsum (-q11EdgeS003G005082P00AtanDown ^ 2) 6 0 = q11EdgeS003G005082P00AtanH6 := by
  have hBridge1 : q11EdgeS003G005082P00AtanDown = N3.frac (14117114919) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14117114919 : Int) * (14117114919 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (199292933636252376561 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G005082P00AtanDown * q11EdgeS003G005082P00AtanDown) = N3.frac (199292933636252376561) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P00AtanDown ^ 2) = (q11EdgeS003G005082P00AtanDown * q11EdgeS003G005082P00AtanDown) := pow_two q11EdgeS003G005082P00AtanDown
  have hBridge8 : (q11EdgeS003G005082P00AtanDown ^ 2) = N3.frac (199292933636252376561) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082P00AtanDown ^ 2)) = N3.frac (-199292933636252376561) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (199292933636252376561) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G005082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G005082P00AtanH5_exact : hsum (-q11EdgeS003G005082P00AtanDown ^ 2) 5 1 = q11EdgeS003G005082P00AtanH5 := by
  have hBridge1 : q11EdgeS003G005082P00AtanDown = N3.frac (14117114919) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14117114919 : Int) * (14117114919 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (199292933636252376561 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G005082P00AtanDown * q11EdgeS003G005082P00AtanDown) = N3.frac (199292933636252376561) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P00AtanDown ^ 2) = (q11EdgeS003G005082P00AtanDown * q11EdgeS003G005082P00AtanDown) := pow_two q11EdgeS003G005082P00AtanDown
  have hBridge8 : (q11EdgeS003G005082P00AtanDown ^ 2) = N3.frac (199292933636252376561) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082P00AtanDown ^ 2)) = N3.frac (-199292933636252376561) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (199292933636252376561) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-199292933636252376561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G005082P00AtanDown ^ 2)) * q11EdgeS003G005082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G005082P00AtanDown ^ 2)) * q11EdgeS003G005082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G005082P00AtanDown ^ 2)) * q11EdgeS003G005082P00AtanH6)) = q11EdgeS003G005082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082P00AtanDown ^ 2) 5 0 q11EdgeS003G005082P00AtanH6 q11EdgeS003G005082P00AtanH5 q11EdgeS003G005082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4b8f2babb4e4be3e : q11EdgeS003G005082P00AtanH4 = N3.frac (205990488843538118013575) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS003G005082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P00AtanH4_exact : hsum (-q11EdgeS003G005082P00AtanDown ^ 2) 4 2 = q11EdgeS003G005082P00AtanH4 := by
  have hBridge1 : q11EdgeS003G005082P00AtanDown = N3.frac (14117114919) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14117114919 : Int) * (14117114919 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (199292933636252376561 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G005082P00AtanDown * q11EdgeS003G005082P00AtanDown) = N3.frac (199292933636252376561) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P00AtanDown ^ 2) = (q11EdgeS003G005082P00AtanDown * q11EdgeS003G005082P00AtanDown) := pow_two q11EdgeS003G005082P00AtanDown
  have hBridge8 : (q11EdgeS003G005082P00AtanDown ^ 2) = N3.frac (199292933636252376561) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082P00AtanDown ^ 2)) = N3.frac (-199292933636252376561) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (199292933636252376561) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082P00AtanH4 = N3.frac (205990488843538118013575) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_4b8f2babb4e4be3e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-199292933636252376561 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-199292933636252376561 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G005082P00AtanDown ^ 2)) * q11EdgeS003G005082P00AtanH5) = N3.frac (-199292933636252376561) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-199292933636252376561 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (205990488843538118013575 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G005082P00AtanDown ^ 2)) * q11EdgeS003G005082P00AtanH5)) = N3.frac (205990488843538118013575) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (205990488843538118013575 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (205990488843538118013575 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G005082P00AtanDown ^ 2)) * q11EdgeS003G005082P00AtanH5)) = q11EdgeS003G005082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082P00AtanDown ^ 2) 4 1 q11EdgeS003G005082P00AtanH5 q11EdgeS003G005082P00AtanH4 q11EdgeS003G005082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_697632ce27acd39a : q11EdgeS003G005082P00AtanH3 = N3.frac (3893001472523660673578817365155462997556029991) (((77 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS003G005082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P00AtanH3_exact : hsum (-q11EdgeS003G005082P00AtanDown ^ 2) 3 3 = q11EdgeS003G005082P00AtanH3 := by
  have hBridge1 : q11EdgeS003G005082P00AtanDown = N3.frac (14117114919) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14117114919 : Int) * (14117114919 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (199292933636252376561 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G005082P00AtanDown * q11EdgeS003G005082P00AtanDown) = N3.frac (199292933636252376561) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P00AtanDown ^ 2) = (q11EdgeS003G005082P00AtanDown * q11EdgeS003G005082P00AtanDown) := pow_two q11EdgeS003G005082P00AtanDown
  have hBridge8 : (q11EdgeS003G005082P00AtanDown ^ 2) = N3.frac (199292933636252376561) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082P00AtanDown ^ 2)) = N3.frac (-199292933636252376561) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (199292933636252376561) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082P00AtanH3 = N3.frac (3893001472523660673578817365155462997556029991) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_697632ce27acd39a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082P00AtanH4 = N3.frac (205990488843538118013575) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_4b8f2babb4e4be3e
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-199292933636252376561 : Int) * (205990488843538118013575 : Int) * (((11 * 2 ^ 148 : Nat) : Int) : Int) = (-4561383202532714190209864404378375356646175 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G005082P00AtanDown ^ 2)) * q11EdgeS003G005082P00AtanH4) = N3.frac (-4561383202532714190209864404378375356646175) (((11 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 148 : Nat) : Int) + (-4561383202532714190209864404378375356646175 : Int) * 7) * (((77 * 2 ^ 148 : Nat) : Int) : Int) = (3893001472523660673578817365155462997556029991 : Int) * 7 * ((11 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G005082P00AtanDown ^ 2)) * q11EdgeS003G005082P00AtanH4)) = N3.frac (3893001472523660673578817365155462997556029991) (((77 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (3893001472523660673578817365155462997556029991 : Int) * ((77 * 2 ^ 148 : Nat) : Int) = (3893001472523660673578817365155462997556029991 : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G005082P00AtanDown ^ 2)) * q11EdgeS003G005082P00AtanH4)) = q11EdgeS003G005082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082P00AtanDown ^ 2) 3 2 q11EdgeS003G005082P00AtanH4 q11EdgeS003G005082P00AtanH3 q11EdgeS003G005082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5be4183ea9138277 : q11EdgeS003G005082P00AtanH2 = N3.frac (515099734922102362615425391598921786310095767473057647163594790092653) (((385 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS003G005082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P00AtanH2_exact : hsum (-q11EdgeS003G005082P00AtanDown ^ 2) 2 4 = q11EdgeS003G005082P00AtanH2 := by
  have hBridge1 : q11EdgeS003G005082P00AtanDown = N3.frac (14117114919) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14117114919 : Int) * (14117114919 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (199292933636252376561 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G005082P00AtanDown * q11EdgeS003G005082P00AtanDown) = N3.frac (199292933636252376561) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P00AtanDown ^ 2) = (q11EdgeS003G005082P00AtanDown * q11EdgeS003G005082P00AtanDown) := pow_two q11EdgeS003G005082P00AtanDown
  have hBridge8 : (q11EdgeS003G005082P00AtanDown ^ 2) = N3.frac (199292933636252376561) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082P00AtanDown ^ 2)) = N3.frac (-199292933636252376561) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (199292933636252376561) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082P00AtanH2 = N3.frac (515099734922102362615425391598921786310095767473057647163594790092653) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_5be4183ea9138277
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082P00AtanH3 = N3.frac (3893001472523660673578817365155462997556029991) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_697632ce27acd39a
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-199292933636252376561 : Int) * (3893001472523660673578817365155462997556029991 : Int) * (((77 * 2 ^ 222 : Nat) : Int) : Int) = (-775847684109490686382929765241220831483852532169674619529941440951 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G005082P00AtanDown ^ 2)) * q11EdgeS003G005082P00AtanH3) = N3.frac (-775847684109490686382929765241220831483852532169674619529941440951) (((77 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 222 : Nat) : Int) + (-775847684109490686382929765241220831483852532169674619529941440951 : Int) * 5) * (((385 * 2 ^ 222 : Nat) : Int) : Int) = (515099734922102362615425391598921786310095767473057647163594790092653 : Int) * 5 * ((77 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G005082P00AtanDown ^ 2)) * q11EdgeS003G005082P00AtanH3)) = N3.frac (515099734922102362615425391598921786310095767473057647163594790092653) (((385 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (515099734922102362615425391598921786310095767473057647163594790092653 : Int) * ((385 * 2 ^ 222 : Nat) : Int) = (515099734922102362615425391598921786310095767473057647163594790092653 : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G005082P00AtanDown ^ 2)) * q11EdgeS003G005082P00AtanH3)) = q11EdgeS003G005082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082P00AtanDown ^ 2) 2 3 q11EdgeS003G005082P00AtanH3 q11EdgeS003G005082P00AtanH2 q11EdgeS003G005082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_dbd8bae16c497a07 : q11EdgeS003G005082P00AtanH1 = N3.frac (48708210968684926240188515082085661737758549312759942579101473244330970993322197266631480361) (((1155 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS003G005082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P00AtanH1_exact : hsum (-q11EdgeS003G005082P00AtanDown ^ 2) 1 5 = q11EdgeS003G005082P00AtanH1 := by
  have hBridge1 : q11EdgeS003G005082P00AtanDown = N3.frac (14117114919) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14117114919 : Int) * (14117114919 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (199292933636252376561 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G005082P00AtanDown * q11EdgeS003G005082P00AtanDown) = N3.frac (199292933636252376561) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P00AtanDown ^ 2) = (q11EdgeS003G005082P00AtanDown * q11EdgeS003G005082P00AtanDown) := pow_two q11EdgeS003G005082P00AtanDown
  have hBridge8 : (q11EdgeS003G005082P00AtanDown ^ 2) = N3.frac (199292933636252376561) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082P00AtanDown ^ 2)) = N3.frac (-199292933636252376561) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (199292933636252376561) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082P00AtanH1 = N3.frac (48708210968684926240188515082085661737758549312759942579101473244330970993322197266631480361) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_dbd8bae16c497a07
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082P00AtanH2 = N3.frac (515099734922102362615425391598921786310095767473057647163594790092653) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_5be4183ea9138277
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-199292933636252376561 : Int) * (515099734922102362615425391598921786310095767473057647163594790092653 : Int) * (((385 * 2 ^ 296 : Nat) : Int) : Int) = (-102655737287881736881986431755000087514136303275549483943552106086276344077697408635506333 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G005082P00AtanDown ^ 2)) * q11EdgeS003G005082P00AtanH2) = N3.frac (-102655737287881736881986431755000087514136303275549483943552106086276344077697408635506333) (((385 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 296 : Nat) : Int) + (-102655737287881736881986431755000087514136303275549483943552106086276344077697408635506333 : Int) * 3) * (((1155 * 2 ^ 296 : Nat) : Int) : Int) = (48708210968684926240188515082085661737758549312759942579101473244330970993322197266631480361 : Int) * 3 * ((385 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G005082P00AtanDown ^ 2)) * q11EdgeS003G005082P00AtanH2)) = N3.frac (48708210968684926240188515082085661737758549312759942579101473244330970993322197266631480361) (((1155 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (48708210968684926240188515082085661737758549312759942579101473244330970993322197266631480361 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) = (48708210968684926240188515082085661737758549312759942579101473244330970993322197266631480361 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G005082P00AtanDown ^ 2)) * q11EdgeS003G005082P00AtanH2)) = q11EdgeS003G005082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082P00AtanDown ^ 2) 1 4 q11EdgeS003G005082P00AtanH2 q11EdgeS003G005082P00AtanH1 q11EdgeS003G005082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0b015eeaa6ec189e : q11EdgeS003G005082P00AtanH0 = N3.frac (922653693747381776733096769173974722901056297276417264017329077998351768422623552943718835248889771358088762198733) (((385 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS003G005082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P00AtanH0_exact : hsum (-q11EdgeS003G005082P00AtanDown ^ 2) 0 6 = q11EdgeS003G005082P00AtanH0 := by
  have hBridge1 : q11EdgeS003G005082P00AtanDown = N3.frac (14117114919) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14117114919 : Int) * (14117114919 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (199292933636252376561 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G005082P00AtanDown * q11EdgeS003G005082P00AtanDown) = N3.frac (199292933636252376561) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P00AtanDown ^ 2) = (q11EdgeS003G005082P00AtanDown * q11EdgeS003G005082P00AtanDown) := pow_two q11EdgeS003G005082P00AtanDown
  have hBridge8 : (q11EdgeS003G005082P00AtanDown ^ 2) = N3.frac (199292933636252376561) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082P00AtanDown ^ 2)) = N3.frac (-199292933636252376561) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (199292933636252376561) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082P00AtanH0 = N3.frac (922653693747381776733096769173974722901056297276417264017329077998351768422623552943718835248889771358088762198733) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_0b015eeaa6ec189e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082P00AtanH1 = N3.frac (48708210968684926240188515082085661737758549312759942579101473244330970993322197266631480361) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_dbd8bae16c497a07
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-199292933636252376561 : Int) * (48708210968684926240188515082085661737758549312759942579101473244330970993322197266631480361 : Int) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (-3235734085374235030052061304253506771532790805198761810313314618506317638559679807409857874321442125221282739507 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G005082P00AtanDown ^ 2)) * q11EdgeS003G005082P00AtanH1) = N3.frac (-3235734085374235030052061304253506771532790805198761810313314618506317638559679807409857874321442125221282739507) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 370 : Nat) : Int) + (-3235734085374235030052061304253506771532790805198761810313314618506317638559679807409857874321442125221282739507 : Int) * 1) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (922653693747381776733096769173974722901056297276417264017329077998351768422623552943718835248889771358088762198733 : Int) * 1 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G005082P00AtanDown ^ 2)) * q11EdgeS003G005082P00AtanH1)) = N3.frac (922653693747381776733096769173974722901056297276417264017329077998351768422623552943718835248889771358088762198733) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (922653693747381776733096769173974722901056297276417264017329077998351768422623552943718835248889771358088762198733 : Int) * ((385 * 2 ^ 370 : Nat) : Int) = (922653693747381776733096769173974722901056297276417264017329077998351768422623552943718835248889771358088762198733 : Int) * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G005082P00AtanDown ^ 2)) * q11EdgeS003G005082P00AtanH1)) = q11EdgeS003G005082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082P00AtanDown ^ 2) 0 5 q11EdgeS003G005082P00AtanH1 q11EdgeS003G005082P00AtanH0 q11EdgeS003G005082P00AtanH1_exact hBridge33
theorem q11EdgeS003G005082P00AtanP0_exact : (q11EdgeS003G005082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G005082P00AtanP0 := by
  have hBridge1 : q11EdgeS003G005082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G005082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e1d85d4a4b438bc5 : q11EdgeS003G005082P00AtanP1 = N3.frac (199292933636252376561) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS003G005082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P00AtanP1_exact : (q11EdgeS003G005082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G005082P00AtanP1 := by
  have hBridge1 : q11EdgeS003G005082P00AtanP1 = N3.frac (199292933636252376561) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_e1d85d4a4b438bc5
  have hBridge2 : q11EdgeS003G005082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G005082P00AtanDown = N3.frac (14117114919) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14117114919 : Int) * (14117114919 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (199292933636252376561 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G005082P00AtanDown * q11EdgeS003G005082P00AtanDown) = N3.frac (199292933636252376561) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P00AtanDown ^ 2) = (q11EdgeS003G005082P00AtanDown * q11EdgeS003G005082P00AtanDown) := pow_two q11EdgeS003G005082P00AtanDown
  have hBridge10 : (q11EdgeS003G005082P00AtanDown ^ 2) = N3.frac (199292933636252376561) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (199292933636252376561 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (199292933636252376561 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082P00AtanP0 * (q11EdgeS003G005082P00AtanDown ^ 2)) = N3.frac (199292933636252376561) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (199292933636252376561 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (199292933636252376561 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082P00AtanP0 * (q11EdgeS003G005082P00AtanDown ^ 2)) = q11EdgeS003G005082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P00AtanDown ^ 2) 0 q11EdgeS003G005082P00AtanP0 q11EdgeS003G005082P00AtanP1 q11EdgeS003G005082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_826e0f32084099d1 : q11EdgeS003G005082P00AtanP2 = N3.frac (39717673397343693910941373505520542186721) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS003G005082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P00AtanP2_exact : (q11EdgeS003G005082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G005082P00AtanP2 := by
  have hBridge1 : q11EdgeS003G005082P00AtanP2 = N3.frac (39717673397343693910941373505520542186721) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_826e0f32084099d1
  have hBridge2 : q11EdgeS003G005082P00AtanP1 = N3.frac (199292933636252376561) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_e1d85d4a4b438bc5
  have hBridge3 : q11EdgeS003G005082P00AtanDown = N3.frac (14117114919) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14117114919 : Int) * (14117114919 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (199292933636252376561 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G005082P00AtanDown * q11EdgeS003G005082P00AtanDown) = N3.frac (199292933636252376561) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P00AtanDown ^ 2) = (q11EdgeS003G005082P00AtanDown * q11EdgeS003G005082P00AtanDown) := pow_two q11EdgeS003G005082P00AtanDown
  have hBridge10 : (q11EdgeS003G005082P00AtanDown ^ 2) = N3.frac (199292933636252376561) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (199292933636252376561 : Int) * (199292933636252376561 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (39717673397343693910941373505520542186721 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082P00AtanP1 * (q11EdgeS003G005082P00AtanDown ^ 2)) = N3.frac (39717673397343693910941373505520542186721) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (39717673397343693910941373505520542186721 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (39717673397343693910941373505520542186721 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082P00AtanP1 * (q11EdgeS003G005082P00AtanDown ^ 2)) = q11EdgeS003G005082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P00AtanDown ^ 2) 1 q11EdgeS003G005082P00AtanP1 q11EdgeS003G005082P00AtanP2 q11EdgeS003G005082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_656a96d26e0e37f8 : q11EdgeS003G005082P00AtanP3 = N3.frac (7915451648563163259099279232326674117770866362399496065846481) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS003G005082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P00AtanP3_exact : (q11EdgeS003G005082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G005082P00AtanP3 := by
  have hBridge1 : q11EdgeS003G005082P00AtanP3 = N3.frac (7915451648563163259099279232326674117770866362399496065846481) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_656a96d26e0e37f8
  have hBridge2 : q11EdgeS003G005082P00AtanP2 = N3.frac (39717673397343693910941373505520542186721) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_826e0f32084099d1
  have hBridge3 : q11EdgeS003G005082P00AtanDown = N3.frac (14117114919) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14117114919 : Int) * (14117114919 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (199292933636252376561 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G005082P00AtanDown * q11EdgeS003G005082P00AtanDown) = N3.frac (199292933636252376561) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P00AtanDown ^ 2) = (q11EdgeS003G005082P00AtanDown * q11EdgeS003G005082P00AtanDown) := pow_two q11EdgeS003G005082P00AtanDown
  have hBridge10 : (q11EdgeS003G005082P00AtanDown ^ 2) = N3.frac (199292933636252376561) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (39717673397343693910941373505520542186721 : Int) * (199292933636252376561 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (7915451648563163259099279232326674117770866362399496065846481 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082P00AtanP2 * (q11EdgeS003G005082P00AtanDown ^ 2)) = N3.frac (7915451648563163259099279232326674117770866362399496065846481) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7915451648563163259099279232326674117770866362399496065846481 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (7915451648563163259099279232326674117770866362399496065846481 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082P00AtanP2 * (q11EdgeS003G005082P00AtanDown ^ 2)) = q11EdgeS003G005082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P00AtanDown ^ 2) 2 q11EdgeS003G005082P00AtanP2 q11EdgeS003G005082P00AtanP3 q11EdgeS003G005082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9009602eb45a5576 : q11EdgeS003G005082P00AtanP4 = N3.frac (1577493580098062964615732280918125918875741444258318215409118788622366280428731841) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS003G005082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P00AtanP4_exact : (q11EdgeS003G005082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G005082P00AtanP4 := by
  have hBridge1 : q11EdgeS003G005082P00AtanP4 = N3.frac (1577493580098062964615732280918125918875741444258318215409118788622366280428731841) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_9009602eb45a5576
  have hBridge2 : q11EdgeS003G005082P00AtanP3 = N3.frac (7915451648563163259099279232326674117770866362399496065846481) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_656a96d26e0e37f8
  have hBridge3 : q11EdgeS003G005082P00AtanDown = N3.frac (14117114919) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14117114919 : Int) * (14117114919 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (199292933636252376561 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G005082P00AtanDown * q11EdgeS003G005082P00AtanDown) = N3.frac (199292933636252376561) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P00AtanDown ^ 2) = (q11EdgeS003G005082P00AtanDown * q11EdgeS003G005082P00AtanDown) := pow_two q11EdgeS003G005082P00AtanDown
  have hBridge10 : (q11EdgeS003G005082P00AtanDown ^ 2) = N3.frac (199292933636252376561) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7915451648563163259099279232326674117770866362399496065846481 : Int) * (199292933636252376561 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (1577493580098062964615732280918125918875741444258318215409118788622366280428731841 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082P00AtanP3 * (q11EdgeS003G005082P00AtanDown ^ 2)) = N3.frac (1577493580098062964615732280918125918875741444258318215409118788622366280428731841) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1577493580098062964615732280918125918875741444258318215409118788622366280428731841 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (1577493580098062964615732280918125918875741444258318215409118788622366280428731841 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082P00AtanP3 * (q11EdgeS003G005082P00AtanDown ^ 2)) = q11EdgeS003G005082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P00AtanDown ^ 2) 3 q11EdgeS003G005082P00AtanP3 q11EdgeS003G005082P00AtanP4 q11EdgeS003G005082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9f8fb4dcd50f0f7b : q11EdgeS003G005082P00AtanP5 = N3.frac (314383323370097435184057276876330161099549461922838629956526550877006565598680419145590068823622778801) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS003G005082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P00AtanP5_exact : (q11EdgeS003G005082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G005082P00AtanP5 := by
  have hBridge1 : q11EdgeS003G005082P00AtanP5 = N3.frac (314383323370097435184057276876330161099549461922838629956526550877006565598680419145590068823622778801) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_9f8fb4dcd50f0f7b
  have hBridge2 : q11EdgeS003G005082P00AtanP4 = N3.frac (1577493580098062964615732280918125918875741444258318215409118788622366280428731841) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_9009602eb45a5576
  have hBridge3 : q11EdgeS003G005082P00AtanDown = N3.frac (14117114919) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14117114919 : Int) * (14117114919 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (199292933636252376561 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G005082P00AtanDown * q11EdgeS003G005082P00AtanDown) = N3.frac (199292933636252376561) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P00AtanDown ^ 2) = (q11EdgeS003G005082P00AtanDown * q11EdgeS003G005082P00AtanDown) := pow_two q11EdgeS003G005082P00AtanDown
  have hBridge10 : (q11EdgeS003G005082P00AtanDown ^ 2) = N3.frac (199292933636252376561) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1577493580098062964615732280918125918875741444258318215409118788622366280428731841 : Int) * (199292933636252376561 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (314383323370097435184057276876330161099549461922838629956526550877006565598680419145590068823622778801 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082P00AtanP4 * (q11EdgeS003G005082P00AtanDown ^ 2)) = N3.frac (314383323370097435184057276876330161099549461922838629956526550877006565598680419145590068823622778801) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (314383323370097435184057276876330161099549461922838629956526550877006565598680419145590068823622778801 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (314383323370097435184057276876330161099549461922838629956526550877006565598680419145590068823622778801 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082P00AtanP4 * (q11EdgeS003G005082P00AtanDown ^ 2)) = q11EdgeS003G005082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P00AtanDown ^ 2) 4 q11EdgeS003G005082P00AtanP4 q11EdgeS003G005082P00AtanP5 q11EdgeS003G005082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f49a1d83572b49ad : q11EdgeS003G005082P00AtanP6 = N3.frac (62654374800741298998978034446664016952802772732846668304512693929789626826609627832954961278448929624571059882911060083361) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS003G005082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P00AtanP6_exact : (q11EdgeS003G005082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G005082P00AtanP6 := by
  have hBridge1 : q11EdgeS003G005082P00AtanP6 = N3.frac (62654374800741298998978034446664016952802772732846668304512693929789626826609627832954961278448929624571059882911060083361) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_f49a1d83572b49ad
  have hBridge2 : q11EdgeS003G005082P00AtanP5 = N3.frac (314383323370097435184057276876330161099549461922838629956526550877006565598680419145590068823622778801) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_9f8fb4dcd50f0f7b
  have hBridge3 : q11EdgeS003G005082P00AtanDown = N3.frac (14117114919) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14117114919 : Int) * (14117114919 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (199292933636252376561 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G005082P00AtanDown * q11EdgeS003G005082P00AtanDown) = N3.frac (199292933636252376561) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P00AtanDown ^ 2) = (q11EdgeS003G005082P00AtanDown * q11EdgeS003G005082P00AtanDown) := pow_two q11EdgeS003G005082P00AtanDown
  have hBridge10 : (q11EdgeS003G005082P00AtanDown ^ 2) = N3.frac (199292933636252376561) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (314383323370097435184057276876330161099549461922838629956526550877006565598680419145590068823622778801 : Int) * (199292933636252376561 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (62654374800741298998978034446664016952802772732846668304512693929789626826609627832954961278448929624571059882911060083361 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082P00AtanP5 * (q11EdgeS003G005082P00AtanDown ^ 2)) = N3.frac (62654374800741298998978034446664016952802772732846668304512693929789626826609627832954961278448929624571059882911060083361) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (62654374800741298998978034446664016952802772732846668304512693929789626826609627832954961278448929624571059882911060083361 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (62654374800741298998978034446664016952802772732846668304512693929789626826609627832954961278448929624571059882911060083361 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082P00AtanP5 * (q11EdgeS003G005082P00AtanDown ^ 2)) = q11EdgeS003G005082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P00AtanDown ^ 2) 5 q11EdgeS003G005082P00AtanP5 q11EdgeS003G005082P00AtanP6 q11EdgeS003G005082P00AtanP5_exact hBridge19
def q11EdgeS003G005082P00AtanSeries : QI := ⟨((3198509951232424037982244082335251254134820193405277991538670697658451914419079478103578632068709933126016608116110371187983466114735489697679506169 : Rat) / (5005 * 2 ^ 481)), ((3198509951261525632024823948877651891025088024013289054631365713548822403087084551704842305575536827897705178982245986621633971774818462905880708359 : Rat) / (5005 * 2 ^ 481))⟩
def q11EdgeS003G005082P00AtanShifted : QI := ⟨((3198509951232424037982244082335251254134820193405277991538670697658451914419079478103578632068709933126016608116110371187983466114735489697679506169 : Rat) / (5005 * 2 ^ 481)), ((3198509951261525632024823948877651891025088024013289054631365713548822403087084551704842305575536827897705178982245986621633971774818462905880708359 : Rat) / (5005 * 2 ^ 481))⟩
def q11EdgeS003G005082P00AtanPositive : QI := ⟨((875221975716307677408874378436430510100837741911828246084068968378335664930069162870446857950400307418196784597863317441391470284451969659741137876735750022452821 : Rat) / (95462799072265625 * 2 ^ 481)), ((875221975716862746267952278016159896393694278242226024341351461071869606099207229723598437407392574341313657219866174432018756119006820708861437661829980267653547 : Rat) / (95462799072265625 * 2 ^ 481))⟩
def q11EdgeS003G005082P00AtanValue : QI := ⟨((807283295465 : Rat) / 549755813888), ((403641647733 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_6b44af4ad9ec9c03 : q11EdgeS003G005082P00AtanSeries.lo = N3.frac (3198509951232424037982244082335251254134820193405277991538670697658451914419079478103578632068709933126016608116110371187983466114735489697679506169) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G005082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_227dc092faa6940b : q11EdgeS003G005082P00AtanSeries.hi = N3.frac (3198509951261525632024823948877651891025088024013289054631365713548822403087084551704842305575536827897705178982245986621633971774818462905880708359) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G005082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P00AtanSeries_exact : atser q11EdgeS003G005082P00AtanRatio = q11EdgeS003G005082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G005082P00AtanRatio q11EdgeS003G005082P00AtanDown q11EdgeS003G005082P00AtanUp q11EdgeS003G005082P00AtanH0 q11EdgeS003G005082P00AtanP6 q11EdgeS003G005082P00AtanSeries
    q11EdgeS003G005082P00AtanDown_exact q11EdgeS003G005082P00AtanUp_exact q11EdgeS003G005082P00AtanH0_exact q11EdgeS003G005082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082P00AtanDown = N3.frac (14117114919) (137438953472) := rfl
  have hBridge5 : q11EdgeS003G005082P00AtanUp = N3.frac (112936919353) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G005082P00AtanH0 = N3.frac (922653693747381776733096769173974722901056297276417264017329077998351768422623552943718835248889771358088762198733) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_0b015eeaa6ec189e
  have hBridge7 : q11EdgeS003G005082P00AtanP6 = N3.frac (62654374800741298998978034446664016952802772732846668304512693929789626826609627832954961278448929624571059882911060083361) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_f49a1d83572b49ad
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (14117114919 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14117114919 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G005082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (14117114919 : Int) * (922653693747381776733096769173974722901056297276417264017329077998351768422623552943718835248889771358088762198733 : Int) * (((385 * 2 ^ 407 : Nat) : Int) : Int) = (13025208225071620297507527481176617867195392815139809224728198201543046407409052056382559536433404869425773756161976877197627 : Int) * 137438953472 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G005082P00AtanDown * q11EdgeS003G005082P00AtanH0) = N3.frac (13025208225071620297507527481176617867195392815139809224728198201543046407409052056382559536433404869425773756161976877197627) (((385 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (14117114919 : Int) * (62654374800741298998978034446664016952802772732846668304512693929789626826609627832954961278448929624571059882911060083361 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (884499009240162644357912575840296503504880941811436102461080586501113879405373403269646123719058697582613178448686119452920956762759 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G005082P00AtanDown * q11EdgeS003G005082P00AtanP6) = N3.frac (884499009240162644357912575840296503504880941811436102461080586501113879405373403269646123719058697582613178448686119452920956762759) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (884499009240162644357912575840296503504880941811436102461080586501113879405373403269646123719058697582613178448686119452920956762759 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (884499009240162644357912575840296503504880941811436102461080586501113879405373403269646123719058697582613178448686119452920956762759 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G005082P00AtanDown * q11EdgeS003G005082P00AtanP6) / (13 : Rat)) = N3.frac (884499009240162644357912575840296503504880941811436102461080586501113879405373403269646123719058697582613178448686119452920956762759) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((13025208225071620297507527481176617867195392815139809224728198201543046407409052056382559536433404869425773756161976877197627 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (884499009240162644357912575840296503504880941811436102461080586501113879405373403269646123719058697582613178448686119452920956762759 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (3198509951232424037982244082335251254134820193405277991538670697658451914419079478103578632068709933126016608116110371187983466114735489697679506169 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G005082P00AtanDown * q11EdgeS003G005082P00AtanH0) - ((q11EdgeS003G005082P00AtanDown * q11EdgeS003G005082P00AtanP6) / (13 : Rat))) = N3.frac (3198509951232424037982244082335251254134820193405277991538670697658451914419079478103578632068709933126016608116110371187983466114735489697679506169) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((13025208225071620297507527481176617867195392815139809224728198201543046407409052056382559536433404869425773756161976877197627 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (884499009240162644357912575840296503504880941811436102461080586501113879405373403269646123719058697582613178448686119452920956762759 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (3198509951233105102219359007571406846818217221712976749863865503457346946470685335790720769589227560641280283313248983335388954426714238834386830599 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G005082P00AtanDown * q11EdgeS003G005082P00AtanH0) + ((q11EdgeS003G005082P00AtanDown * q11EdgeS003G005082P00AtanP6) / (13 : Rat))) = N3.frac (3198509951233105102219359007571406846818217221712976749863865503457346946470685335790720769589227560641280283313248983335388954426714238834386830599) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((112936919353 : Int) * 137438953472 - (14117114919 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS003G005082P00AtanUp - q11EdgeS003G005082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((3198509951233105102219359007571406846818217221712976749863865503457346946470685335790720769589227560641280283313248983335388954426714238834386830599 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 481 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (3198509951261525632024823948877651891025088024013289054631365713548822403087084551704842305575536827897705178982245986621633971774818462905880708359 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G005082P00AtanDown * q11EdgeS003G005082P00AtanH0) + ((q11EdgeS003G005082P00AtanDown * q11EdgeS003G005082P00AtanP6) / (13 : Rat))) + (q11EdgeS003G005082P00AtanUp - q11EdgeS003G005082P00AtanDown)) = N3.frac (3198509951261525632024823948877651891025088024013289054631365713548822403087084551704842305575536827897705178982245986621633971774818462905880708359) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G005082P00AtanSeries.lo = N3.frac (3198509951232424037982244082335251254134820193405277991538670697658451914419079478103578632068709933126016608116110371187983466114735489697679506169) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6b44af4ad9ec9c03
  have hBridge52 : q11EdgeS003G005082P00AtanSeries.hi = N3.frac (3198509951261525632024823948877651891025088024013289054631365713548822403087084551704842305575536827897705178982245986621633971774818462905880708359) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_227dc092faa6940b
  have hInt53 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (3198509951232424037982244082335251254134820193405277991538670697658451914419079478103578632068709933126016608116110371187983466114735489697679506169 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (3198509951232424037982244082335251254134820193405277991538670697658451914419079478103578632068709933126016608116110371187983466114735489697679506169 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G005082P00AtanDown * q11EdgeS003G005082P00AtanH0) - ((q11EdgeS003G005082P00AtanDown * q11EdgeS003G005082P00AtanP6) / (13 : Rat))) = q11EdgeS003G005082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (3198509951261525632024823948877651891025088024013289054631365713548822403087084551704842305575536827897705178982245986621633971774818462905880708359 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (3198509951261525632024823948877651891025088024013289054631365713548822403087084551704842305575536827897705178982245986621633971774818462905880708359 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G005082P00AtanDown * q11EdgeS003G005082P00AtanH0) + ((q11EdgeS003G005082P00AtanDown * q11EdgeS003G005082P00AtanP6) / (13 : Rat))) + (q11EdgeS003G005082P00AtanUp - q11EdgeS003G005082P00AtanDown)) = q11EdgeS003G005082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_112944af9057c848 : q11EdgeS003G005082P00AtanShifted.lo = N3.frac (3198509951232424037982244082335251254134820193405277991538670697658451914419079478103578632068709933126016608116110371187983466114735489697679506169) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G005082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e5c3fab9197fb596 : q11EdgeS003G005082P00AtanShifted.hi = N3.frac (3198509951261525632024823948877651891025088024013289054631365713548822403087084551704842305575536827897705178982245986621633971774818462905880708359) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G005082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P00AtanShifted_exact : atanS q11EdgeS003G005082P00AtanReduced = q11EdgeS003G005082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G005082P00AtanReduced q11EdgeS003G005082P00AtanRatio q11EdgeS003G005082P00AtanIndex q11EdgeS003G005082P00AtanSeries q11EdgeS003G005082P00AtanShifted
    q11EdgeS003G005082P00AtanIndex_exact q11EdgeS003G005082P00AtanRatio_exact q11EdgeS003G005082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082P00AtanSeries.lo = N3.frac (3198509951232424037982244082335251254134820193405277991538670697658451914419079478103578632068709933126016608116110371187983466114735489697679506169) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6b44af4ad9ec9c03
  have hBridge5 : q11EdgeS003G005082P00AtanSeries.hi = N3.frac (3198509951261525632024823948877651891025088024013289054631365713548822403087084551704842305575536827897705178982245986621633971774818462905880708359) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_227dc092faa6940b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (3198509951232424037982244082335251254134820193405277991538670697658451914419079478103578632068709933126016608116110371187983466114735489697679506169 : Int) * 1) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (3198509951232424037982244082335251254134820193405277991538670697658451914419079478103578632068709933126016608116110371187983466114735489697679506169 : Int) * 1 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G005082P00AtanSeries.lo) = N3.frac (3198509951232424037982244082335251254134820193405277991538670697658451914419079478103578632068709933126016608116110371187983466114735489697679506169) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (3198509951261525632024823948877651891025088024013289054631365713548822403087084551704842305575536827897705178982245986621633971774818462905880708359 : Int) * 1) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (3198509951261525632024823948877651891025088024013289054631365713548822403087084551704842305575536827897705178982245986621633971774818462905880708359 : Int) * 1 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G005082P00AtanSeries.hi) = N3.frac (3198509951261525632024823948877651891025088024013289054631365713548822403087084551704842305575536827897705178982245986621633971774818462905880708359) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G005082P00AtanShifted.lo = N3.frac (3198509951232424037982244082335251254134820193405277991538670697658451914419079478103578632068709933126016608116110371187983466114735489697679506169) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_112944af9057c848
  have hBridge17 : q11EdgeS003G005082P00AtanShifted.hi = N3.frac (3198509951261525632024823948877651891025088024013289054631365713548822403087084551704842305575536827897705178982245986621633971774818462905880708359) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e5c3fab9197fb596
  have hInt18 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (3198509951232424037982244082335251254134820193405277991538670697658451914419079478103578632068709933126016608116110371187983466114735489697679506169 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (3198509951232424037982244082335251254134820193405277991538670697658451914419079478103578632068709933126016608116110371187983466114735489697679506169 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G005082P00AtanSeries.lo) = q11EdgeS003G005082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (3198509951261525632024823948877651891025088024013289054631365713548822403087084551704842305575536827897705178982245986621633971774818462905880708359 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (3198509951261525632024823948877651891025088024013289054631365713548822403087084551704842305575536827897705178982245986621633971774818462905880708359 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G005082P00AtanSeries.hi) = q11EdgeS003G005082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G005082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_6d4f57a1417d66b4 : q11EdgeS003G005082P00AtanPositive.lo = N3.frac (875221975716307677408874378436430510100837741911828246084068968378335664930069162870446857950400307418196784597863317441391470284451969659741137876735750022452821) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G005082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3f353391cb1e36a9 : q11EdgeS003G005082P00AtanPositive.hi = N3.frac (875221975716862746267952278016159896393694278242226024341351461071869606099207229723598437407392574341313657219866174432018756119006820708861437661829980267653547) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G005082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P00AtanPositive_exact : atanP q11EdgeS003G005082P00AtanMagnitude = q11EdgeS003G005082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G005082P00AtanMagnitude q11EdgeS003G005082P00AtanReduced q11EdgeS003G005082P00AtanShifted q11EdgeS003G005082P00AtanPositive
    q11EdgeS003G005082P00AtanReduced_exact q11EdgeS003G005082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082P00AtanMagnitude = N3.frac (11959271860506640471) (1228402945000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1228402945000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1228402944999999999 rfl
  have hInt7 : (1 : Int) * 1228402945000000000 < (11959271860506640471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10730868915506640470 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G005082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G005082P00AtanShifted.lo = N3.frac (3198509951232424037982244082335251254134820193405277991538670697658451914419079478103578632068709933126016608116110371187983466114735489697679506169) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_112944af9057c848
  have hBridge24 : q11EdgeS003G005082P00AtanShifted.hi = N3.frac (3198509951261525632024823948877651891025088024013289054631365713548822403087084551704842305575536827897705178982245986621633971774818462905880708359) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e5c3fab9197fb596
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) - (3198509951261525632024823948877651891025088024013289054631365713548822403087084551704842305575536827897705178982245986621633971774818462905880708359 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (875221975716307677408874378436430510100837741911828246084068968378335664930069162870446857950400307418196784597863317441391470284451969659741137876735750022452821 : Int) * 100000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G005082P00AtanShifted.hi) = N3.frac (875221975716307677408874378436430510100837741911828246084068968378335664930069162870446857950400307418196784597863317441391470284451969659741137876735750022452821) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) - (3198509951232424037982244082335251254134820193405277991538670697658451914419079478103578632068709933126016608116110371187983466114735489697679506169 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (875221975716862746267952278016159896393694278242226024341351461071869606099207229723598437407392574341313657219866174432018756119006820708861437661829980267653547 : Int) * 200000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G005082P00AtanShifted.lo) = N3.frac (875221975716862746267952278016159896393694278242226024341351461071869606099207229723598437407392574341313657219866174432018756119006820708861437661829980267653547) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G005082P00AtanPositive.lo = N3.frac (875221975716307677408874378436430510100837741911828246084068968378335664930069162870446857950400307418196784597863317441391470284451969659741137876735750022452821) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6d4f57a1417d66b4
  have hBridge46 : q11EdgeS003G005082P00AtanPositive.hi = N3.frac (875221975716862746267952278016159896393694278242226024341351461071869606099207229723598437407392574341313657219866174432018756119006820708861437661829980267653547) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3f353391cb1e36a9
  have hInt47 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (875221975716307677408874378436430510100837741911828246084068968378335664930069162870446857950400307418196784597863317441391470284451969659741137876735750022452821 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (875221975716307677408874378436430510100837741911828246084068968378335664930069162870446857950400307418196784597863317441391470284451969659741137876735750022452821 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G005082P00AtanShifted.hi) = q11EdgeS003G005082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (875221975716862746267952278016159896393694278242226024341351461071869606099207229723598437407392574341313657219866174432018756119006820708861437661829980267653547 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (875221975716862746267952278016159896393694278242226024341351461071869606099207229723598437407392574341313657219866174432018756119006820708861437661829980267653547 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G005082P00AtanShifted.lo) = q11EdgeS003G005082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G005082P00AtanValue_exact : atanI q11EdgeS003G005082P00AtanArgument = q11EdgeS003G005082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G005082P00AtanArgument q11EdgeS003G005082P00AtanMagnitude q11EdgeS003G005082P00AtanPositive q11EdgeS003G005082P00AtanValue
    q11EdgeS003G005082P00AtanMagnitude_exact q11EdgeS003G005082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082P00AtanArgument = N3.frac (11959271860506640471) (1228402945000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1228402945000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1228402944999999999 rfl
  have hInt7 : (0 : Int) * 1228402945000000000 ≤ (11959271860506640471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11959271860506640471 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G005082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G005082P00AtanPositive.lo = N3.frac (875221975716307677408874378436430510100837741911828246084068968378335664930069162870446857950400307418196784597863317441391470284451969659741137876735750022452821) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6d4f57a1417d66b4
  have hBridge10 : q11EdgeS003G005082P00AtanPositive.hi = N3.frac (875221975716862746267952278016159896393694278242226024341351461071869606099207229723598437407392574341313657219866174432018756119006820708861437661829980267653547) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3f353391cb1e36a9
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1614566590930 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) ≤ (875221975716307677408874378436430510100837741911828246084068968378335664930069162870446857950400307418196784597863317441391470284451969659741137876735750022452821 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 24444170462368741424176300148639826766416478787310692006156337883866688471232712282833109778270352904430331759248483124733428467844046374636948599329765873156096 rfl
  have hInt13 : (875221975716307677408874378436430510100837741911828246084068968378335664930069162870446857950400307418196784597863317441391470284451969659741137876735750022452821 : Int) * 1099511627776 < ((1614566590930 : Int)+1) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 571577538763535384478567769336635341090629026890415313931423030056081796056085362084771414675189475115853702598304623091381268731971240946758251400670234126843903 rfl
  have hBridge14 : (rdn q11EdgeS003G005082P00AtanPositive.lo) = N3.frac (1614566590930) 1099511627776 := root129_rdn_cert (1614566590930 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1614566590932 : Int)-1) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) < (875221975716862746267952278016159896393694278242226024341351461071869606099207229723598437407392574341313657219866174432018756119006820708861437661829980267653547 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 38727126008973136816756047103557160386313894348158753802907334727534624538517722338198175005326184992956740488843200180849636643510908607301827045711621990121471 rfl
  have hInt17 : (875221975716862746267952278016159896393694278242226024341351461071869606099207229723598437407392574341313657219866174432018756119006820708861437661829980267653547 : Int) * 1099511627776 ≤ (1614566590932 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 557294583216930989085988022381718007470731611329567252134672033212413859988800352029406349448133643027327293868709906035265060556304378714093372954288378009878528 rfl
  have hBridge18 : (rup q11EdgeS003G005082P00AtanPositive.hi) = N3.frac (1614566590932) 1099511627776 := root129_rup_cert (1614566590932 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G005082P00AtanValue.lo = N3.frac (807283295465) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G005082P00AtanValue.hi = N3.frac (403641647733) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1614566590930 : Int) * 549755813888 = (807283295465 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G005082P00AtanPositive.lo) = q11EdgeS003G005082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1614566590932 : Int) * 274877906944 = (403641647733 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G005082P00AtanPositive.hi) = q11EdgeS003G005082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G005082P00 : EV := ⟨⟨((-101413049665 : Rat) / 549755813888), ((-1584578901 : Rat) / 8589934592)⟩, ⟨((838571386505 : Rat) / 1099511627776), ((1677142773011 : Rat) / 2199023255552)⟩, ⟨((807283295465 : Rat) / 549755813888), ((403641647733 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS003G005082P00AtU_exact : edge q11EdgeS003G005082P00U q11EdgeS003G005082Y = q11EdgeS003G005082P00 := by
  refine q11Edge082_exact q11EdgeS003G005082P00U q11EdgeS003G005082Y q11EdgeS003G005082P00LogArgument q11EdgeS003G005082P00AtanArgument q11EdgeS003G005082P00LogValue q11EdgeS003G005082P00AtanValue q11EdgeS003G005082P00
    q11EdgeS003G005082P00LogArgument_exact q11EdgeS003G005082P00AtanArgument_exact q11EdgeS003G005082P00LogValue_exact q11EdgeS003G005082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082P00U = N3.frac (107633446744559764239) (50466150063568805000) := rfl
  have hBridge5 : q11EdgeS003G005082Y = N3.frac (2211125301000000) (10093230012713761) := rfl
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
  have hInt17 : 0 < (50466150063568805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50466150063568804999 rfl
  have hInt18 : (0 : Int) * 50466150063568805000 ≤ (107633446744559764239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 107633446744559764239 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G005082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (10093230012713761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10093230012713760 rfl
  have hInt22 : (0 : Int) * 10093230012713761 ≤ (2211125301000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2211125301000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G005082P00LogValue.lo = N3.frac (838571386505) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G005082P00LogValue.hi = N3.frac (1677142773011) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (838571386505 : Int) * (1099511627776 : Int) = (838571386505 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P00LogValue.lo) = N3.frac (838571386505) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1677142773011 : Int) * (2199023255552 : Int) = (1677142773011 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P00LogValue.hi) = N3.frac (1677142773011) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G005082P00AtanValue.lo = N3.frac (807283295465) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G005082P00AtanValue.hi = N3.frac (403641647733) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((838571386505 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-260940241271 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P00LogValue.lo) - (1 : Rat)) = N3.frac (-260940241271) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (55488118803982422661325127680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (107633446744559764239 : Int) * (-260940241271 : Int) * (55488118803982422661325127680000 : Int) = (-28085897562354754387203537707769 : Int) * 50466150063568805000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G005082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P00LogValue.lo) - (1 : Rat))) = N3.frac (-28085897562354754387203537707769) (55488118803982422661325127680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (10093230012713761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (86700185631222535408320512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2211125301000000 : Int) * (807283295465 : Int) * (86700185631222535408320512 : Int) = (27890695619958125936953125 : Int) * 10093230012713761 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G005082Y * q11EdgeS003G005082P00AtanValue.lo) = N3.frac (27890695619958125936953125) (86700185631222535408320512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (55488118803982422661325127680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (86700185631222535408320512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (55488118803982422661325127680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-28085897562354754387203537707769 : Int) * 86700185631222535408320512 + (27890695619958125936953125 : Int) * 55488118803982422661325127680000) * (55488118803982422661325127680000 : Int) = (-10235852365581553787553537707769 : Int) * 55488118803982422661325127680000 * 86700185631222535408320512 := rfl
  have hBridge57 : ((q11EdgeS003G005082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082P00AtanValue.lo)) = N3.frac (-10235852365581553787553537707769) (55488118803982422661325127680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1677142773011 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-521880482541 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P00LogValue.hi) - (1 : Rat)) = N3.frac (-521880482541) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (110976237607964845322650255360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (107633446744559764239 : Int) * (-521880482541 : Int) * (110976237607964845322650255360000 : Int) = (-56171795124601875327662515651299 : Int) * 50466150063568805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G005082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P00LogValue.hi) - (1 : Rat))) = N3.frac (-56171795124601875327662515651299) (110976237607964845322650255360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (10093230012713761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (43350092815611267704160256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2211125301000000 : Int) * (403641647733 : Int) * (43350092815611267704160256 : Int) = (13945347809996337384890625 : Int) * 10093230012713761 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS003G005082Y * q11EdgeS003G005082P00AtanValue.hi) = N3.frac (13945347809996337384890625) (43350092815611267704160256) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (110976237607964845322650255360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (43350092815611267704160256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (110976237607964845322650255360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-56171795124601875327662515651299 : Int) * 43350092815611267704160256 + (13945347809996337384890625 : Int) * 110976237607964845322650255360000) * (110976237607964845322650255360000 : Int) = (-20471704731011251622342515651299 : Int) * 110976237607964845322650255360000 * 43350092815611267704160256 := rfl
  have hBridge77 : ((q11EdgeS003G005082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082P00AtanValue.hi)) = N3.frac (-20471704731011251622342515651299) (110976237607964845322650255360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (55488118803982422661325127680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-202826099330 : Int) * 55488118803982422661325127680000 ≤ (-10235852365581553787553537707769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15985216447684962432123463008256 rfl
  have hInt80 : (-10235852365581553787553537707769 : Int) * 1099511627776 < ((-202826099330 : Int)+1) * 55488118803982422661325127680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39502902356297460229201664671743 rfl
  have hBridge81 : (rdn ((q11EdgeS003G005082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082P00AtanValue.lo))) = N3.frac (-202826099330) 1099511627776 := root129_rdn_cert (-202826099330 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (110976237607964845322650255360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-202826099328 : Int)-1) * 110976237607964845322650255360000 < (-20471704731011251622342515651299 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87961581099041553204054354558975 rfl
  have hInt84 : (-20471704731011251622342515651299 : Int) * 1099511627776 ≤ (-202826099328 : Int) * 110976237607964845322650255360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23014656508923292118595900801024 rfl
  have hBridge85 : (rup ((q11EdgeS003G005082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082P00AtanValue.hi))) = N3.frac (-202826099328) 1099511627776 := root129_rup_cert (-202826099328 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G005082P00.g.lo = N3.frac (-101413049665) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-202826099330 : Int) * 549755813888 = (-101413049665 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G005082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082P00AtanValue.lo))) = q11EdgeS003G005082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G005082P00.g.hi = N3.frac (-1584578901) (8589934592) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-202826099328 : Int) * 8589934592 = (-1584578901 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G005082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082P00AtanValue.hi))) = q11EdgeS003G005082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G005082P00.l.lo = N3.frac (838571386505) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (838571386505 : Int) * 1099511627776 = (838571386505 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P00LogValue.lo) = q11EdgeS003G005082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G005082P00.l.hi = N3.frac (1677142773011) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1677142773011 : Int) * 2199023255552 = (1677142773011 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P00LogValue.hi) = q11EdgeS003G005082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G005082P00.a.lo = N3.frac (807283295465) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (807283295465 : Int) * 549755813888 = (807283295465 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G005082P00AtanValue.lo = q11EdgeS003G005082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G005082P00.a.hi = N3.frac (403641647733) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (403641647733 : Int) * 274877906944 = (403641647733 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS003G005082P00AtanValue.hi = q11EdgeS003G005082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G005082P00_exact : edge (q11EdgeS003G005082X - pinnedEdge 0) q11EdgeS003G005082Y = q11EdgeS003G005082P00 := by
  rw [q11EdgeS003G005082P00U_exact]
  exact q11EdgeS003G005082P00AtU_exact

end Li2Lean.P0.Q11Data
end
