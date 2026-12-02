/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G004.Coordinates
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
def q11EdgeS001G004082P02U : Rat := ((595513116818092627861 : Rat) / 312864323564914445000)
def q11EdgeS001G004082P02LogArgument : Rat := ((355232918929514186977696847512516633435321 : Rat) / 97884084959731480094819800169658025000000)
def q11EdgeS001G004082P02AtanArgument : Rat := ((595513116818092627861 : Rat) / 24434537587500000000)
theorem q11EdgeS001G004082P02U_exact : q11EdgeS001G004082X - pinnedEdge 2 = q11EdgeS001G004082P02U := by
  have hBridge1 : q11EdgeS001G004082X = N3.frac (751945278600549850361) (312864323564914445000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751945278600549850361 : Int) * 32 - (16 : Int) * 312864323564914445000) * (312864323564914445000 : Int) = (595513116818092627861 : Int) * 312864323564914445000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G004082X - pinnedEdge 2) = N3.frac (595513116818092627861) (312864323564914445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G004082P02U = N3.frac (595513116818092627861) (312864323564914445000) := rfl
  have hInt9 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (595513116818092627861 : Int) * 312864323564914445000 = (595513116818092627861 : Int) * 312864323564914445000 := rfl
  have hBridge12 : (q11EdgeS001G004082X - pinnedEdge 2) = q11EdgeS001G004082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G004082P02LogArgument_exact : q11EdgeS001G004082P02U ^ 2 + q11EdgeS001G004082Y ^ 2 = q11EdgeS001G004082P02LogArgument := by
  have hBridge1 : q11EdgeS001G004082P02U = N3.frac (595513116818092627861) (312864323564914445000) := rfl
  have hInt2 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (595513116818092627861 : Int) * (595513116818092627861 : Int) * (97884084959731480094819800169658025000000 : Int) = (354635872302399236657540597512516633435321 : Int) * 312864323564914445000 * 312864323564914445000 := rfl
  have hBridge6 : (q11EdgeS001G004082P02U * q11EdgeS001G004082P02U) = N3.frac (354635872302399236657540597512516633435321) (97884084959731480094819800169658025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P02U ^ 2) = (q11EdgeS001G004082P02U * q11EdgeS001G004082P02U) := pow_two q11EdgeS001G004082P02U
  have hBridge8 : (q11EdgeS001G004082P02U ^ 2) = N3.frac (354635872302399236657540597512516633435321) (97884084959731480094819800169658025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082Y = N3.frac (4886907517500000) (62572864712982889) := rfl
  have hInt10 : (62572864712982889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62572864712982889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3915363398389259203792792006786321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4886907517500000 : Int) * (4886907517500000 : Int) * (3915363398389259203792792006786321 : Int) = (23881865084598012806250000000000 : Int) * 62572864712982889 * 62572864712982889 := rfl
  have hBridge14 : (q11EdgeS001G004082Y * q11EdgeS001G004082Y) = N3.frac (23881865084598012806250000000000) (3915363398389259203792792006786321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G004082Y ^ 2) = (q11EdgeS001G004082Y * q11EdgeS001G004082Y) := pow_two q11EdgeS001G004082Y
  have hBridge16 : (q11EdgeS001G004082Y ^ 2) = N3.frac (23881865084598012806250000000000) (3915363398389259203792792006786321) := hBridge15.trans hBridge14
  have hInt17 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3915363398389259203792792006786321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((354635872302399236657540597512516633435321 : Int) * 3915363398389259203792792006786321 + (23881865084598012806250000000000 : Int) * 97884084959731480094819800169658025000000) * (97884084959731480094819800169658025000000 : Int) = (355232918929514186977696847512516633435321 : Int) * 97884084959731480094819800169658025000000 * 3915363398389259203792792006786321 := rfl
  have hBridge21 : ((q11EdgeS001G004082P02U ^ 2) + (q11EdgeS001G004082Y ^ 2)) = N3.frac (355232918929514186977696847512516633435321) (97884084959731480094819800169658025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G004082P02LogArgument = N3.frac (355232918929514186977696847512516633435321) (97884084959731480094819800169658025000000) := rfl
  have hInt23 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (355232918929514186977696847512516633435321 : Int) * 97884084959731480094819800169658025000000 = (355232918929514186977696847512516633435321 : Int) * 97884084959731480094819800169658025000000 := rfl
  have hBridge26 : ((q11EdgeS001G004082P02U ^ 2) + (q11EdgeS001G004082Y ^ 2)) = q11EdgeS001G004082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G004082P02AtanArgument_exact : q11EdgeS001G004082P02U / q11EdgeS001G004082Y = q11EdgeS001G004082P02AtanArgument := by
  have hBridge1 : q11EdgeS001G004082P02U = N3.frac (595513116818092627861) (312864323564914445000) := rfl
  have hBridge2 : q11EdgeS001G004082Y = N3.frac (4886907517500000) (62572864712982889) := rfl
  have hInt3 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62572864712982889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24434537587500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4886907517500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (595513116818092627861 : Int) * 62572864712982889 * (24434537587500000000 : Int) = (595513116818092627861 : Int) * 312864323564914445000 * (4886907517500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G004082P02U / q11EdgeS001G004082Y) = N3.frac (595513116818092627861) (24434537587500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G004082P02AtanArgument = N3.frac (595513116818092627861) (24434537587500000000) := rfl
  have hInt10 : (24434537587500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24434537587500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (595513116818092627861 : Int) * 24434537587500000000 = (595513116818092627861 : Int) * 24434537587500000000 := rfl
  have hBridge13 : (q11EdgeS001G004082P02U / q11EdgeS001G004082Y) = q11EdgeS001G004082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G004082P02LogK : Int := 2
def q11EdgeS001G004082P02LogDown : Rat := ((249391107025 : Rat) / 274877906944)
def q11EdgeS001G004082P02LogUp : Rat := ((997564428101 : Rat) / 1099511627776)
def q11EdgeS001G004082P02LogY : Rat := ((-25486799919 : Rat) / 524269013969)
theorem q11EdgeS001G004082P02LogK_exact : logRed q11EdgeS001G004082P02LogArgument = q11EdgeS001G004082P02LogK := by
  have hBridge1 : q11EdgeS001G004082P02LogArgument = N3.frac (355232918929514186977696847512516633435321) (97884084959731480094819800169658025000000) := rfl
  have hInt2 : (97884084959731480094819800169658025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (47245580224166136920212392717008131859081 : Int) * 355232918929514186977696847512516633435321 + (-171459797335322696097588546193610042201092 : Int) * 97884084959731480094819800169658025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G004082P02LogArgument.num = (355232918929514186977696847512516633435321 : Int) ∧ q11EdgeS001G004082P02LogArgument.den = (97884084959731480094819800169658025000000 : Nat) := N3.canonical hInt2 (47245580224166136920212392717008131859081) (-171459797335322696097588546193610042201092) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 355232918929514186977696847512516633435321 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (355232918929514186977696847512516633435321 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 355232918929514186977696847512516633435321 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 97884084959731480094819800169658025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (97884084959731480094819800169658025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 97884084959731480094819800169658025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (391536339838925920379279200678632100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (355232918929514186977696847512516633435321 : Int) * 1 * (391536339838925920379279200678632100000000 : Int) = (355232918929514186977696847512516633435321 : Int) * 97884084959731480094819800169658025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G004082P02LogArgument / pow2z (2 : Int)) = N3.frac (355232918929514186977696847512516633435321) (391536339838925920379279200678632100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (391536339838925920379279200678632100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 391536339838925920379279200678632099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (355232918929514186977696847512516633435321 : Int) * 3 ≤ (4 : Int) * 391536339838925920379279200678632100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 500446602567161120584026260176978499694037 rfl
  have hBridge42 : (q11EdgeS001G004082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (391536339838925920379279200678632100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 391536339838925920379279200678632099999999 rfl
  have hInt45 : (2 : Int) * 391536339838925920379279200678632100000000 ≤ (355232918929514186977696847512516633435321 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 282626077110690720174532141180285700305963 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G004082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 136 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G004082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G004082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 355232918929514186977696847512516633435321 : Int) - (Nat.log2 97884084959731480094819800169658025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G004082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G004082P02LogDown_exact : rdn (q11EdgeS001G004082P02LogArgument / pow2z q11EdgeS001G004082P02LogK) = q11EdgeS001G004082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G004082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G004082P02LogK]
  have hBridge8 : pow2z q11EdgeS001G004082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082P02LogArgument = N3.frac (355232918929514186977696847512516633435321) (97884084959731480094819800169658025000000) := rfl
  have hInt10 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (391536339838925920379279200678632100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (355232918929514186977696847512516633435321 : Int) * 1 * (391536339838925920379279200678632100000000 : Int) = (355232918929514186977696847512516633435321 : Int) * 97884084959731480094819800169658025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082P02LogArgument / pow2z q11EdgeS001G004082P02LogK) = N3.frac (355232918929514186977696847512516633435321) (391536339838925920379279200678632100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (391536339838925920379279200678632100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (997564428100 : Int) * 391536339838925920379279200678632100000000 ≤ (355232918929514186977696847512516633435321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24605251310891700746057435943289523076096 rfl
  have hInt18 : (355232918929514186977696847512516633435321 : Int) * 1099511627776 < ((997564428100 : Int)+1) * 391536339838925920379279200678632100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 366931088528034219633221764735342576923903 rfl
  have hBridge19 : (rdn (q11EdgeS001G004082P02LogArgument / pow2z q11EdgeS001G004082P02LogK)) = N3.frac (997564428100) 1099511627776 := root129_rdn_cert (997564428100 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G004082P02LogDown = N3.frac (249391107025) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (997564428100 : Int) * 274877906944 = (249391107025 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G004082P02LogArgument / pow2z q11EdgeS001G004082P02LogK)) = q11EdgeS001G004082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G004082P02LogUp_exact : rup (q11EdgeS001G004082P02LogArgument / pow2z q11EdgeS001G004082P02LogK) = q11EdgeS001G004082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G004082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G004082P02LogK]
  have hBridge8 : pow2z q11EdgeS001G004082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082P02LogArgument = N3.frac (355232918929514186977696847512516633435321) (97884084959731480094819800169658025000000) := rfl
  have hInt10 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (391536339838925920379279200678632100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (355232918929514186977696847512516633435321 : Int) * 1 * (391536339838925920379279200678632100000000 : Int) = (355232918929514186977696847512516633435321 : Int) * 97884084959731480094819800169658025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082P02LogArgument / pow2z q11EdgeS001G004082P02LogK) = N3.frac (355232918929514186977696847512516633435321) (391536339838925920379279200678632100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (391536339838925920379279200678632100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((997564428101 : Int)-1) * 391536339838925920379279200678632100000000 < (355232918929514186977696847512516633435321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24605251310891700746057435943289523076095 rfl
  have hInt18 : (355232918929514186977696847512516633435321 : Int) * 1099511627776 ≤ (997564428101 : Int) * 391536339838925920379279200678632100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 366931088528034219633221764735342576923904 rfl
  have hBridge19 : (rup (q11EdgeS001G004082P02LogArgument / pow2z q11EdgeS001G004082P02LogK)) = N3.frac (997564428101) 1099511627776 := root129_rup_cert (997564428101 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G004082P02LogUp = N3.frac (997564428101) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (997564428101 : Int) * 1099511627776 = (997564428101 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G004082P02LogArgument / pow2z q11EdgeS001G004082P02LogK)) = q11EdgeS001G004082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G004082P02LogY_exact : logCoordinate q11EdgeS001G004082P02LogDown = q11EdgeS001G004082P02LogY := by
  have hBridge1 : q11EdgeS001G004082P02LogDown = N3.frac (249391107025) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((249391107025 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-25486799919 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS001G004082P02LogDown - (1 : Rat)) = N3.frac (-25486799919) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((249391107025 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (524269013969 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS001G004082P02LogDown + (1 : Rat)) = N3.frac (524269013969) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (524269013969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (524269013969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-25486799919 : Int) * 274877906944 * (524269013969 : Int) = (-25486799919 : Int) * 274877906944 * (524269013969 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G004082P02LogDown - (1 : Rat)) / (q11EdgeS001G004082P02LogDown + (1 : Rat))) = N3.frac (-25486799919) (524269013969) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G004082P02LogDown = ((q11EdgeS001G004082P02LogDown - (1 : Rat)) / (q11EdgeS001G004082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G004082P02LogDown = N3.frac (-25486799919) (524269013969) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G004082P02LogY = N3.frac (-25486799919) (524269013969) := rfl
  have hInt23 : (524269013969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (524269013969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-25486799919 : Int) * 524269013969 = (-25486799919 : Int) * 524269013969 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G004082P02LogDown = q11EdgeS001G004082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G004082P02LogH0 : Rat := ((86346963188308154239731212227023526177171776351600356713863743116935030962096229953785715681473312783261583286493354516 : Rat) / 86278898477239361072863034189398433588667423922251142332119244326949790226192342949558789158157081675606508373267244055)
def q11EdgeS001G004082P02LogH1 : Rat := ((314349403691826095335282637774852113535046166233287263076394010921346190158279419305059868279703 : Rat) / 941710615539184235704404774471346963784594112480566555272625174715174735366968445576303489897765)
def q11EdgeS001G004082P02LogH2 : Rat := ((228797714656457516507103839183053916258839168491527120077916991537335456 : Rat) / 1142057133668842319899597666481080844723231402728096558623212973565082455)
def q11EdgeS001G004082P02LogH3 : Rat := ((832546590548223463951786009839438917618085529591 : Rat) / 5817112810639657880604959079787644644288152319117)
def q11EdgeS001G004082P02LogH4 : Rat := ((3029284181819302934121620 : Rat) / 27210941901794724196163139)
def q11EdgeS001G004082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G004082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G004082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G004082P02LogP1 : Rat := ((649576970111138406561 : Rat) / 274857999008027517132961)
def q11EdgeS001G004082P02LogP2 : Rat := ((421950240098766798781396745752918127846721 : Rat) / 75546919618696855592272195841397982393352627521)
def q11EdgeS001G004082P02LogP3 : Rat := ((274089158501024315221627699751736277037675816560145853988736481 : Rat) / 20764675157615314907265412117837833540422389140510846520422054064819681)
def q11EdgeS001G004082P02LogP4 : Rat := ((178042005119406948909439009352850483192401737886481110207445003886501308540070451841 : Rat) / 5707337063873843852753968330129375538088449166548888213773485907364695365860414821674566605441)
def q11EdgeS001G004082P02LogP5 : Rat := ((115651986237976158819434488934332065927046426424317045062058891558113413793480295221792553006288028928801 : Rat) / 1568707245040715655870236985261789701612134980404566224220349896853632549567133508173796166511946939556481970423040801)
def q11EdgeS001G004082P02LogP6 : Rat := ((75124866807799629644270403672161368378020111500014941556633597990747148814035755265204922891890855202057881061526414860263361 : Rat) / 431171734401286602986630336052371080057298840909412444329734109101172038736793356661459102862474971462174178726036786566351055491139044941761)
theorem q11EdgeS001G004082P02LogH6_exact : hsum (q11EdgeS001G004082P02LogY ^ 2) 6 0 = q11EdgeS001G004082P02LogH6 := by
  have hBridge1 : q11EdgeS001G004082P02LogY = N3.frac (-25486799919) (524269013969) := rfl
  have hInt2 : (524269013969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (524269013969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (274857999008027517132961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25486799919 : Int) * (-25486799919 : Int) * (274857999008027517132961 : Int) = (649576970111138406561 : Int) * 524269013969 * 524269013969 := rfl
  have hBridge6 : (q11EdgeS001G004082P02LogY * q11EdgeS001G004082P02LogY) = N3.frac (649576970111138406561) (274857999008027517132961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P02LogY ^ 2) = (q11EdgeS001G004082P02LogY * q11EdgeS001G004082P02LogY) := pow_two q11EdgeS001G004082P02LogY
  have hBridge8 : (q11EdgeS001G004082P02LogY ^ 2) = N3.frac (649576970111138406561) (274857999008027517132961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G004082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G004082P02LogH5_exact : hsum (q11EdgeS001G004082P02LogY ^ 2) 5 1 = q11EdgeS001G004082P02LogH5 := by
  have hBridge1 : q11EdgeS001G004082P02LogY = N3.frac (-25486799919) (524269013969) := rfl
  have hInt2 : (524269013969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (524269013969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (274857999008027517132961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25486799919 : Int) * (-25486799919 : Int) * (274857999008027517132961 : Int) = (649576970111138406561 : Int) * 524269013969 * 524269013969 := rfl
  have hBridge6 : (q11EdgeS001G004082P02LogY * q11EdgeS001G004082P02LogY) = N3.frac (649576970111138406561) (274857999008027517132961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P02LogY ^ 2) = (q11EdgeS001G004082P02LogY * q11EdgeS001G004082P02LogY) := pow_two q11EdgeS001G004082P02LogY
  have hBridge8 : (q11EdgeS001G004082P02LogY ^ 2) = N3.frac (649576970111138406561) (274857999008027517132961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (274857999008027517132961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (649576970111138406561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 274857999008027517132961 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G004082P02LogY ^ 2) * q11EdgeS001G004082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G004082P02LogY ^ 2) * q11EdgeS001G004082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G004082P02LogY ^ 2) * q11EdgeS001G004082P02LogH6)) = q11EdgeS001G004082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082P02LogY ^ 2) 5 0 q11EdgeS001G004082P02LogH6 q11EdgeS001G004082P02LogH5 q11EdgeS001G004082P02LogH6_exact hBridge32
theorem q11EdgeS001G004082P02LogH4_exact : hsum (q11EdgeS001G004082P02LogY ^ 2) 4 2 = q11EdgeS001G004082P02LogH4 := by
  have hBridge1 : q11EdgeS001G004082P02LogY = N3.frac (-25486799919) (524269013969) := rfl
  have hInt2 : (524269013969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (524269013969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (274857999008027517132961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25486799919 : Int) * (-25486799919 : Int) * (274857999008027517132961 : Int) = (649576970111138406561 : Int) * 524269013969 * 524269013969 := rfl
  have hBridge6 : (q11EdgeS001G004082P02LogY * q11EdgeS001G004082P02LogY) = N3.frac (649576970111138406561) (274857999008027517132961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P02LogY ^ 2) = (q11EdgeS001G004082P02LogY * q11EdgeS001G004082P02LogY) := pow_two q11EdgeS001G004082P02LogY
  have hBridge8 : (q11EdgeS001G004082P02LogY ^ 2) = N3.frac (649576970111138406561) (274857999008027517132961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082P02LogH4 = N3.frac (3029284181819302934121620) (27210941901794724196163139) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (274857999008027517132961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3023437989088302688462571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (649576970111138406561 : Int) * (1 : Int) * (3023437989088302688462571 : Int) = (649576970111138406561 : Int) * 274857999008027517132961 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G004082P02LogY ^ 2) * q11EdgeS001G004082P02LogH5) = N3.frac (649576970111138406561) (3023437989088302688462571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3023437989088302688462571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (27210941901794724196163139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3023437989088302688462571 + (649576970111138406561 : Int) * 9) * (27210941901794724196163139 : Int) = (3029284181819302934121620 : Int) * 9 * 3023437989088302688462571 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G004082P02LogY ^ 2) * q11EdgeS001G004082P02LogH5)) = N3.frac (3029284181819302934121620) (27210941901794724196163139) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (27210941901794724196163139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (27210941901794724196163139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3029284181819302934121620 : Int) * 27210941901794724196163139 = (3029284181819302934121620 : Int) * 27210941901794724196163139 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G004082P02LogY ^ 2) * q11EdgeS001G004082P02LogH5)) = q11EdgeS001G004082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082P02LogY ^ 2) 4 1 q11EdgeS001G004082P02LogH5 q11EdgeS001G004082P02LogH4 q11EdgeS001G004082P02LogH5_exact hBridge32
theorem q11EdgeS001G004082P02LogH3_exact : hsum (q11EdgeS001G004082P02LogY ^ 2) 3 3 = q11EdgeS001G004082P02LogH3 := by
  have hBridge1 : q11EdgeS001G004082P02LogY = N3.frac (-25486799919) (524269013969) := rfl
  have hInt2 : (524269013969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (524269013969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (274857999008027517132961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25486799919 : Int) * (-25486799919 : Int) * (274857999008027517132961 : Int) = (649576970111138406561 : Int) * 524269013969 * 524269013969 := rfl
  have hBridge6 : (q11EdgeS001G004082P02LogY * q11EdgeS001G004082P02LogY) = N3.frac (649576970111138406561) (274857999008027517132961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P02LogY ^ 2) = (q11EdgeS001G004082P02LogY * q11EdgeS001G004082P02LogY) := pow_two q11EdgeS001G004082P02LogY
  have hBridge8 : (q11EdgeS001G004082P02LogY ^ 2) = N3.frac (649576970111138406561) (274857999008027517132961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082P02LogH3 = N3.frac (832546590548223463951786009839438917618085529591) (5817112810639657880604959079787644644288152319117) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082P02LogH4 = N3.frac (3029284181819302934121620) (27210941901794724196163139) := rfl
  have hInt19 : (274857999008027517132961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (27210941901794724196163139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (831016115805665411514994154255377806326878902731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (649576970111138406561 : Int) * (3029284181819302934121620 : Int) * (831016115805665411514994154255377806326878902731 : Int) = (218639248936864633827407940580158755886660980 : Int) * 274857999008027517132961 * 27210941901794724196163139 := rfl
  have hBridge23 : ((q11EdgeS001G004082P02LogY ^ 2) * q11EdgeS001G004082P02LogH4) = N3.frac (218639248936864633827407940580158755886660980) (831016115805665411514994154255377806326878902731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (831016115805665411514994154255377806326878902731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5817112810639657880604959079787644644288152319117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 831016115805665411514994154255377806326878902731 + (218639248936864633827407940580158755886660980 : Int) * 7) * (5817112810639657880604959079787644644288152319117 : Int) = (832546590548223463951786009839438917618085529591 : Int) * 7 * 831016115805665411514994154255377806326878902731 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G004082P02LogY ^ 2) * q11EdgeS001G004082P02LogH4)) = N3.frac (832546590548223463951786009839438917618085529591) (5817112810639657880604959079787644644288152319117) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5817112810639657880604959079787644644288152319117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5817112810639657880604959079787644644288152319117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (832546590548223463951786009839438917618085529591 : Int) * 5817112810639657880604959079787644644288152319117 = (832546590548223463951786009839438917618085529591 : Int) * 5817112810639657880604959079787644644288152319117 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G004082P02LogY ^ 2) * q11EdgeS001G004082P02LogH4)) = q11EdgeS001G004082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082P02LogY ^ 2) 3 2 q11EdgeS001G004082P02LogH4 q11EdgeS001G004082P02LogH3 q11EdgeS001G004082P02LogH4_exact hBridge32
theorem q11EdgeS001G004082P02LogH2_exact : hsum (q11EdgeS001G004082P02LogY ^ 2) 2 4 = q11EdgeS001G004082P02LogH2 := by
  have hBridge1 : q11EdgeS001G004082P02LogY = N3.frac (-25486799919) (524269013969) := rfl
  have hInt2 : (524269013969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (524269013969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (274857999008027517132961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25486799919 : Int) * (-25486799919 : Int) * (274857999008027517132961 : Int) = (649576970111138406561 : Int) * 524269013969 * 524269013969 := rfl
  have hBridge6 : (q11EdgeS001G004082P02LogY * q11EdgeS001G004082P02LogY) = N3.frac (649576970111138406561) (274857999008027517132961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P02LogY ^ 2) = (q11EdgeS001G004082P02LogY * q11EdgeS001G004082P02LogY) := pow_two q11EdgeS001G004082P02LogY
  have hBridge8 : (q11EdgeS001G004082P02LogY ^ 2) = N3.frac (649576970111138406561) (274857999008027517132961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082P02LogH2 = N3.frac (228797714656457516507103839183053916258839168491527120077916991537335456) (1142057133668842319899597666481080844723231402728096558623212973565082455) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082P02LogH3 = N3.frac (832546590548223463951786009839438917618085529591) (5817112810639657880604959079787644644288152319117) := rfl
  have hInt19 : (274857999008027517132961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5817112810639657880604959079787644644288152319117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (228411426733768463979919533296216168944646280545619311724642594713016491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (649576970111138406561 : Int) * (832546590548223463951786009839438917618085529591 : Int) * (228411426733768463979919533296216168944646280545619311724642594713016491 : Int) = (77257584537810505436861177367549462838577589181561670654879364863793 : Int) * 274857999008027517132961 * 5817112810639657880604959079787644644288152319117 := rfl
  have hBridge23 : ((q11EdgeS001G004082P02LogY ^ 2) * q11EdgeS001G004082P02LogH3) = N3.frac (77257584537810505436861177367549462838577589181561670654879364863793) (228411426733768463979919533296216168944646280545619311724642594713016491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (228411426733768463979919533296216168944646280545619311724642594713016491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1142057133668842319899597666481080844723231402728096558623212973565082455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 228411426733768463979919533296216168944646280545619311724642594713016491 + (77257584537810505436861177367549462838577589181561670654879364863793 : Int) * 5) * (1142057133668842319899597666481080844723231402728096558623212973565082455 : Int) = (228797714656457516507103839183053916258839168491527120077916991537335456 : Int) * 5 * 228411426733768463979919533296216168944646280545619311724642594713016491 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G004082P02LogY ^ 2) * q11EdgeS001G004082P02LogH3)) = N3.frac (228797714656457516507103839183053916258839168491527120077916991537335456) (1142057133668842319899597666481080844723231402728096558623212973565082455) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1142057133668842319899597666481080844723231402728096558623212973565082455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1142057133668842319899597666481080844723231402728096558623212973565082455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (228797714656457516507103839183053916258839168491527120077916991537335456 : Int) * 1142057133668842319899597666481080844723231402728096558623212973565082455 = (228797714656457516507103839183053916258839168491527120077916991537335456 : Int) * 1142057133668842319899597666481080844723231402728096558623212973565082455 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G004082P02LogY ^ 2) * q11EdgeS001G004082P02LogH3)) = q11EdgeS001G004082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082P02LogY ^ 2) 2 3 q11EdgeS001G004082P02LogH3 q11EdgeS001G004082P02LogH2 q11EdgeS001G004082P02LogH3_exact hBridge32
theorem q11EdgeS001G004082P02LogH1_exact : hsum (q11EdgeS001G004082P02LogY ^ 2) 1 5 = q11EdgeS001G004082P02LogH1 := by
  have hBridge1 : q11EdgeS001G004082P02LogY = N3.frac (-25486799919) (524269013969) := rfl
  have hInt2 : (524269013969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (524269013969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (274857999008027517132961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25486799919 : Int) * (-25486799919 : Int) * (274857999008027517132961 : Int) = (649576970111138406561 : Int) * 524269013969 * 524269013969 := rfl
  have hBridge6 : (q11EdgeS001G004082P02LogY * q11EdgeS001G004082P02LogY) = N3.frac (649576970111138406561) (274857999008027517132961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P02LogY ^ 2) = (q11EdgeS001G004082P02LogY * q11EdgeS001G004082P02LogY) := pow_two q11EdgeS001G004082P02LogY
  have hBridge8 : (q11EdgeS001G004082P02LogY ^ 2) = N3.frac (649576970111138406561) (274857999008027517132961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082P02LogH1 = N3.frac (314349403691826095335282637774852113535046166233287263076394010921346190158279419305059868279703) (941710615539184235704404774471346963784594112480566555272625174715174735366968445576303489897765) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082P02LogH2 = N3.frac (228797714656457516507103839183053916258839168491527120077916991537335456) (1142057133668842319899597666481080844723231402728096558623212973565082455) := rfl
  have hInt19 : (274857999008027517132961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1142057133668842319899597666481080844723231402728096558623212973565082455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (313903538513061411901468258157115654594864704160188851757541724905058245122322815192101163299255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (649576970111138406561 : Int) * (228797714656457516507103839183053916258839168491527120077916991537335456 : Int) * (313903538513061411901468258157115654594864704160188851757541724905058245122322815192101163299255 : Int) = (148621726254894477938126539245486313393820691032803772950762005429315011985534704319568326816 : Int) * 274857999008027517132961 * 1142057133668842319899597666481080844723231402728096558623212973565082455 := rfl
  have hBridge23 : ((q11EdgeS001G004082P02LogY ^ 2) * q11EdgeS001G004082P02LogH2) = N3.frac (148621726254894477938126539245486313393820691032803772950762005429315011985534704319568326816) (313903538513061411901468258157115654594864704160188851757541724905058245122322815192101163299255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (313903538513061411901468258157115654594864704160188851757541724905058245122322815192101163299255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (941710615539184235704404774471346963784594112480566555272625174715174735366968445576303489897765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 313903538513061411901468258157115654594864704160188851757541724905058245122322815192101163299255 + (148621726254894477938126539245486313393820691032803772950762005429315011985534704319568326816 : Int) * 3) * (941710615539184235704404774471346963784594112480566555272625174715174735366968445576303489897765 : Int) = (314349403691826095335282637774852113535046166233287263076394010921346190158279419305059868279703 : Int) * 3 * 313903538513061411901468258157115654594864704160188851757541724905058245122322815192101163299255 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G004082P02LogY ^ 2) * q11EdgeS001G004082P02LogH2)) = N3.frac (314349403691826095335282637774852113535046166233287263076394010921346190158279419305059868279703) (941710615539184235704404774471346963784594112480566555272625174715174735366968445576303489897765) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (941710615539184235704404774471346963784594112480566555272625174715174735366968445576303489897765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (941710615539184235704404774471346963784594112480566555272625174715174735366968445576303489897765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (314349403691826095335282637774852113535046166233287263076394010921346190158279419305059868279703 : Int) * 941710615539184235704404774471346963784594112480566555272625174715174735366968445576303489897765 = (314349403691826095335282637774852113535046166233287263076394010921346190158279419305059868279703 : Int) * 941710615539184235704404774471346963784594112480566555272625174715174735366968445576303489897765 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G004082P02LogY ^ 2) * q11EdgeS001G004082P02LogH2)) = q11EdgeS001G004082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082P02LogY ^ 2) 1 4 q11EdgeS001G004082P02LogH2 q11EdgeS001G004082P02LogH1 q11EdgeS001G004082P02LogH2_exact hBridge32
theorem q11EdgeS001G004082P02LogH0_exact : hsum (q11EdgeS001G004082P02LogY ^ 2) 0 6 = q11EdgeS001G004082P02LogH0 := by
  have hBridge1 : q11EdgeS001G004082P02LogY = N3.frac (-25486799919) (524269013969) := rfl
  have hInt2 : (524269013969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (524269013969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (274857999008027517132961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25486799919 : Int) * (-25486799919 : Int) * (274857999008027517132961 : Int) = (649576970111138406561 : Int) * 524269013969 * 524269013969 := rfl
  have hBridge6 : (q11EdgeS001G004082P02LogY * q11EdgeS001G004082P02LogY) = N3.frac (649576970111138406561) (274857999008027517132961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P02LogY ^ 2) = (q11EdgeS001G004082P02LogY * q11EdgeS001G004082P02LogY) := pow_two q11EdgeS001G004082P02LogY
  have hBridge8 : (q11EdgeS001G004082P02LogY ^ 2) = N3.frac (649576970111138406561) (274857999008027517132961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082P02LogH0 = N3.frac (86346963188308154239731212227023526177171776351600356713863743116935030962096229953785715681473312783261583286493354516) (86278898477239361072863034189398433588667423922251142332119244326949790226192342949558789158157081675606508373267244055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082P02LogH1 = N3.frac (314349403691826095335282637774852113535046166233287263076394010921346190158279419305059868279703) (941710615539184235704404774471346963784594112480566555272625174715174735366968445576303489897765) := rfl
  have hInt19 : (274857999008027517132961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (941710615539184235704404774471346963784594112480566555272625174715174735366968445576303489897765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (86278898477239361072863034189398433588667423922251142332119244326949790226192342949558789158157081675606508373267244055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (649576970111138406561 : Int) * (314349403691826095335282637774852113535046166233287263076394010921346190158279419305059868279703 : Int) * (86278898477239361072863034189398433588667423922251142332119244326949790226192342949558789158157081675606508373267244055 : Int) = (68064711068793166868178037625092588504352429349214381744498789985240735903887004226926523316231107655074913226110461 : Int) * 274857999008027517132961 * 941710615539184235704404774471346963784594112480566555272625174715174735366968445576303489897765 := rfl
  have hBridge23 : ((q11EdgeS001G004082P02LogY ^ 2) * q11EdgeS001G004082P02LogH1) = N3.frac (68064711068793166868178037625092588504352429349214381744498789985240735903887004226926523316231107655074913226110461) (86278898477239361072863034189398433588667423922251142332119244326949790226192342949558789158157081675606508373267244055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (86278898477239361072863034189398433588667423922251142332119244326949790226192342949558789158157081675606508373267244055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (86278898477239361072863034189398433588667423922251142332119244326949790226192342949558789158157081675606508373267244055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 86278898477239361072863034189398433588667423922251142332119244326949790226192342949558789158157081675606508373267244055 + (68064711068793166868178037625092588504352429349214381744498789985240735903887004226926523316231107655074913226110461 : Int) * 1) * (86278898477239361072863034189398433588667423922251142332119244326949790226192342949558789158157081675606508373267244055 : Int) = (86346963188308154239731212227023526177171776351600356713863743116935030962096229953785715681473312783261583286493354516 : Int) * 1 * 86278898477239361072863034189398433588667423922251142332119244326949790226192342949558789158157081675606508373267244055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G004082P02LogY ^ 2) * q11EdgeS001G004082P02LogH1)) = N3.frac (86346963188308154239731212227023526177171776351600356713863743116935030962096229953785715681473312783261583286493354516) (86278898477239361072863034189398433588667423922251142332119244326949790226192342949558789158157081675606508373267244055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (86278898477239361072863034189398433588667423922251142332119244326949790226192342949558789158157081675606508373267244055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (86278898477239361072863034189398433588667423922251142332119244326949790226192342949558789158157081675606508373267244055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (86346963188308154239731212227023526177171776351600356713863743116935030962096229953785715681473312783261583286493354516 : Int) * 86278898477239361072863034189398433588667423922251142332119244326949790226192342949558789158157081675606508373267244055 = (86346963188308154239731212227023526177171776351600356713863743116935030962096229953785715681473312783261583286493354516 : Int) * 86278898477239361072863034189398433588667423922251142332119244326949790226192342949558789158157081675606508373267244055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G004082P02LogY ^ 2) * q11EdgeS001G004082P02LogH1)) = q11EdgeS001G004082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082P02LogY ^ 2) 0 5 q11EdgeS001G004082P02LogH1 q11EdgeS001G004082P02LogH0 q11EdgeS001G004082P02LogH1_exact hBridge32
theorem q11EdgeS001G004082P02LogP0_exact : (q11EdgeS001G004082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G004082P02LogP0 := by
  have hBridge1 : q11EdgeS001G004082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G004082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G004082P02LogP1_exact : (q11EdgeS001G004082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G004082P02LogP1 := by
  have hBridge1 : q11EdgeS001G004082P02LogP1 = N3.frac (649576970111138406561) (274857999008027517132961) := rfl
  have hBridge2 : q11EdgeS001G004082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G004082P02LogY = N3.frac (-25486799919) (524269013969) := rfl
  have hInt4 : (524269013969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (524269013969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (274857999008027517132961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25486799919 : Int) * (-25486799919 : Int) * (274857999008027517132961 : Int) = (649576970111138406561 : Int) * 524269013969 * 524269013969 := rfl
  have hBridge8 : (q11EdgeS001G004082P02LogY * q11EdgeS001G004082P02LogY) = N3.frac (649576970111138406561) (274857999008027517132961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P02LogY ^ 2) = (q11EdgeS001G004082P02LogY * q11EdgeS001G004082P02LogY) := pow_two q11EdgeS001G004082P02LogY
  have hBridge10 : (q11EdgeS001G004082P02LogY ^ 2) = N3.frac (649576970111138406561) (274857999008027517132961) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (274857999008027517132961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (274857999008027517132961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (649576970111138406561 : Int) * (274857999008027517132961 : Int) = (649576970111138406561 : Int) * 1 * 274857999008027517132961 := rfl
  have hBridge15 : (q11EdgeS001G004082P02LogP0 * (q11EdgeS001G004082P02LogY ^ 2)) = N3.frac (649576970111138406561) (274857999008027517132961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (274857999008027517132961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (274857999008027517132961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (649576970111138406561 : Int) * 274857999008027517132961 = (649576970111138406561 : Int) * 274857999008027517132961 := rfl
  have hBridge19 : (q11EdgeS001G004082P02LogP0 * (q11EdgeS001G004082P02LogY ^ 2)) = q11EdgeS001G004082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P02LogY ^ 2) 0 q11EdgeS001G004082P02LogP0 q11EdgeS001G004082P02LogP1 q11EdgeS001G004082P02LogP0_exact hBridge19
theorem q11EdgeS001G004082P02LogP2_exact : (q11EdgeS001G004082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G004082P02LogP2 := by
  have hBridge1 : q11EdgeS001G004082P02LogP2 = N3.frac (421950240098766798781396745752918127846721) (75546919618696855592272195841397982393352627521) := rfl
  have hBridge2 : q11EdgeS001G004082P02LogP1 = N3.frac (649576970111138406561) (274857999008027517132961) := rfl
  have hBridge3 : q11EdgeS001G004082P02LogY = N3.frac (-25486799919) (524269013969) := rfl
  have hInt4 : (524269013969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (524269013969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (274857999008027517132961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25486799919 : Int) * (-25486799919 : Int) * (274857999008027517132961 : Int) = (649576970111138406561 : Int) * 524269013969 * 524269013969 := rfl
  have hBridge8 : (q11EdgeS001G004082P02LogY * q11EdgeS001G004082P02LogY) = N3.frac (649576970111138406561) (274857999008027517132961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P02LogY ^ 2) = (q11EdgeS001G004082P02LogY * q11EdgeS001G004082P02LogY) := pow_two q11EdgeS001G004082P02LogY
  have hBridge10 : (q11EdgeS001G004082P02LogY ^ 2) = N3.frac (649576970111138406561) (274857999008027517132961) := hBridge9.trans hBridge8
  have hInt11 : (274857999008027517132961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (274857999008027517132961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (75546919618696855592272195841397982393352627521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (649576970111138406561 : Int) * (649576970111138406561 : Int) * (75546919618696855592272195841397982393352627521 : Int) = (421950240098766798781396745752918127846721 : Int) * 274857999008027517132961 * 274857999008027517132961 := rfl
  have hBridge15 : (q11EdgeS001G004082P02LogP1 * (q11EdgeS001G004082P02LogY ^ 2)) = N3.frac (421950240098766798781396745752918127846721) (75546919618696855592272195841397982393352627521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (75546919618696855592272195841397982393352627521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (75546919618696855592272195841397982393352627521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (421950240098766798781396745752918127846721 : Int) * 75546919618696855592272195841397982393352627521 = (421950240098766798781396745752918127846721 : Int) * 75546919618696855592272195841397982393352627521 := rfl
  have hBridge19 : (q11EdgeS001G004082P02LogP1 * (q11EdgeS001G004082P02LogY ^ 2)) = q11EdgeS001G004082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P02LogY ^ 2) 1 q11EdgeS001G004082P02LogP1 q11EdgeS001G004082P02LogP2 q11EdgeS001G004082P02LogP1_exact hBridge19
theorem q11EdgeS001G004082P02LogP3_exact : (q11EdgeS001G004082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G004082P02LogP3 := by
  have hBridge1 : q11EdgeS001G004082P02LogP3 = N3.frac (274089158501024315221627699751736277037675816560145853988736481) (20764675157615314907265412117837833540422389140510846520422054064819681) := rfl
  have hBridge2 : q11EdgeS001G004082P02LogP2 = N3.frac (421950240098766798781396745752918127846721) (75546919618696855592272195841397982393352627521) := rfl
  have hBridge3 : q11EdgeS001G004082P02LogY = N3.frac (-25486799919) (524269013969) := rfl
  have hInt4 : (524269013969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (524269013969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (274857999008027517132961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25486799919 : Int) * (-25486799919 : Int) * (274857999008027517132961 : Int) = (649576970111138406561 : Int) * 524269013969 * 524269013969 := rfl
  have hBridge8 : (q11EdgeS001G004082P02LogY * q11EdgeS001G004082P02LogY) = N3.frac (649576970111138406561) (274857999008027517132961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P02LogY ^ 2) = (q11EdgeS001G004082P02LogY * q11EdgeS001G004082P02LogY) := pow_two q11EdgeS001G004082P02LogY
  have hBridge10 : (q11EdgeS001G004082P02LogY ^ 2) = N3.frac (649576970111138406561) (274857999008027517132961) := hBridge9.trans hBridge8
  have hInt11 : (75546919618696855592272195841397982393352627521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (274857999008027517132961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20764675157615314907265412117837833540422389140510846520422054064819681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (421950240098766798781396745752918127846721 : Int) * (649576970111138406561 : Int) * (20764675157615314907265412117837833540422389140510846520422054064819681 : Int) = (274089158501024315221627699751736277037675816560145853988736481 : Int) * 75546919618696855592272195841397982393352627521 * 274857999008027517132961 := rfl
  have hBridge15 : (q11EdgeS001G004082P02LogP2 * (q11EdgeS001G004082P02LogY ^ 2)) = N3.frac (274089158501024315221627699751736277037675816560145853988736481) (20764675157615314907265412117837833540422389140510846520422054064819681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20764675157615314907265412117837833540422389140510846520422054064819681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20764675157615314907265412117837833540422389140510846520422054064819681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274089158501024315221627699751736277037675816560145853988736481 : Int) * 20764675157615314907265412117837833540422389140510846520422054064819681 = (274089158501024315221627699751736277037675816560145853988736481 : Int) * 20764675157615314907265412117837833540422389140510846520422054064819681 := rfl
  have hBridge19 : (q11EdgeS001G004082P02LogP2 * (q11EdgeS001G004082P02LogY ^ 2)) = q11EdgeS001G004082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P02LogY ^ 2) 2 q11EdgeS001G004082P02LogP2 q11EdgeS001G004082P02LogP3 q11EdgeS001G004082P02LogP2_exact hBridge19
theorem q11EdgeS001G004082P02LogP4_exact : (q11EdgeS001G004082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G004082P02LogP4 := by
  have hBridge1 : q11EdgeS001G004082P02LogP4 = N3.frac (178042005119406948909439009352850483192401737886481110207445003886501308540070451841) (5707337063873843852753968330129375538088449166548888213773485907364695365860414821674566605441) := rfl
  have hBridge2 : q11EdgeS001G004082P02LogP3 = N3.frac (274089158501024315221627699751736277037675816560145853988736481) (20764675157615314907265412117837833540422389140510846520422054064819681) := rfl
  have hBridge3 : q11EdgeS001G004082P02LogY = N3.frac (-25486799919) (524269013969) := rfl
  have hInt4 : (524269013969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (524269013969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (274857999008027517132961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25486799919 : Int) * (-25486799919 : Int) * (274857999008027517132961 : Int) = (649576970111138406561 : Int) * 524269013969 * 524269013969 := rfl
  have hBridge8 : (q11EdgeS001G004082P02LogY * q11EdgeS001G004082P02LogY) = N3.frac (649576970111138406561) (274857999008027517132961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P02LogY ^ 2) = (q11EdgeS001G004082P02LogY * q11EdgeS001G004082P02LogY) := pow_two q11EdgeS001G004082P02LogY
  have hBridge10 : (q11EdgeS001G004082P02LogY ^ 2) = N3.frac (649576970111138406561) (274857999008027517132961) := hBridge9.trans hBridge8
  have hInt11 : (20764675157615314907265412117837833540422389140510846520422054064819681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (274857999008027517132961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5707337063873843852753968330129375538088449166548888213773485907364695365860414821674566605441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274089158501024315221627699751736277037675816560145853988736481 : Int) * (649576970111138406561 : Int) * (5707337063873843852753968330129375538088449166548888213773485907364695365860414821674566605441 : Int) = (178042005119406948909439009352850483192401737886481110207445003886501308540070451841 : Int) * 20764675157615314907265412117837833540422389140510846520422054064819681 * 274857999008027517132961 := rfl
  have hBridge15 : (q11EdgeS001G004082P02LogP3 * (q11EdgeS001G004082P02LogY ^ 2)) = N3.frac (178042005119406948909439009352850483192401737886481110207445003886501308540070451841) (5707337063873843852753968330129375538088449166548888213773485907364695365860414821674566605441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5707337063873843852753968330129375538088449166548888213773485907364695365860414821674566605441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5707337063873843852753968330129375538088449166548888213773485907364695365860414821674566605441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (178042005119406948909439009352850483192401737886481110207445003886501308540070451841 : Int) * 5707337063873843852753968330129375538088449166548888213773485907364695365860414821674566605441 = (178042005119406948909439009352850483192401737886481110207445003886501308540070451841 : Int) * 5707337063873843852753968330129375538088449166548888213773485907364695365860414821674566605441 := rfl
  have hBridge19 : (q11EdgeS001G004082P02LogP3 * (q11EdgeS001G004082P02LogY ^ 2)) = q11EdgeS001G004082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P02LogY ^ 2) 3 q11EdgeS001G004082P02LogP3 q11EdgeS001G004082P02LogP4 q11EdgeS001G004082P02LogP3_exact hBridge19
theorem q11EdgeS001G004082P02LogP5_exact : (q11EdgeS001G004082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G004082P02LogP5 := by
  have hBridge1 : q11EdgeS001G004082P02LogP5 = N3.frac (115651986237976158819434488934332065927046426424317045062058891558113413793480295221792553006288028928801) (1568707245040715655870236985261789701612134980404566224220349896853632549567133508173796166511946939556481970423040801) := rfl
  have hBridge2 : q11EdgeS001G004082P02LogP4 = N3.frac (178042005119406948909439009352850483192401737886481110207445003886501308540070451841) (5707337063873843852753968330129375538088449166548888213773485907364695365860414821674566605441) := rfl
  have hBridge3 : q11EdgeS001G004082P02LogY = N3.frac (-25486799919) (524269013969) := rfl
  have hInt4 : (524269013969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (524269013969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (274857999008027517132961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25486799919 : Int) * (-25486799919 : Int) * (274857999008027517132961 : Int) = (649576970111138406561 : Int) * 524269013969 * 524269013969 := rfl
  have hBridge8 : (q11EdgeS001G004082P02LogY * q11EdgeS001G004082P02LogY) = N3.frac (649576970111138406561) (274857999008027517132961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P02LogY ^ 2) = (q11EdgeS001G004082P02LogY * q11EdgeS001G004082P02LogY) := pow_two q11EdgeS001G004082P02LogY
  have hBridge10 : (q11EdgeS001G004082P02LogY ^ 2) = N3.frac (649576970111138406561) (274857999008027517132961) := hBridge9.trans hBridge8
  have hInt11 : (5707337063873843852753968330129375538088449166548888213773485907364695365860414821674566605441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (274857999008027517132961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1568707245040715655870236985261789701612134980404566224220349896853632549567133508173796166511946939556481970423040801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (178042005119406948909439009352850483192401737886481110207445003886501308540070451841 : Int) * (649576970111138406561 : Int) * (1568707245040715655870236985261789701612134980404566224220349896853632549567133508173796166511946939556481970423040801 : Int) = (115651986237976158819434488934332065927046426424317045062058891558113413793480295221792553006288028928801 : Int) * 5707337063873843852753968330129375538088449166548888213773485907364695365860414821674566605441 * 274857999008027517132961 := rfl
  have hBridge15 : (q11EdgeS001G004082P02LogP4 * (q11EdgeS001G004082P02LogY ^ 2)) = N3.frac (115651986237976158819434488934332065927046426424317045062058891558113413793480295221792553006288028928801) (1568707245040715655870236985261789701612134980404566224220349896853632549567133508173796166511946939556481970423040801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1568707245040715655870236985261789701612134980404566224220349896853632549567133508173796166511946939556481970423040801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1568707245040715655870236985261789701612134980404566224220349896853632549567133508173796166511946939556481970423040801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (115651986237976158819434488934332065927046426424317045062058891558113413793480295221792553006288028928801 : Int) * 1568707245040715655870236985261789701612134980404566224220349896853632549567133508173796166511946939556481970423040801 = (115651986237976158819434488934332065927046426424317045062058891558113413793480295221792553006288028928801 : Int) * 1568707245040715655870236985261789701612134980404566224220349896853632549567133508173796166511946939556481970423040801 := rfl
  have hBridge19 : (q11EdgeS001G004082P02LogP4 * (q11EdgeS001G004082P02LogY ^ 2)) = q11EdgeS001G004082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P02LogY ^ 2) 4 q11EdgeS001G004082P02LogP4 q11EdgeS001G004082P02LogP5 q11EdgeS001G004082P02LogP4_exact hBridge19
theorem q11EdgeS001G004082P02LogP6_exact : (q11EdgeS001G004082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G004082P02LogP6 := by
  have hBridge1 : q11EdgeS001G004082P02LogP6 = N3.frac (75124866807799629644270403672161368378020111500014941556633597990747148814035755265204922891890855202057881061526414860263361) (431171734401286602986630336052371080057298840909412444329734109101172038736793356661459102862474971462174178726036786566351055491139044941761) := rfl
  have hBridge2 : q11EdgeS001G004082P02LogP5 = N3.frac (115651986237976158819434488934332065927046426424317045062058891558113413793480295221792553006288028928801) (1568707245040715655870236985261789701612134980404566224220349896853632549567133508173796166511946939556481970423040801) := rfl
  have hBridge3 : q11EdgeS001G004082P02LogY = N3.frac (-25486799919) (524269013969) := rfl
  have hInt4 : (524269013969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (524269013969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (274857999008027517132961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25486799919 : Int) * (-25486799919 : Int) * (274857999008027517132961 : Int) = (649576970111138406561 : Int) * 524269013969 * 524269013969 := rfl
  have hBridge8 : (q11EdgeS001G004082P02LogY * q11EdgeS001G004082P02LogY) = N3.frac (649576970111138406561) (274857999008027517132961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P02LogY ^ 2) = (q11EdgeS001G004082P02LogY * q11EdgeS001G004082P02LogY) := pow_two q11EdgeS001G004082P02LogY
  have hBridge10 : (q11EdgeS001G004082P02LogY ^ 2) = N3.frac (649576970111138406561) (274857999008027517132961) := hBridge9.trans hBridge8
  have hInt11 : (1568707245040715655870236985261789701612134980404566224220349896853632549567133508173796166511946939556481970423040801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (274857999008027517132961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (431171734401286602986630336052371080057298840909412444329734109101172038736793356661459102862474971462174178726036786566351055491139044941761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (115651986237976158819434488934332065927046426424317045062058891558113413793480295221792553006288028928801 : Int) * (649576970111138406561 : Int) * (431171734401286602986630336052371080057298840909412444329734109101172038736793356661459102862474971462174178726036786566351055491139044941761 : Int) = (75124866807799629644270403672161368378020111500014941556633597990747148814035755265204922891890855202057881061526414860263361 : Int) * 1568707245040715655870236985261789701612134980404566224220349896853632549567133508173796166511946939556481970423040801 * 274857999008027517132961 := rfl
  have hBridge15 : (q11EdgeS001G004082P02LogP5 * (q11EdgeS001G004082P02LogY ^ 2)) = N3.frac (75124866807799629644270403672161368378020111500014941556633597990747148814035755265204922891890855202057881061526414860263361) (431171734401286602986630336052371080057298840909412444329734109101172038736793356661459102862474971462174178726036786566351055491139044941761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (431171734401286602986630336052371080057298840909412444329734109101172038736793356661459102862474971462174178726036786566351055491139044941761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (431171734401286602986630336052371080057298840909412444329734109101172038736793356661459102862474971462174178726036786566351055491139044941761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (75124866807799629644270403672161368378020111500014941556633597990747148814035755265204922891890855202057881061526414860263361 : Int) * 431171734401286602986630336052371080057298840909412444329734109101172038736793356661459102862474971462174178726036786566351055491139044941761 = (75124866807799629644270403672161368378020111500014941556633597990747148814035755265204922891890855202057881061526414860263361 : Int) * 431171734401286602986630336052371080057298840909412444329734109101172038736793356661459102862474971462174178726036786566351055491139044941761 := rfl
  have hBridge19 : (q11EdgeS001G004082P02LogP5 * (q11EdgeS001G004082P02LogY ^ 2)) = q11EdgeS001G004082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P02LogY ^ 2) 5 q11EdgeS001G004082P02LogP5 q11EdgeS001G004082P02LogP6 q11EdgeS001G004082P02LogP5_exact hBridge19
def q11EdgeS001G004082P02LogPositive : QI := ⟨((354314794085 : Rat) / 274877906944), ((708629588171 : Rat) / 549755813888)⟩
theorem q11EdgeS001G004082P02LogPositive_exact : logPos q11EdgeS001G004082P02LogArgument q11EdgeS001G004082P02LogK = q11EdgeS001G004082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G004082P02LogArgument q11EdgeS001G004082P02LogK q11EdgeS001G004082P02LogDown q11EdgeS001G004082P02LogUp q11EdgeS001G004082P02LogY q11EdgeS001G004082P02LogH0 q11EdgeS001G004082P02LogP6 q11EdgeS001G004082P02LogPositive
    q11EdgeS001G004082P02LogDown_exact q11EdgeS001G004082P02LogUp_exact q11EdgeS001G004082P02LogY_exact q11EdgeS001G004082P02LogH0_exact q11EdgeS001G004082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082P02LogDown = N3.frac (249391107025) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G004082P02LogUp = N3.frac (997564428101) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G004082P02LogY = N3.frac (-25486799919) (524269013969) := rfl
  have hBridge7 : q11EdgeS001G004082P02LogH0 = N3.frac (86346963188308154239731212227023526177171776351600356713863743116935030962096229953785715681473312783261583286493354516) (86278898477239361072863034189398433588667423922251142332119244326949790226192342949558789158157081675606508373267244055) := rfl
  have hBridge8 : q11EdgeS001G004082P02LogP6 = N3.frac (75124866807799629644270403672161368378020111500014941556633597990747148814035755265204922891890855202057881061526414860263361) (431171734401286602986630336052371080057298840909412444329734109101172038736793356661459102862474971462174178726036786566351055491139044941761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (249391107025 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 249391107024 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G004082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (524269013969 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 524269013968 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-25486799919 : Int) * 1 < (0 : Int) * 524269013969 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25486799918 rfl
  have hBridge16 : q11EdgeS001G004082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G004082P02LogY) = N3.frac (25486799919) (524269013969) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-25486799919) (524269013969))
  have hInt18 : (524269013969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (86278898477239361072863034189398433588667423922251142332119244326949790226192342949558789158157081675606508373267244055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (45233353030993735418865464898265451970803800472389928909244031341419363575257253115503075495544580803284822464891760239640927204295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-25486799919 : Int) * (86346963188308154239731212227023526177171776351600356713863743116935030962096229953785715681473312783261583286493354516 : Int) * (45233353030993735418865464898265451970803800472389928909244031341419363575257253115503075495544580803284822464891760239640927204295 : Int) = (-2200707774393668247224220966369475016583436009167054087015273554249736554653016685656351152173931058045092985462010581672427084204 : Int) * 524269013969 * 86278898477239361072863034189398433588667423922251142332119244326949790226192342949558789158157081675606508373267244055 := rfl
  have hBridge22 : (q11EdgeS001G004082P02LogY * q11EdgeS001G004082P02LogH0) = N3.frac (-2200707774393668247224220966369475016583436009167054087015273554249736554653016685656351152173931058045092985462010581672427084204) (45233353030993735418865464898265451970803800472389928909244031341419363575257253115503075495544580803284822464891760239640927204295) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (45233353030993735418865464898265451970803800472389928909244031341419363575257253115503075495544580803284822464891760239640927204295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (45233353030993735418865464898265451970803800472389928909244031341419363575257253115503075495544580803284822464891760239640927204295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2200707774393668247224220966369475016583436009167054087015273554249736554653016685656351152173931058045092985462010581672427084204 : Int) * (45233353030993735418865464898265451970803800472389928909244031341419363575257253115503075495544580803284822464891760239640927204295 : Int) = (-4401415548787336494448441932738950033166872018334108174030547108499473109306033371312702304347862116090185970924021163344854168408 : Int) * 1 * 45233353030993735418865464898265451970803800472389928909244031341419363575257253115503075495544580803284822464891760239640927204295 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G004082P02LogY * q11EdgeS001G004082P02LogH0)) = N3.frac (-4401415548787336494448441932738950033166872018334108174030547108499473109306033371312702304347862116090185970924021163344854168408) (45233353030993735418865464898265451970803800472389928909244031341419363575257253115503075495544580803284822464891760239640927204295) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (524269013969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (431171734401286602986630336052371080057298840909412444329734109101172038736793356661459102862474971462174178726036786566351055491139044941761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (226049980045866083912770256772079698086131623345144261439887806486418133610772125417812901602529098699415470861631682680362173056641870108293416500459409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25486799919 : Int) * (75124866807799629644270403672161368378020111500014941556633597990747148814035755265204922891890855202057881061526414860263361 : Int) * (226049980045866083912770256772079698086131623345144261439887806486418133610772125417812901602529098699415470861631682680362173056641870108293416500459409 : Int) = (1914692449271913389385820923125739666131852139158951780964398919183252995143047433356328652279445094120649531672223064276920625453467759 : Int) * 524269013969 * 431171734401286602986630336052371080057298840909412444329734109101172038736793356661459102862474971462174178726036786566351055491139044941761 := rfl
  have hBridge32 : ((-q11EdgeS001G004082P02LogY) * q11EdgeS001G004082P02LogP6) = N3.frac (1914692449271913389385820923125739666131852139158951780964398919183252995143047433356328652279445094120649531672223064276920625453467759) (226049980045866083912770256772079698086131623345144261439887806486418133610772125417812901602529098699415470861631682680362173056641870108293416500459409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (524269013969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (524269013969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (274857999008027517132961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-25486799919 : Int) * (-25486799919 : Int) * (274857999008027517132961 : Int) = (649576970111138406561 : Int) * 524269013969 * 524269013969 := rfl
  have hBridge37 : (q11EdgeS001G004082P02LogY * q11EdgeS001G004082P02LogY) = N3.frac (649576970111138406561) (274857999008027517132961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G004082P02LogY ^ 2) = (q11EdgeS001G004082P02LogY * q11EdgeS001G004082P02LogY) := pow_two q11EdgeS001G004082P02LogY
  have hBridge39 : (q11EdgeS001G004082P02LogY ^ 2) = N3.frac (649576970111138406561) (274857999008027517132961) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274857999008027517132961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (274857999008027517132961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 274857999008027517132961 - (649576970111138406561 : Int) * 1) * (274857999008027517132961 : Int) = (274208422037916378726400 : Int) * 1 * 274857999008027517132961 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G004082P02LogY ^ 2)) = N3.frac (274208422037916378726400) (274857999008027517132961) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (226049980045866083912770256772079698086131623345144261439887806486418133610772125417812901602529098699415470861631682680362173056641870108293416500459409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (274857999008027517132961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (225515751965687167739649454355223651427693424045504784527919687601985739499555229692774422276656517572241150294556262579310968075192258012976399358361600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (274208422037916378726400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1914692449271913389385820923125739666131852139158951780964398919183252995143047433356328652279445094120649531672223064276920625453467759 : Int) * 274857999008027517132961 * (225515751965687167739649454355223651427693424045504784527919687601985739499555229692774422276656517572241150294556262579310968075192258012976399358361600 : Int) = (1914692449271913389385820923125739666131852139158951780964398919183252995143047433356328652279445094120649531672223064276920625453467759 : Int) * 226049980045866083912770256772079698086131623345144261439887806486418133610772125417812901602529098699415470861631682680362173056641870108293416500459409 * (274208422037916378726400 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G004082P02LogY) * q11EdgeS001G004082P02LogP6) / ((1 : Rat) - (q11EdgeS001G004082P02LogY ^ 2))) = N3.frac (1914692449271913389385820923125739666131852139158951780964398919183252995143047433356328652279445094120649531672223064276920625453467759) (225515751965687167739649454355223651427693424045504784527919687601985739499555229692774422276656517572241150294556262579310968075192258012976399358361600) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (225515751965687167739649454355223651427693424045504784527919687601985739499555229692774422276656517572241150294556262579310968075192258012976399358361600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (112757875982843583869824727177611825713846712022752392263959843800992869749777614846387211138328258786120575147278131289655484037596129006488199679180800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1914692449271913389385820923125739666131852139158951780964398919183252995143047433356328652279445094120649531672223064276920625453467759 : Int) * (112757875982843583869824727177611825713846712022752392263959843800992869749777614846387211138328258786120575147278131289655484037596129006488199679180800 : Int) = (1914692449271913389385820923125739666131852139158951780964398919183252995143047433356328652279445094120649531672223064276920625453467759 : Int) * 1 * 225515751965687167739649454355223651427693424045504784527919687601985739499555229692774422276656517572241150294556262579310968075192258012976399358361600 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G004082P02LogY) * q11EdgeS001G004082P02LogP6) / ((1 : Rat) - (q11EdgeS001G004082P02LogY ^ 2)))) = N3.frac (1914692449271913389385820923125739666131852139158951780964398919183252995143047433356328652279445094120649531672223064276920625453467759) (112757875982843583869824727177611825713846712022752392263959843800992869749777614846387211138328258786120575147278131289655484037596129006488199679180800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G004082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G004082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G004082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G004082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((997564428101 : Int) * 274877906944 - (249391107025 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS001G004082P02LogUp - q11EdgeS001G004082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (997564428100 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (249391107025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (997564428100 : Int) = (1 : Int) * 1099511627776 * (249391107025 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G004082P02LogUp - q11EdgeS001G004082P02LogDown) / q11EdgeS001G004082P02LogDown) = N3.frac (1) (997564428100) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (45233353030993735418865464898265451970803800472389928909244031341419363575257253115503075495544580803284822464891760239640927204295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (112757875982843583869824727177611825713846712022752392263959843800992869749777614846387211138328258786120575147278131289655484037596129006488199679180800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1240336635811279422568071998953730082852313832250276314903558281810921567247553763310259322521610846647326326620059444186210324413557419071370196470988800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-4401415548787336494448441932738950033166872018334108174030547108499473109306033371312702304347862116090185970924021163344854168408 : Int) * 112757875982843583869824727177611825713846712022752392263959843800992869749777614846387211138328258786120575147278131289655484037596129006488199679180800 - (1914692449271913389385820923125739666131852139158951780964398919183252995143047433356328652279445094120649531672223064276920625453467759 : Int) * 45233353030993735418865464898265451970803800472389928909244031341419363575257253115503075495544580803284822464891760239640927204295) * (1240336635811279422568071998953730082852313832250276314903558281810921567247553763310259322521610846647326326620059444186210324413557419071370196470988800 : Int) = (-120690521236612550322197478942127371437196600737695510629914781984032740054658449081212577875341809681749399287641649285860847227240921069520425403702469 : Int) * 45233353030993735418865464898265451970803800472389928909244031341419363575257253115503075495544580803284822464891760239640927204295 * 112757875982843583869824727177611825713846712022752392263959843800992869749777614846387211138328258786120575147278131289655484037596129006488199679180800 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G004082P02LogY * q11EdgeS001G004082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G004082P02LogY) * q11EdgeS001G004082P02LogP6) / ((1 : Rat) - (q11EdgeS001G004082P02LogY ^ 2))))) = N3.frac (-120690521236612550322197478942127371437196600737695510629914781984032740054658449081212577875341809681749399287641649285860847227240921069520425403702469) (1240336635811279422568071998953730082852313832250276314903558281810921567247553763310259322521610846647326326620059444186210324413557419071370196470988800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G004082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1240336635811279422568071998953730082852313832250276314903558281810921567247553763310259322521610846647326326620059444186210324413557419071370196470988800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (23657543865418995334016265849184610039755131382947469995566526066034728379202914491849123430664269383379484684373082050060469139357708341052440576000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-120690521236612550322197478942127371437196600737695510629914781984032740054658449081212577875341809681749399287641649285860847227240921069520425403702469 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1240336635811279422568071998953730082852313832250276314903558281810921567247553763310259322521610846647326326620059444186210324413557419071370196470988800) * (23657543865418995334016265849184610039755131382947469995566526066034728379202914491849123430664269383379484684373082050060469139357708341052440576000000000000000000000 : Int) = (30494330651836004261191422413986260982167414872721261646080246297580287099243255174966334936904910319900672164452849867330469013759712224236588127505299587275844767759 : Int) * 1240336635811279422568071998953730082852313832250276314903558281810921567247553763310259322521610846647326326620059444186210324413557419071370196470988800 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G004082P02LogY * q11EdgeS001G004082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G004082P02LogY) * q11EdgeS001G004082P02LogP6) / ((1 : Rat) - (q11EdgeS001G004082P02LogY ^ 2))))) + ((q11EdgeS001G004082P02LogK : Rat) * L2.lo)) = N3.frac (30494330651836004261191422413986260982167414872721261646080246297580287099243255174966334936904910319900672164452849867330469013759712224236588127505299587275844767759) (23657543865418995334016265849184610039755131382947469995566526066034728379202914491849123430664269383379484684373082050060469139357708341052440576000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (45233353030993735418865464898265451970803800472389928909244031341419363575257253115503075495544580803284822464891760239640927204295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (112757875982843583869824727177611825713846712022752392263959843800992869749777614846387211138328258786120575147278131289655484037596129006488199679180800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1240336635811279422568071998953730082852313832250276314903558281810921567247553763310259322521610846647326326620059444186210324413557419071370196470988800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-4401415548787336494448441932738950033166872018334108174030547108499473109306033371312702304347862116090185970924021163344854168408 : Int) * 112757875982843583869824727177611825713846712022752392263959843800992869749777614846387211138328258786120575147278131289655484037596129006488199679180800 + (1914692449271913389385820923125739666131852139158951780964398919183252995143047433356328652279445094120649531672223064276920625453467759 : Int) * 45233353030993735418865464898265451970803800472389928909244031341419363575257253115503075495544580803284822464891760239640927204295) * (1240336635811279422568071998953730082852313832250276314903558281810921567247553763310259322521610846647326326620059444186210324413557419071370196470988800 : Int) = (-120690521236612508198963594960032804949136291971422855729167720487093558837882227049646684728298275842519049139849578631571150438333506977266665427411771 : Int) * 45233353030993735418865464898265451970803800472389928909244031341419363575257253115503075495544580803284822464891760239640927204295 * 112757875982843583869824727177611825713846712022752392263959843800992869749777614846387211138328258786120575147278131289655484037596129006488199679180800 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G004082P02LogY * q11EdgeS001G004082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G004082P02LogY) * q11EdgeS001G004082P02LogP6) / ((1 : Rat) - (q11EdgeS001G004082P02LogY ^ 2))))) = N3.frac (-120690521236612508198963594960032804949136291971422855729167720487093558837882227049646684728298275842519049139849578631571150438333506977266665427411771) (1240336635811279422568071998953730082852313832250276314903558281810921567247553763310259322521610846647326326620059444186210324413557419071370196470988800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1240336635811279422568071998953730082852313832250276314903558281810921567247553763310259322521610846647326326620059444186210324413557419071370196470988800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (997564428100 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1240336635811279422568071998953730082852313832250276314903558281810921567247553763310259322521610846647326326620059444186210324413557419071370196470988800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-120690521236612508198963594960032804949136291971422855729167720487093558837882227049646684728298275842519049139849578631571150438333506977266665427411771 : Int) * 997564428100 + (1 : Int) * 1240336635811279422568071998953730082852313832250276314903558281810921567247553763310259322521610846647326326620059444186210324413557419071370196470988800) * (1240336635811279422568071998953730082852313832250276314903558281810921567247553763310259322521610846647326326620059444186210324413557419071370196470988800 : Int) = (-120690521235369143258441735324801419136900221038038784882054606275093763211036817918274758092023844995538038142984697211667942640515069184463057518699323 : Int) * 1240336635811279422568071998953730082852313832250276314903558281810921567247553763310259322521610846647326326620059444186210324413557419071370196470988800 * 997564428100 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G004082P02LogY * q11EdgeS001G004082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G004082P02LogY) * q11EdgeS001G004082P02LogP6) / ((1 : Rat) - (q11EdgeS001G004082P02LogY ^ 2))))) + ((q11EdgeS001G004082P02LogUp - q11EdgeS001G004082P02LogDown) / q11EdgeS001G004082P02LogDown)) = N3.frac (-120690521235369143258441735324801419136900221038038784882054606275093763211036817918274758092023844995538038142984697211667942640515069184463057518699323) (1240336635811279422568071998953730082852313832250276314903558281810921567247553763310259322521610846647326326620059444186210324413557419071370196470988800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G004082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1240336635811279422568071998953730082852313832250276314903558281810921567247553763310259322521610846647326326620059444186210324413557419071370196470988800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (23657543865418995334016265849184610039755131382947469995566526066034728379202914491849123430664269383379484684373082050060469139357708341052440576000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-120690521235369143258441735324801419136900221038038784882054606275093763211036817918274758092023844995538038142984697211667942640515069184463057518699323 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1240336635811279422568071998953730082852313832250276314903558281810921567247553763310259322521610846647326326620059444186210324413557419071370196470988800) * (23657543865418995334016265849184610039755131382947469995566526066034728379202914491849123430664269383379484684373082050060469139357708341052440576000000000000000000000 : Int) = (30494330651859720368869576727816608255906896297006467218467270287704789843411131375195210343509926498276524363810839631877579709407256527623844531119920956411562930161 : Int) * 1240336635811279422568071998953730082852313832250276314903558281810921567247553763310259322521610846647326326620059444186210324413557419071370196470988800 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G004082P02LogY * q11EdgeS001G004082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G004082P02LogY) * q11EdgeS001G004082P02LogP6) / ((1 : Rat) - (q11EdgeS001G004082P02LogY ^ 2))))) + ((q11EdgeS001G004082P02LogUp - q11EdgeS001G004082P02LogDown) / q11EdgeS001G004082P02LogDown)) + ((q11EdgeS001G004082P02LogK : Rat) * L2.hi)) = N3.frac (30494330651859720368869576727816608255906896297006467218467270287704789843411131375195210343509926498276524363810839631877579709407256527623844531119920956411562930161) (23657543865418995334016265849184610039755131382947469995566526066034728379202914491849123430664269383379484684373082050060469139357708341052440576000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (23657543865418995334016265849184610039755131382947469995566526066034728379202914491849123430664269383379484684373082050060469139357708341052440576000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1417259176340 : Int) * 23657543865418995334016265849184610039755131382947469995566526066034728379202914491849123430664269383379484684373082050060469139357708341052440576000000000000000000000 ≤ (30494330651836004261191422413986260982167414872721261646080246297580287099243255174966334936904910319900672164452849867330469013759712224236588127505299587275844767759 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8631032148057001952994075855398676167049803802610632547979165993618976770632295582898675805000788745846986494730489400376129329766791521272615432205058124190773673984 rfl
  have hInt115 : (30494330651836004261191422413986260982167414872721261646080246297580287099243255174966334936904910319900672164452849867330469013759712224236588127505299587275844767759 : Int) * 1099511627776 < ((1417259176340 : Int)+1) * 23657543865418995334016265849184610039755131382947469995566526066034728379202914491849123430664269383379484684373082050060469139357708341052440576000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15026511717361993381022189993785933872705327580336837447587360072415751608570618908950447625663480637532498189642592649684339809590916819779825143794941875809226326015 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G004082P02LogY * q11EdgeS001G004082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G004082P02LogY) * q11EdgeS001G004082P02LogP6) / ((1 : Rat) - (q11EdgeS001G004082P02LogY ^ 2))))) + ((q11EdgeS001G004082P02LogK : Rat) * L2.lo))) = N3.frac (1417259176340) 1099511627776 := root129_rdn_cert (1417259176340 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (23657543865418995334016265849184610039755131382947469995566526066034728379202914491849123430664269383379484684373082050060469139357708341052440576000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1417259176342 : Int)-1) * 23657543865418995334016265849184610039755131382947469995566526066034728379202914491849123430664269383379484684373082050060469139357708341052440576000000000000000000000 < (30494330651859720368869576727816608255906896297006467218467270287704789843411131375195210343509926498276524363810839631877579709407256527623844531119920956411562930161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11049624440356348133899290462875145501235948589705707794567201070184699913929883165224752547184543009760489978698063759406815584807362013212166628532301129581315751935 rfl
  have hInt119 : (30494330651859720368869576727816608255906896297006467218467270287704789843411131375195210343509926498276524363810839631877579709407256527623844531119920956411562930161 : Int) * 1099511627776 ≤ (1417259176342 : Int) * 23657543865418995334016265849184610039755131382947469995566526066034728379202914491849123430664269383379484684373082050060469139357708341052440576000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12607919425062647200116975386309464538519182793241762200999324995850028465273031326624370883479726373618994705675018290653653554550346327840273947467698870418684248064 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G004082P02LogY * q11EdgeS001G004082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G004082P02LogY) * q11EdgeS001G004082P02LogP6) / ((1 : Rat) - (q11EdgeS001G004082P02LogY ^ 2))))) + ((q11EdgeS001G004082P02LogUp - q11EdgeS001G004082P02LogDown) / q11EdgeS001G004082P02LogDown)) + ((q11EdgeS001G004082P02LogK : Rat) * L2.hi))) = N3.frac (1417259176342) 1099511627776 := root129_rup_cert (1417259176342 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G004082P02LogPositive.lo = N3.frac (354314794085) (274877906944) := rfl
  have hBridge122 : q11EdgeS001G004082P02LogPositive.hi = N3.frac (708629588171) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1417259176340 : Int) * 274877906944 = (354314794085 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G004082P02LogY * q11EdgeS001G004082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G004082P02LogY) * q11EdgeS001G004082P02LogP6) / ((1 : Rat) - (q11EdgeS001G004082P02LogY ^ 2))))) + ((q11EdgeS001G004082P02LogK : Rat) * L2.lo))) = q11EdgeS001G004082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1417259176342 : Int) * 549755813888 = (708629588171 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G004082P02LogY * q11EdgeS001G004082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G004082P02LogY) * q11EdgeS001G004082P02LogP6) / ((1 : Rat) - (q11EdgeS001G004082P02LogY ^ 2))))) + ((q11EdgeS001G004082P02LogUp - q11EdgeS001G004082P02LogDown) / q11EdgeS001G004082P02LogDown)) + ((q11EdgeS001G004082P02LogK : Rat) * L2.hi))) = q11EdgeS001G004082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G004082P02LogValue : QI := ⟨((354314794085 : Rat) / 274877906944), ((708629588171 : Rat) / 549755813888)⟩
theorem q11EdgeS001G004082P02LogValue_exact : logI q11EdgeS001G004082P02LogArgument = q11EdgeS001G004082P02LogValue := by
  refine q11LogI082_exact q11EdgeS001G004082P02LogArgument q11EdgeS001G004082P02LogK q11EdgeS001G004082P02LogPositive q11EdgeS001G004082P02LogValue q11EdgeS001G004082P02LogK_exact q11EdgeS001G004082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082P02LogArgument = N3.frac (355232918929514186977696847512516633435321) (97884084959731480094819800169658025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97884084959731480094819800169658025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97884084959731480094819800169658024999999 rfl
  have hInt7 : (0 : Int) * 97884084959731480094819800169658025000000 < (355232918929514186977696847512516633435321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 355232918929514186977696847512516633435320 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G004082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G004082P02LogPositive.lo = N3.frac (354314794085) (274877906944) := rfl
  have hBridge10 : q11EdgeS001G004082P02LogPositive.hi = N3.frac (708629588171) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G004082P02LogValue.lo = N3.frac (354314794085) (274877906944) := rfl
  have hBridge12 : q11EdgeS001G004082P02LogValue.hi = N3.frac (708629588171) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (354314794085 : Int) * 274877906944 = (354314794085 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS001G004082P02LogPositive.lo = q11EdgeS001G004082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (708629588171 : Int) * 549755813888 = (708629588171 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G004082P02LogPositive.hi = q11EdgeS001G004082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G004082P02AtanMagnitude : Rat := ((595513116818092627861 : Rat) / 24434537587500000000)
def q11EdgeS001G004082P02AtanReduced : Rat := ((24434537587500000000 : Rat) / 595513116818092627861)
def q11EdgeS001G004082P02AtanRatio : Rat := ((24434537587500000000 : Rat) / 595513116818092627861)
def q11EdgeS001G004082P02AtanDown : Rat := ((45114133405 : Rat) / 1099511627776)
def q11EdgeS001G004082P02AtanUp : Rat := ((22557066703 : Rat) / 549755813888)
def q11EdgeS001G004082P02AtanIndex : Nat := 0
theorem q11EdgeS001G004082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G004082P02AtanArgument = q11EdgeS001G004082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS001G004082P02AtanArgument = N3.frac (595513116818092627861) (24434537587500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (24434537587500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24434537587499999999 rfl
  have hInt5 : (0 : Int) * 24434537587500000000 ≤ (595513116818092627861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 595513116818092627861 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G004082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G004082P02AtanMagnitude = N3.frac (595513116818092627861) (24434537587500000000) := rfl
  have hInt8 : (24434537587500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24434537587500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (595513116818092627861 : Int) * 24434537587500000000 = (595513116818092627861 : Int) * 24434537587500000000 := rfl
  have hBridge11 : q11EdgeS001G004082P02AtanArgument = q11EdgeS001G004082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G004082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS001G004082P02AtanMagnitude = q11EdgeS001G004082P02AtanReduced := by
  have hBridge1 : q11EdgeS001G004082P02AtanMagnitude = N3.frac (595513116818092627861) (24434537587500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (24434537587500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24434537587499999999 rfl
  have hInt5 : (1 : Int) * 24434537587500000000 < (595513116818092627861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 571078579230592627860 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G004082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (24434537587500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (595513116818092627861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (595513116818092627861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 24434537587500000000 * (595513116818092627861 : Int) = (24434537587500000000 : Int) * 1 * (595513116818092627861 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G004082P02AtanMagnitude) = N3.frac (24434537587500000000) (595513116818092627861) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G004082P02AtanReduced = N3.frac (24434537587500000000) (595513116818092627861) := rfl
  have hInt14 : (595513116818092627861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (595513116818092627861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (24434537587500000000 : Int) * 595513116818092627861 = (24434537587500000000 : Int) * 595513116818092627861 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G004082P02AtanMagnitude) = q11EdgeS001G004082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G004082P02AtanIndex_exact : atIdx q11EdgeS001G004082P02AtanReduced = q11EdgeS001G004082P02AtanIndex := by
  have hBridge1 : q11EdgeS001G004082P02AtanReduced = N3.frac (24434537587500000000) (595513116818092627861) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (595513116818092627861 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 595513116818092627860 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (24434537587500000000 : Int) * 8 < (1 : Int) * 595513116818092627861 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 400036816118092627860 rfl
  have hBridge13 : q11EdgeS001G004082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G004082P02AtanIndex]
theorem q11EdgeS001G004082P02AtanRatio_exact : (q11EdgeS001G004082P02AtanReduced - (q11EdgeS001G004082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS001G004082P02AtanReduced * ((q11EdgeS001G004082P02AtanIndex : Rat) / 4)) = q11EdgeS001G004082P02AtanRatio := by
  have hBridge1 : q11EdgeS001G004082P02AtanReduced = N3.frac (24434537587500000000) (595513116818092627861) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G004082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G004082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G004082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G004082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (595513116818092627861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (595513116818092627861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((24434537587500000000 : Int) * 1 - (0 : Int) * 595513116818092627861) * (595513116818092627861 : Int) = (24434537587500000000 : Int) * 595513116818092627861 * 1 := rfl
  have hBridge16 : (q11EdgeS001G004082P02AtanReduced - ((q11EdgeS001G004082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (24434537587500000000) (595513116818092627861) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (595513116818092627861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24434537587500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 595513116818092627861 * 1 := rfl
  have hBridge22 : (q11EdgeS001G004082P02AtanReduced * ((q11EdgeS001G004082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G004082P02AtanReduced * ((q11EdgeS001G004082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (595513116818092627861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (595513116818092627861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (24434537587500000000 : Int) * 1 * (595513116818092627861 : Int) = (24434537587500000000 : Int) * 595513116818092627861 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G004082P02AtanReduced - ((q11EdgeS001G004082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G004082P02AtanReduced * ((q11EdgeS001G004082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (24434537587500000000) (595513116818092627861) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G004082P02AtanRatio = N3.frac (24434537587500000000) (595513116818092627861) := rfl
  have hInt35 : (595513116818092627861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (595513116818092627861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (24434537587500000000 : Int) * 595513116818092627861 = (24434537587500000000 : Int) * 595513116818092627861 := rfl
  have hBridge38 : ((q11EdgeS001G004082P02AtanReduced - ((q11EdgeS001G004082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G004082P02AtanReduced * ((q11EdgeS001G004082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G004082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G004082P02AtanDown_exact : rdn q11EdgeS001G004082P02AtanRatio = q11EdgeS001G004082P02AtanDown := by
  have hBridge1 : q11EdgeS001G004082P02AtanRatio = N3.frac (24434537587500000000) (595513116818092627861) := rfl
  have hInt2 : 0 < (595513116818092627861 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (45114133405 : Int) * 595513116818092627861 ≤ (24434537587500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 227201099431826203295 rfl
  have hInt4 : (24434537587500000000 : Int) * 1099511627776 < ((45114133405 : Int)+1) * 595513116818092627861 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 368312017386266424565 rfl
  have hBridge5 : (rdn q11EdgeS001G004082P02AtanRatio) = N3.frac (45114133405) 1099511627776 := root129_rdn_cert (45114133405 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G004082P02AtanDown = N3.frac (45114133405) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (45114133405 : Int) * 1099511627776 = (45114133405 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G004082P02AtanRatio) = q11EdgeS001G004082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G004082P02AtanUp_exact : rup q11EdgeS001G004082P02AtanRatio = q11EdgeS001G004082P02AtanUp := by
  have hBridge1 : q11EdgeS001G004082P02AtanRatio = N3.frac (24434537587500000000) (595513116818092627861) := rfl
  have hInt2 : 0 < (595513116818092627861 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((45114133406 : Int)-1) * 595513116818092627861 < (24434537587500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 227201099431826203294 rfl
  have hInt4 : (24434537587500000000 : Int) * 1099511627776 ≤ (45114133406 : Int) * 595513116818092627861 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 368312017386266424566 rfl
  have hBridge5 : (rup q11EdgeS001G004082P02AtanRatio) = N3.frac (45114133406) 1099511627776 := root129_rup_cert (45114133406 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G004082P02AtanUp = N3.frac (22557066703) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (45114133406 : Int) * 549755813888 = (22557066703 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G004082P02AtanRatio) = q11EdgeS001G004082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G004082P02AtanH0 : Rat := ((162590540236295781676814770227165128795224873772553774904176606011631935957247846698988896189838233961369011852734891659163 : Rat) / (63 * 2 ^ 400))
def q11EdgeS001G004082P02AtanH1 : Rat := ((44810472098947210204207161939287912673024052857257726178571030598729675277612158781019435673432381 : Rat) / (63 * 2 ^ 320))
def q11EdgeS001G004082P02AtanH2 : Rat := ((111177684355520449732510864883388662399962495950153387723808785048950802263 : Rat) / (315 * 2 ^ 240))
def q11EdgeS001G004082P02AtanH3 : Rat := ((13136314900162006199341993958437264180025116456109 : Rat) / (63 * 2 ^ 160))
def q11EdgeS001G004082P02AtanH4 : Rat := ((1207260586405905789974701 : Rat) / (9 * 2 ^ 80))
def q11EdgeS001G004082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G004082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G004082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G004082P02AtanP1 : Rat := ((2035285032884136894025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G004082P02AtanP2 : Rat := ((4142385165082182198077803514976174080700625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G004082P02AtanP3 : Rat := ((8430934526933050031355610117945651468101604259133360283376265625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G004082P02AtanP4 : Rat := ((17159354855892937861295923506125217012455352806564111229408872249824210330090875390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G004082P02AtanP5 : Rat := ((34924178112146632129363668783252118573301674567600492302980155832471564463791329055811082188860496103515625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G004082P02AtanP6 : Rat := ((71080656997431812124553374215378555332233472121872310981616354320674668947709495242828018445841110939212791619607919570556640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G004082P02AtanH6_exact : hsum (-q11EdgeS001G004082P02AtanDown ^ 2) 6 0 = q11EdgeS001G004082P02AtanH6 := by
  have hBridge1 : q11EdgeS001G004082P02AtanDown = N3.frac (45114133405) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45114133405 : Int) * (45114133405 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2035285032884136894025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G004082P02AtanDown * q11EdgeS001G004082P02AtanDown) = N3.frac (2035285032884136894025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P02AtanDown ^ 2) = (q11EdgeS001G004082P02AtanDown * q11EdgeS001G004082P02AtanDown) := pow_two q11EdgeS001G004082P02AtanDown
  have hBridge8 : (q11EdgeS001G004082P02AtanDown ^ 2) = N3.frac (2035285032884136894025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082P02AtanDown ^ 2)) = N3.frac (-2035285032884136894025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2035285032884136894025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G004082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G004082P02AtanH5_exact : hsum (-q11EdgeS001G004082P02AtanDown ^ 2) 5 1 = q11EdgeS001G004082P02AtanH5 := by
  have hBridge1 : q11EdgeS001G004082P02AtanDown = N3.frac (45114133405) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45114133405 : Int) * (45114133405 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2035285032884136894025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G004082P02AtanDown * q11EdgeS001G004082P02AtanDown) = N3.frac (2035285032884136894025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P02AtanDown ^ 2) = (q11EdgeS001G004082P02AtanDown * q11EdgeS001G004082P02AtanDown) := pow_two q11EdgeS001G004082P02AtanDown
  have hBridge8 : (q11EdgeS001G004082P02AtanDown ^ 2) = N3.frac (2035285032884136894025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082P02AtanDown ^ 2)) = N3.frac (-2035285032884136894025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2035285032884136894025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2035285032884136894025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G004082P02AtanDown ^ 2)) * q11EdgeS001G004082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G004082P02AtanDown ^ 2)) * q11EdgeS001G004082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G004082P02AtanDown ^ 2)) * q11EdgeS001G004082P02AtanH6)) = q11EdgeS001G004082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082P02AtanDown ^ 2) 5 0 q11EdgeS001G004082P02AtanH6 q11EdgeS001G004082P02AtanH5 q11EdgeS001G004082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3939410871e49973 : q11EdgeS001G004082P02AtanH4 = N3.frac (1207260586405905789974701) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G004082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P02AtanH4_exact : hsum (-q11EdgeS001G004082P02AtanDown ^ 2) 4 2 = q11EdgeS001G004082P02AtanH4 := by
  have hBridge1 : q11EdgeS001G004082P02AtanDown = N3.frac (45114133405) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45114133405 : Int) * (45114133405 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2035285032884136894025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G004082P02AtanDown * q11EdgeS001G004082P02AtanDown) = N3.frac (2035285032884136894025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P02AtanDown ^ 2) = (q11EdgeS001G004082P02AtanDown * q11EdgeS001G004082P02AtanDown) := pow_two q11EdgeS001G004082P02AtanDown
  have hBridge8 : (q11EdgeS001G004082P02AtanDown ^ 2) = N3.frac (2035285032884136894025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082P02AtanDown ^ 2)) = N3.frac (-2035285032884136894025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2035285032884136894025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082P02AtanH4 = N3.frac (1207260586405905789974701) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3939410871e49973
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-2035285032884136894025 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-185025912080376081275 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G004082P02AtanDown ^ 2)) * q11EdgeS001G004082P02AtanH5) = N3.frac (-185025912080376081275) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-185025912080376081275 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1207260586405905789974701 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G004082P02AtanDown ^ 2)) * q11EdgeS001G004082P02AtanH5)) = N3.frac (1207260586405905789974701) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1207260586405905789974701 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1207260586405905789974701 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G004082P02AtanDown ^ 2)) * q11EdgeS001G004082P02AtanH5)) = q11EdgeS001G004082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082P02AtanDown ^ 2) 4 1 q11EdgeS001G004082P02AtanH5 q11EdgeS001G004082P02AtanH4 q11EdgeS001G004082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_22176a8c65a3ad45 : q11EdgeS001G004082P02AtanH3 = N3.frac (13136314900162006199341993958437264180025116456109) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G004082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P02AtanH3_exact : hsum (-q11EdgeS001G004082P02AtanDown ^ 2) 3 3 = q11EdgeS001G004082P02AtanH3 := by
  have hBridge1 : q11EdgeS001G004082P02AtanDown = N3.frac (45114133405) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45114133405 : Int) * (45114133405 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2035285032884136894025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G004082P02AtanDown * q11EdgeS001G004082P02AtanDown) = N3.frac (2035285032884136894025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P02AtanDown ^ 2) = (q11EdgeS001G004082P02AtanDown * q11EdgeS001G004082P02AtanDown) := pow_two q11EdgeS001G004082P02AtanDown
  have hBridge8 : (q11EdgeS001G004082P02AtanDown ^ 2) = N3.frac (2035285032884136894025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082P02AtanDown ^ 2)) = N3.frac (-2035285032884136894025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2035285032884136894025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082P02AtanH3 = N3.frac (13136314900162006199341993958437264180025116456109) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_22176a8c65a3ad45
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082P02AtanH4 = N3.frac (1207260586405905789974701) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3939410871e49973
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-2035285032884136894025 : Int) * (1207260586405905789974701 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-2457119402302866355881362287040428125468061525 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G004082P02AtanDown ^ 2)) * q11EdgeS001G004082P02AtanH4) = N3.frac (-2457119402302866355881362287040428125468061525) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-2457119402302866355881362287040428125468061525 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13136314900162006199341993958437264180025116456109 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G004082P02AtanDown ^ 2)) * q11EdgeS001G004082P02AtanH4)) = N3.frac (13136314900162006199341993958437264180025116456109) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13136314900162006199341993958437264180025116456109 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13136314900162006199341993958437264180025116456109 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G004082P02AtanDown ^ 2)) * q11EdgeS001G004082P02AtanH4)) = q11EdgeS001G004082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082P02AtanDown ^ 2) 3 2 q11EdgeS001G004082P02AtanH4 q11EdgeS001G004082P02AtanH3 q11EdgeS001G004082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4b3d28d720cf4ad6 : q11EdgeS001G004082P02AtanH2 = N3.frac (111177684355520449732510864883388662399962495950153387723808785048950802263) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G004082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P02AtanH2_exact : hsum (-q11EdgeS001G004082P02AtanDown ^ 2) 2 4 = q11EdgeS001G004082P02AtanH2 := by
  have hBridge1 : q11EdgeS001G004082P02AtanDown = N3.frac (45114133405) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45114133405 : Int) * (45114133405 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2035285032884136894025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G004082P02AtanDown * q11EdgeS001G004082P02AtanDown) = N3.frac (2035285032884136894025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P02AtanDown ^ 2) = (q11EdgeS001G004082P02AtanDown * q11EdgeS001G004082P02AtanDown) := pow_two q11EdgeS001G004082P02AtanDown
  have hBridge8 : (q11EdgeS001G004082P02AtanDown ^ 2) = N3.frac (2035285032884136894025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082P02AtanDown ^ 2)) = N3.frac (-2035285032884136894025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2035285032884136894025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082P02AtanH2 = N3.frac (111177684355520449732510864883388662399962495950153387723808785048950802263) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4b3d28d720cf4ad6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082P02AtanH3 = N3.frac (13136314900162006199341993958437264180025116456109) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_22176a8c65a3ad45
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-2035285032884136894025 : Int) * (13136314900162006199341993958437264180025116456109 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-26736145103552606247375532683040819433797910602121327570481126496848725 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G004082P02AtanDown ^ 2)) * q11EdgeS001G004082P02AtanH3) = N3.frac (-26736145103552606247375532683040819433797910602121327570481126496848725) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-26736145103552606247375532683040819433797910602121327570481126496848725 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (111177684355520449732510864883388662399962495950153387723808785048950802263 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G004082P02AtanDown ^ 2)) * q11EdgeS001G004082P02AtanH3)) = N3.frac (111177684355520449732510864883388662399962495950153387723808785048950802263) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (111177684355520449732510864883388662399962495950153387723808785048950802263 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (111177684355520449732510864883388662399962495950153387723808785048950802263 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G004082P02AtanDown ^ 2)) * q11EdgeS001G004082P02AtanH3)) = q11EdgeS001G004082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082P02AtanDown ^ 2) 2 3 q11EdgeS001G004082P02AtanH3 q11EdgeS001G004082P02AtanH2 q11EdgeS001G004082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_11cf43d9b84a6685 : q11EdgeS001G004082P02AtanH1 = N3.frac (44810472098947210204207161939287912673024052857257726178571030598729675277612158781019435673432381) (((63 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G004082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P02AtanH1_exact : hsum (-q11EdgeS001G004082P02AtanDown ^ 2) 1 5 = q11EdgeS001G004082P02AtanH1 := by
  have hBridge1 : q11EdgeS001G004082P02AtanDown = N3.frac (45114133405) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45114133405 : Int) * (45114133405 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2035285032884136894025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G004082P02AtanDown * q11EdgeS001G004082P02AtanDown) = N3.frac (2035285032884136894025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P02AtanDown ^ 2) = (q11EdgeS001G004082P02AtanDown * q11EdgeS001G004082P02AtanDown) := pow_two q11EdgeS001G004082P02AtanDown
  have hBridge8 : (q11EdgeS001G004082P02AtanDown ^ 2) = N3.frac (2035285032884136894025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082P02AtanDown ^ 2)) = N3.frac (-2035285032884136894025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2035285032884136894025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082P02AtanH1 = N3.frac (44810472098947210204207161939287912673024052857257726178571030598729675277612158781019435673432381) (((63 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_11cf43d9b84a6685
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082P02AtanH2 = N3.frac (111177684355520449732510864883388662399962495950153387723808785048950802263) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4b3d28d720cf4ad6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-2035285032884136894025 : Int) * (111177684355520449732510864883388662399962495950153387723808785048950802263 : Int) * (((63 * 2 ^ 320 : Nat) : Int) : Int) = (-45255655391901526088293890272681733632742112231981990316843165536938963781292769462768152235715 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G004082P02AtanDown ^ 2)) * q11EdgeS001G004082P02AtanH2) = N3.frac (-45255655391901526088293890272681733632742112231981990316843165536938963781292769462768152235715) (((63 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 320 : Nat) : Int) + (-45255655391901526088293890272681733632742112231981990316843165536938963781292769462768152235715 : Int) * 3) * (((63 * 2 ^ 320 : Nat) : Int) : Int) = (44810472098947210204207161939287912673024052857257726178571030598729675277612158781019435673432381 : Int) * 3 * ((63 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G004082P02AtanDown ^ 2)) * q11EdgeS001G004082P02AtanH2)) = N3.frac (44810472098947210204207161939287912673024052857257726178571030598729675277612158781019435673432381) (((63 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (44810472098947210204207161939287912673024052857257726178571030598729675277612158781019435673432381 : Int) * ((63 * 2 ^ 320 : Nat) : Int) = (44810472098947210204207161939287912673024052857257726178571030598729675277612158781019435673432381 : Int) * ((63 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G004082P02AtanDown ^ 2)) * q11EdgeS001G004082P02AtanH2)) = q11EdgeS001G004082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082P02AtanDown ^ 2) 1 4 q11EdgeS001G004082P02AtanH2 q11EdgeS001G004082P02AtanH1 q11EdgeS001G004082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c7c46745f9b1cfc5 : q11EdgeS001G004082P02AtanH0 = N3.frac (162590540236295781676814770227165128795224873772553774904176606011631935957247846698988896189838233961369011852734891659163) (((63 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G004082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P02AtanH0_exact : hsum (-q11EdgeS001G004082P02AtanDown ^ 2) 0 6 = q11EdgeS001G004082P02AtanH0 := by
  have hBridge1 : q11EdgeS001G004082P02AtanDown = N3.frac (45114133405) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45114133405 : Int) * (45114133405 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2035285032884136894025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G004082P02AtanDown * q11EdgeS001G004082P02AtanDown) = N3.frac (2035285032884136894025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P02AtanDown ^ 2) = (q11EdgeS001G004082P02AtanDown * q11EdgeS001G004082P02AtanDown) := pow_two q11EdgeS001G004082P02AtanDown
  have hBridge8 : (q11EdgeS001G004082P02AtanDown ^ 2) = N3.frac (2035285032884136894025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082P02AtanDown ^ 2)) = N3.frac (-2035285032884136894025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2035285032884136894025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082P02AtanH0 = N3.frac (162590540236295781676814770227165128795224873772553774904176606011631935957247846698988896189838233961369011852734891659163) (((63 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c7c46745f9b1cfc5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082P02AtanH1 = N3.frac (44810472098947210204207161939287912673024052857257726178571030598729675277612158781019435673432381) (((63 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_11cf43d9b84a6685
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-2035285032884136894025 : Int) * (44810472098947210204207161939287912673024052857257726178571030598729675277612158781019435673432381 : Int) * (((63 * 2 ^ 400 : Nat) : Int) : Int) = (-91202083179459471508137609024619287546591175687306404154933450428864229813148562678761066810449419092887981548200423525 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G004082P02AtanDown ^ 2)) * q11EdgeS001G004082P02AtanH1) = N3.frac (-91202083179459471508137609024619287546591175687306404154933450428864229813148562678761066810449419092887981548200423525) (((63 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 400 : Nat) : Int) + (-91202083179459471508137609024619287546591175687306404154933450428864229813148562678761066810449419092887981548200423525 : Int) * 1) * (((63 * 2 ^ 400 : Nat) : Int) : Int) = (162590540236295781676814770227165128795224873772553774904176606011631935957247846698988896189838233961369011852734891659163 : Int) * 1 * ((63 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G004082P02AtanDown ^ 2)) * q11EdgeS001G004082P02AtanH1)) = N3.frac (162590540236295781676814770227165128795224873772553774904176606011631935957247846698988896189838233961369011852734891659163) (((63 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (162590540236295781676814770227165128795224873772553774904176606011631935957247846698988896189838233961369011852734891659163 : Int) * ((63 * 2 ^ 400 : Nat) : Int) = (162590540236295781676814770227165128795224873772553774904176606011631935957247846698988896189838233961369011852734891659163 : Int) * ((63 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G004082P02AtanDown ^ 2)) * q11EdgeS001G004082P02AtanH1)) = q11EdgeS001G004082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082P02AtanDown ^ 2) 0 5 q11EdgeS001G004082P02AtanH1 q11EdgeS001G004082P02AtanH0 q11EdgeS001G004082P02AtanH1_exact hBridge33
theorem q11EdgeS001G004082P02AtanP0_exact : (q11EdgeS001G004082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G004082P02AtanP0 := by
  have hBridge1 : q11EdgeS001G004082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G004082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9304770fca898446 : q11EdgeS001G004082P02AtanP1 = N3.frac (2035285032884136894025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G004082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P02AtanP1_exact : (q11EdgeS001G004082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G004082P02AtanP1 := by
  have hBridge1 : q11EdgeS001G004082P02AtanP1 = N3.frac (2035285032884136894025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9304770fca898446
  have hBridge2 : q11EdgeS001G004082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G004082P02AtanDown = N3.frac (45114133405) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45114133405 : Int) * (45114133405 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2035285032884136894025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G004082P02AtanDown * q11EdgeS001G004082P02AtanDown) = N3.frac (2035285032884136894025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P02AtanDown ^ 2) = (q11EdgeS001G004082P02AtanDown * q11EdgeS001G004082P02AtanDown) := pow_two q11EdgeS001G004082P02AtanDown
  have hBridge10 : (q11EdgeS001G004082P02AtanDown ^ 2) = N3.frac (2035285032884136894025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2035285032884136894025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2035285032884136894025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082P02AtanP0 * (q11EdgeS001G004082P02AtanDown ^ 2)) = N3.frac (2035285032884136894025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2035285032884136894025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2035285032884136894025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082P02AtanP0 * (q11EdgeS001G004082P02AtanDown ^ 2)) = q11EdgeS001G004082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P02AtanDown ^ 2) 0 q11EdgeS001G004082P02AtanP0 q11EdgeS001G004082P02AtanP1 q11EdgeS001G004082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4a0aa3d57b4dafac : q11EdgeS001G004082P02AtanP2 = N3.frac (4142385165082182198077803514976174080700625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G004082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P02AtanP2_exact : (q11EdgeS001G004082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G004082P02AtanP2 := by
  have hBridge1 : q11EdgeS001G004082P02AtanP2 = N3.frac (4142385165082182198077803514976174080700625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4a0aa3d57b4dafac
  have hBridge2 : q11EdgeS001G004082P02AtanP1 = N3.frac (2035285032884136894025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9304770fca898446
  have hBridge3 : q11EdgeS001G004082P02AtanDown = N3.frac (45114133405) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45114133405 : Int) * (45114133405 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2035285032884136894025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G004082P02AtanDown * q11EdgeS001G004082P02AtanDown) = N3.frac (2035285032884136894025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P02AtanDown ^ 2) = (q11EdgeS001G004082P02AtanDown * q11EdgeS001G004082P02AtanDown) := pow_two q11EdgeS001G004082P02AtanDown
  have hBridge10 : (q11EdgeS001G004082P02AtanDown ^ 2) = N3.frac (2035285032884136894025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2035285032884136894025 : Int) * (2035285032884136894025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (4142385165082182198077803514976174080700625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082P02AtanP1 * (q11EdgeS001G004082P02AtanDown ^ 2)) = N3.frac (4142385165082182198077803514976174080700625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4142385165082182198077803514976174080700625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (4142385165082182198077803514976174080700625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082P02AtanP1 * (q11EdgeS001G004082P02AtanDown ^ 2)) = q11EdgeS001G004082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P02AtanDown ^ 2) 1 q11EdgeS001G004082P02AtanP1 q11EdgeS001G004082P02AtanP2 q11EdgeS001G004082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5fe74814f666c9ff : q11EdgeS001G004082P02AtanP3 = N3.frac (8430934526933050031355610117945651468101604259133360283376265625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G004082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P02AtanP3_exact : (q11EdgeS001G004082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G004082P02AtanP3 := by
  have hBridge1 : q11EdgeS001G004082P02AtanP3 = N3.frac (8430934526933050031355610117945651468101604259133360283376265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5fe74814f666c9ff
  have hBridge2 : q11EdgeS001G004082P02AtanP2 = N3.frac (4142385165082182198077803514976174080700625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4a0aa3d57b4dafac
  have hBridge3 : q11EdgeS001G004082P02AtanDown = N3.frac (45114133405) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45114133405 : Int) * (45114133405 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2035285032884136894025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G004082P02AtanDown * q11EdgeS001G004082P02AtanDown) = N3.frac (2035285032884136894025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P02AtanDown ^ 2) = (q11EdgeS001G004082P02AtanDown * q11EdgeS001G004082P02AtanDown) := pow_two q11EdgeS001G004082P02AtanDown
  have hBridge10 : (q11EdgeS001G004082P02AtanDown ^ 2) = N3.frac (2035285032884136894025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4142385165082182198077803514976174080700625 : Int) * (2035285032884136894025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (8430934526933050031355610117945651468101604259133360283376265625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082P02AtanP2 * (q11EdgeS001G004082P02AtanDown ^ 2)) = N3.frac (8430934526933050031355610117945651468101604259133360283376265625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8430934526933050031355610117945651468101604259133360283376265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (8430934526933050031355610117945651468101604259133360283376265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082P02AtanP2 * (q11EdgeS001G004082P02AtanDown ^ 2)) = q11EdgeS001G004082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P02AtanDown ^ 2) 2 q11EdgeS001G004082P02AtanP2 q11EdgeS001G004082P02AtanP3 q11EdgeS001G004082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_539e42ba6525159e : q11EdgeS001G004082P02AtanP4 = N3.frac (17159354855892937861295923506125217012455352806564111229408872249824210330090875390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G004082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P02AtanP4_exact : (q11EdgeS001G004082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G004082P02AtanP4 := by
  have hBridge1 : q11EdgeS001G004082P02AtanP4 = N3.frac (17159354855892937861295923506125217012455352806564111229408872249824210330090875390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_539e42ba6525159e
  have hBridge2 : q11EdgeS001G004082P02AtanP3 = N3.frac (8430934526933050031355610117945651468101604259133360283376265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5fe74814f666c9ff
  have hBridge3 : q11EdgeS001G004082P02AtanDown = N3.frac (45114133405) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45114133405 : Int) * (45114133405 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2035285032884136894025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G004082P02AtanDown * q11EdgeS001G004082P02AtanDown) = N3.frac (2035285032884136894025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P02AtanDown ^ 2) = (q11EdgeS001G004082P02AtanDown * q11EdgeS001G004082P02AtanDown) := pow_two q11EdgeS001G004082P02AtanDown
  have hBridge10 : (q11EdgeS001G004082P02AtanDown ^ 2) = N3.frac (2035285032884136894025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8430934526933050031355610117945651468101604259133360283376265625 : Int) * (2035285032884136894025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (17159354855892937861295923506125217012455352806564111229408872249824210330090875390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082P02AtanP3 * (q11EdgeS001G004082P02AtanDown ^ 2)) = N3.frac (17159354855892937861295923506125217012455352806564111229408872249824210330090875390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17159354855892937861295923506125217012455352806564111229408872249824210330090875390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (17159354855892937861295923506125217012455352806564111229408872249824210330090875390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082P02AtanP3 * (q11EdgeS001G004082P02AtanDown ^ 2)) = q11EdgeS001G004082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P02AtanDown ^ 2) 3 q11EdgeS001G004082P02AtanP3 q11EdgeS001G004082P02AtanP4 q11EdgeS001G004082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2ad272a1f6a2461d : q11EdgeS001G004082P02AtanP5 = N3.frac (34924178112146632129363668783252118573301674567600492302980155832471564463791329055811082188860496103515625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G004082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P02AtanP5_exact : (q11EdgeS001G004082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G004082P02AtanP5 := by
  have hBridge1 : q11EdgeS001G004082P02AtanP5 = N3.frac (34924178112146632129363668783252118573301674567600492302980155832471564463791329055811082188860496103515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2ad272a1f6a2461d
  have hBridge2 : q11EdgeS001G004082P02AtanP4 = N3.frac (17159354855892937861295923506125217012455352806564111229408872249824210330090875390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_539e42ba6525159e
  have hBridge3 : q11EdgeS001G004082P02AtanDown = N3.frac (45114133405) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45114133405 : Int) * (45114133405 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2035285032884136894025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G004082P02AtanDown * q11EdgeS001G004082P02AtanDown) = N3.frac (2035285032884136894025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P02AtanDown ^ 2) = (q11EdgeS001G004082P02AtanDown * q11EdgeS001G004082P02AtanDown) := pow_two q11EdgeS001G004082P02AtanDown
  have hBridge10 : (q11EdgeS001G004082P02AtanDown ^ 2) = N3.frac (2035285032884136894025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17159354855892937861295923506125217012455352806564111229408872249824210330090875390625 : Int) * (2035285032884136894025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (34924178112146632129363668783252118573301674567600492302980155832471564463791329055811082188860496103515625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082P02AtanP4 * (q11EdgeS001G004082P02AtanDown ^ 2)) = N3.frac (34924178112146632129363668783252118573301674567600492302980155832471564463791329055811082188860496103515625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (34924178112146632129363668783252118573301674567600492302980155832471564463791329055811082188860496103515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (34924178112146632129363668783252118573301674567600492302980155832471564463791329055811082188860496103515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082P02AtanP4 * (q11EdgeS001G004082P02AtanDown ^ 2)) = q11EdgeS001G004082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P02AtanDown ^ 2) 4 q11EdgeS001G004082P02AtanP4 q11EdgeS001G004082P02AtanP5 q11EdgeS001G004082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5f1623d55c1f69e9 : q11EdgeS001G004082P02AtanP6 = N3.frac (71080656997431812124553374215378555332233472121872310981616354320674668947709495242828018445841110939212791619607919570556640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G004082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P02AtanP6_exact : (q11EdgeS001G004082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G004082P02AtanP6 := by
  have hBridge1 : q11EdgeS001G004082P02AtanP6 = N3.frac (71080656997431812124553374215378555332233472121872310981616354320674668947709495242828018445841110939212791619607919570556640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5f1623d55c1f69e9
  have hBridge2 : q11EdgeS001G004082P02AtanP5 = N3.frac (34924178112146632129363668783252118573301674567600492302980155832471564463791329055811082188860496103515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2ad272a1f6a2461d
  have hBridge3 : q11EdgeS001G004082P02AtanDown = N3.frac (45114133405) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45114133405 : Int) * (45114133405 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2035285032884136894025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G004082P02AtanDown * q11EdgeS001G004082P02AtanDown) = N3.frac (2035285032884136894025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P02AtanDown ^ 2) = (q11EdgeS001G004082P02AtanDown * q11EdgeS001G004082P02AtanDown) := pow_two q11EdgeS001G004082P02AtanDown
  have hBridge10 : (q11EdgeS001G004082P02AtanDown ^ 2) = N3.frac (2035285032884136894025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (34924178112146632129363668783252118573301674567600492302980155832471564463791329055811082188860496103515625 : Int) * (2035285032884136894025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (71080656997431812124553374215378555332233472121872310981616354320674668947709495242828018445841110939212791619607919570556640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082P02AtanP5 * (q11EdgeS001G004082P02AtanDown ^ 2)) = N3.frac (71080656997431812124553374215378555332233472121872310981616354320674668947709495242828018445841110939212791619607919570556640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (71080656997431812124553374215378555332233472121872310981616354320674668947709495242828018445841110939212791619607919570556640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (71080656997431812124553374215378555332233472121872310981616354320674668947709495242828018445841110939212791619607919570556640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082P02AtanP5 * (q11EdgeS001G004082P02AtanDown ^ 2)) = q11EdgeS001G004082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P02AtanDown ^ 2) 5 q11EdgeS001G004082P02AtanP5 q11EdgeS001G004082P02AtanP6 q11EdgeS001G004082P02AtanP5_exact hBridge19
def q11EdgeS001G004082P02AtanSeries : QI := ⟨((115279185400193960903468581925536368016318422557008645108042448449123838536690127958659254843422137295829735617454096010644219284351178925336508137511355602445 : Rat) / (819 * 2 ^ 520)), ((115279185402750673370226902092483270984346698211246640814038984518651965942659433043188453614708987328078403340156051706709042886494220677293772246553672100339 : Rat) / (819 * 2 ^ 520))⟩
def q11EdgeS001G004082P02AtanShifted : QI := ⟨((115279185400193960903468581925536368016318422557008645108042448449123838536690127958659254843422137295829735617454096010644219284351178925336508137511355602445 : Rat) / (819 * 2 ^ 520)), ((115279185402750673370226902092483270984346698211246640814038984518651965942659433043188453614708987328078403340156051706709042886494220677293772246553672100339 : Rat) / (819 * 2 ^ 520))⟩
def q11EdgeS001G004082P02AtanPositive : QI := ⟨((410121992502161638525305446111920617917829515320858128250928789071524886952864054564531241249335161541471696699778236422753780953739960894991848641312390190789211328559437437 : Rat) / (78105926513671875 * 2 ^ 520)), ((410121992502405465628044207382068354120017408000106666107827640928383287796646905689982481640045377186209856698381702828372528455086272350602912730083422173792851057384630659 : Rat) / (78105926513671875 * 2 ^ 520))⟩
def q11EdgeS001G004082P02AtanValue : QI := ⟨((210252498063 : Rat) / 137438953472), ((841009992253 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_d322baef15364bc7 : q11EdgeS001G004082P02AtanSeries.lo = N3.frac (115279185400193960903468581925536368016318422557008645108042448449123838536690127958659254843422137295829735617454096010644219284351178925336508137511355602445) (((819 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G004082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d4b0059d6bc6502c : q11EdgeS001G004082P02AtanSeries.hi = N3.frac (115279185402750673370226902092483270984346698211246640814038984518651965942659433043188453614708987328078403340156051706709042886494220677293772246553672100339) (((819 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G004082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P02AtanSeries_exact : atser q11EdgeS001G004082P02AtanRatio = q11EdgeS001G004082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G004082P02AtanRatio q11EdgeS001G004082P02AtanDown q11EdgeS001G004082P02AtanUp q11EdgeS001G004082P02AtanH0 q11EdgeS001G004082P02AtanP6 q11EdgeS001G004082P02AtanSeries
    q11EdgeS001G004082P02AtanDown_exact q11EdgeS001G004082P02AtanUp_exact q11EdgeS001G004082P02AtanH0_exact q11EdgeS001G004082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082P02AtanDown = N3.frac (45114133405) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G004082P02AtanUp = N3.frac (22557066703) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G004082P02AtanH0 = N3.frac (162590540236295781676814770227165128795224873772553774904176606011631935957247846698988896189838233961369011852734891659163) (((63 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c7c46745f9b1cfc5
  have hBridge7 : q11EdgeS001G004082P02AtanP6 = N3.frac (71080656997431812124553374215378555332233472121872310981616354320674668947709495242828018445841110939212791619607919570556640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5f1623d55c1f69e9
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (45114133405 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45114133405 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G004082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt14 : (((63 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt15 : (45114133405 : Int) * (162590540236295781676814770227165128795224873772553774904176606011631935957247846698988896189838233961369011852734891659163 : Int) * (((63 * 2 ^ 440 : Nat) : Int) : Int) = (7335131322611268117606576139502749775431781882349276628563364495288888140533695732627173941322058292302803217157308116409701372640015 : Int) * 1099511627776 * ((63 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G004082P02AtanDown * q11EdgeS001G004082P02AtanH0) = N3.frac (7335131322611268117606576139502749775431781882349276628563364495288888140533695732627173941322058292302803217157308116409701372640015) (((63 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (45114133405 : Int) * (71080656997431812124553374215378555332233472121872310981616354320674668947709495242828018445841110939212791619607919570556640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3206742242297185514577997400395475347834554957912495856000286711352665164511177137570156093637476646345050726809457697300602595264892578125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G004082P02AtanDown * q11EdgeS001G004082P02AtanP6) = N3.frac (3206742242297185514577997400395475347834554957912495856000286711352665164511177137570156093637476646345050726809457697300602595264892578125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3206742242297185514577997400395475347834554957912495856000286711352665164511177137570156093637476646345050726809457697300602595264892578125 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3206742242297185514577997400395475347834554957912495856000286711352665164511177137570156093637476646345050726809457697300602595264892578125 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G004082P02AtanDown * q11EdgeS001G004082P02AtanP6) / (13 : Rat)) = N3.frac (3206742242297185514577997400395475347834554957912495856000286711352665164511177137570156093637476646345050726809457697300602595264892578125) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((63 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt32 : ((7335131322611268117606576139502749775431781882349276628563364495288888140533695732627173941322058292302803217157308116409701372640015 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3206742242297185514577997400395475347834554957912495856000286711352665164511177137570156093637476646345050726809457697300602595264892578125 : Int) * ((63 * 2 ^ 440 : Nat) : Int)) * (((819 * 2 ^ 520 : Nat) : Int) : Int) = (115279185400193960903468581925536368016318422557008645108042448449123838536690127958659254843422137295829735617454096010644219284351178925336508137511355602445 : Int) * ((63 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G004082P02AtanDown * q11EdgeS001G004082P02AtanH0) - ((q11EdgeS001G004082P02AtanDown * q11EdgeS001G004082P02AtanP6) / (13 : Rat))) = N3.frac (115279185400193960903468581925536368016318422557008645108042448449123838536690127958659254843422137295829735617454096010644219284351178925336508137511355602445) (((819 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((63 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt37 : ((7335131322611268117606576139502749775431781882349276628563364495288888140533695732627173941322058292302803217157308116409701372640015 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3206742242297185514577997400395475347834554957912495856000286711352665164511177137570156093637476646345050726809457697300602595264892578125 : Int) * ((63 * 2 ^ 440 : Nat) : Int)) * (((819 * 2 ^ 520 : Nat) : Int) : Int) = (115279185400193961307518104454981742853146095006838538935196373146098316392726253589095065571830456629669403415776153450120610862342848785212435140887820446195 : Int) * ((63 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G004082P02AtanDown * q11EdgeS001G004082P02AtanH0) + ((q11EdgeS001G004082P02AtanDown * q11EdgeS001G004082P02AtanP6) / (13 : Rat))) = N3.frac (115279185400193961307518104454981742853146095006838538935196373146098316392726253589095065571830456629669403415776153450120610862342848785212435140887820446195) (((819 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((22557066703 : Int) * 1099511627776 - (45114133405 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G004082P02AtanUp - q11EdgeS001G004082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt47 : ((115279185400193961307518104454981742853146095006838538935196373146098316392726253589095065571830456629669403415776153450120610862342848785212435140887820446195 : Int) * 1099511627776 + (1 : Int) * ((819 * 2 ^ 520 : Nat) : Int)) * (((819 * 2 ^ 520 : Nat) : Int) : Int) = (115279185402750673370226902092483270984346698211246640814038984518651965942659433043188453614708987328078403340156051706709042886494220677293772246553672100339 : Int) * ((819 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G004082P02AtanDown * q11EdgeS001G004082P02AtanH0) + ((q11EdgeS001G004082P02AtanDown * q11EdgeS001G004082P02AtanP6) / (13 : Rat))) + (q11EdgeS001G004082P02AtanUp - q11EdgeS001G004082P02AtanDown)) = N3.frac (115279185402750673370226902092483270984346698211246640814038984518651965942659433043188453614708987328078403340156051706709042886494220677293772246553672100339) (((819 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G004082P02AtanSeries.lo = N3.frac (115279185400193960903468581925536368016318422557008645108042448449123838536690127958659254843422137295829735617454096010644219284351178925336508137511355602445) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d322baef15364bc7
  have hBridge52 : q11EdgeS001G004082P02AtanSeries.hi = N3.frac (115279185402750673370226902092483270984346698211246640814038984518651965942659433043188453614708987328078403340156051706709042886494220677293772246553672100339) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d4b0059d6bc6502c
  have hInt53 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt54 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt55 : (115279185400193960903468581925536368016318422557008645108042448449123838536690127958659254843422137295829735617454096010644219284351178925336508137511355602445 : Int) * ((819 * 2 ^ 520 : Nat) : Int) = (115279185400193960903468581925536368016318422557008645108042448449123838536690127958659254843422137295829735617454096010644219284351178925336508137511355602445 : Int) * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G004082P02AtanDown * q11EdgeS001G004082P02AtanH0) - ((q11EdgeS001G004082P02AtanDown * q11EdgeS001G004082P02AtanP6) / (13 : Rat))) = q11EdgeS001G004082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt58 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt59 : (115279185402750673370226902092483270984346698211246640814038984518651965942659433043188453614708987328078403340156051706709042886494220677293772246553672100339 : Int) * ((819 * 2 ^ 520 : Nat) : Int) = (115279185402750673370226902092483270984346698211246640814038984518651965942659433043188453614708987328078403340156051706709042886494220677293772246553672100339 : Int) * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G004082P02AtanDown * q11EdgeS001G004082P02AtanH0) + ((q11EdgeS001G004082P02AtanDown * q11EdgeS001G004082P02AtanP6) / (13 : Rat))) + (q11EdgeS001G004082P02AtanUp - q11EdgeS001G004082P02AtanDown)) = q11EdgeS001G004082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_774bdb0478887473 : q11EdgeS001G004082P02AtanShifted.lo = N3.frac (115279185400193960903468581925536368016318422557008645108042448449123838536690127958659254843422137295829735617454096010644219284351178925336508137511355602445) (((819 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G004082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ca2c4195beb771b8 : q11EdgeS001G004082P02AtanShifted.hi = N3.frac (115279185402750673370226902092483270984346698211246640814038984518651965942659433043188453614708987328078403340156051706709042886494220677293772246553672100339) (((819 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G004082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P02AtanShifted_exact : atanS q11EdgeS001G004082P02AtanReduced = q11EdgeS001G004082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G004082P02AtanReduced q11EdgeS001G004082P02AtanRatio q11EdgeS001G004082P02AtanIndex q11EdgeS001G004082P02AtanSeries q11EdgeS001G004082P02AtanShifted
    q11EdgeS001G004082P02AtanIndex_exact q11EdgeS001G004082P02AtanRatio_exact q11EdgeS001G004082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082P02AtanSeries.lo = N3.frac (115279185400193960903468581925536368016318422557008645108042448449123838536690127958659254843422137295829735617454096010644219284351178925336508137511355602445) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d322baef15364bc7
  have hBridge5 : q11EdgeS001G004082P02AtanSeries.hi = N3.frac (115279185402750673370226902092483270984346698211246640814038984518651965942659433043188453614708987328078403340156051706709042886494220677293772246553672100339) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d4b0059d6bc6502c
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt8 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt9 : ((0 : Int) * ((819 * 2 ^ 520 : Nat) : Int) + (115279185400193960903468581925536368016318422557008645108042448449123838536690127958659254843422137295829735617454096010644219284351178925336508137511355602445 : Int) * 1) * (((819 * 2 ^ 520 : Nat) : Int) : Int) = (115279185400193960903468581925536368016318422557008645108042448449123838536690127958659254843422137295829735617454096010644219284351178925336508137511355602445 : Int) * 1 * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G004082P02AtanSeries.lo) = N3.frac (115279185400193960903468581925536368016318422557008645108042448449123838536690127958659254843422137295829735617454096010644219284351178925336508137511355602445) (((819 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt13 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt14 : ((0 : Int) * ((819 * 2 ^ 520 : Nat) : Int) + (115279185402750673370226902092483270984346698211246640814038984518651965942659433043188453614708987328078403340156051706709042886494220677293772246553672100339 : Int) * 1) * (((819 * 2 ^ 520 : Nat) : Int) : Int) = (115279185402750673370226902092483270984346698211246640814038984518651965942659433043188453614708987328078403340156051706709042886494220677293772246553672100339 : Int) * 1 * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G004082P02AtanSeries.hi) = N3.frac (115279185402750673370226902092483270984346698211246640814038984518651965942659433043188453614708987328078403340156051706709042886494220677293772246553672100339) (((819 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G004082P02AtanShifted.lo = N3.frac (115279185400193960903468581925536368016318422557008645108042448449123838536690127958659254843422137295829735617454096010644219284351178925336508137511355602445) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_774bdb0478887473
  have hBridge17 : q11EdgeS001G004082P02AtanShifted.hi = N3.frac (115279185402750673370226902092483270984346698211246640814038984518651965942659433043188453614708987328078403340156051706709042886494220677293772246553672100339) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ca2c4195beb771b8
  have hInt18 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt19 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt20 : (115279185400193960903468581925536368016318422557008645108042448449123838536690127958659254843422137295829735617454096010644219284351178925336508137511355602445 : Int) * ((819 * 2 ^ 520 : Nat) : Int) = (115279185400193960903468581925536368016318422557008645108042448449123838536690127958659254843422137295829735617454096010644219284351178925336508137511355602445 : Int) * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G004082P02AtanSeries.lo) = q11EdgeS001G004082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt23 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt24 : (115279185402750673370226902092483270984346698211246640814038984518651965942659433043188453614708987328078403340156051706709042886494220677293772246553672100339 : Int) * ((819 * 2 ^ 520 : Nat) : Int) = (115279185402750673370226902092483270984346698211246640814038984518651965942659433043188453614708987328078403340156051706709042886494220677293772246553672100339 : Int) * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G004082P02AtanSeries.hi) = q11EdgeS001G004082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G004082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_13b9ef70f33a64db : q11EdgeS001G004082P02AtanPositive.lo = N3.frac (410121992502161638525305446111920617917829515320858128250928789071524886952864054564531241249335161541471696699778236422753780953739960894991848641312390190789211328559437437) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G004082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9f250c6bff52152d : q11EdgeS001G004082P02AtanPositive.hi = N3.frac (410121992502405465628044207382068354120017408000106666107827640928383287796646905689982481640045377186209856698381702828372528455086272350602912730083422173792851057384630659) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G004082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P02AtanPositive_exact : atanP q11EdgeS001G004082P02AtanMagnitude = q11EdgeS001G004082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G004082P02AtanMagnitude q11EdgeS001G004082P02AtanReduced q11EdgeS001G004082P02AtanShifted q11EdgeS001G004082P02AtanPositive
    q11EdgeS001G004082P02AtanReduced_exact q11EdgeS001G004082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082P02AtanMagnitude = N3.frac (595513116818092627861) (24434537587500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24434537587500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24434537587499999999 rfl
  have hInt7 : (1 : Int) * 24434537587500000000 < (595513116818092627861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 571078579230592627860 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G004082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G004082P02AtanShifted.lo = N3.frac (115279185400193960903468581925536368016318422557008645108042448449123838536690127958659254843422137295829735617454096010644219284351178925336508137511355602445) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_774bdb0478887473
  have hBridge24 : q11EdgeS001G004082P02AtanShifted.hi = N3.frac (115279185402750673370226902092483270984346698211246640814038984518651965942659433043188453614708987328078403340156051706709042886494220677293772246553672100339) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ca2c4195beb771b8
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt32 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((819 * 2 ^ 520 : Nat) : Int) - (115279185402750673370226902092483270984346698211246640814038984518651965942659433043188453614708987328078403340156051706709042886494220677293772246553672100339 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (410121992502161638525305446111920617917829515320858128250928789071524886952864054564531241249335161541471696699778236422753780953739960894991848641312390190789211328559437437 : Int) * 100000000000000000000 * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G004082P02AtanShifted.hi) = N3.frac (410121992502161638525305446111920617917829515320858128250928789071524886952864054564531241249335161541471696699778236422753780953739960894991848641312390190789211328559437437) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt42 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((819 * 2 ^ 520 : Nat) : Int) - (115279185400193960903468581925536368016318422557008645108042448449123838536690127958659254843422137295829735617454096010644219284351178925336508137511355602445 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (410121992502405465628044207382068354120017408000106666107827640928383287796646905689982481640045377186209856698381702828372528455086272350602912730083422173792851057384630659 : Int) * 200000000000000000000 * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G004082P02AtanShifted.lo) = N3.frac (410121992502405465628044207382068354120017408000106666107827640928383287796646905689982481640045377186209856698381702828372528455086272350602912730083422173792851057384630659) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G004082P02AtanPositive.lo = N3.frac (410121992502161638525305446111920617917829515320858128250928789071524886952864054564531241249335161541471696699778236422753780953739960894991848641312390190789211328559437437) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_13b9ef70f33a64db
  have hBridge46 : q11EdgeS001G004082P02AtanPositive.hi = N3.frac (410121992502405465628044207382068354120017408000106666107827640928383287796646905689982481640045377186209856698381702828372528455086272350602912730083422173792851057384630659) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9f250c6bff52152d
  have hInt47 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (410121992502161638525305446111920617917829515320858128250928789071524886952864054564531241249335161541471696699778236422753780953739960894991848641312390190789211328559437437 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (410121992502161638525305446111920617917829515320858128250928789071524886952864054564531241249335161541471696699778236422753780953739960894991848641312390190789211328559437437 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G004082P02AtanShifted.hi) = q11EdgeS001G004082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (410121992502405465628044207382068354120017408000106666107827640928383287796646905689982481640045377186209856698381702828372528455086272350602912730083422173792851057384630659 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (410121992502405465628044207382068354120017408000106666107827640928383287796646905689982481640045377186209856698381702828372528455086272350602912730083422173792851057384630659 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G004082P02AtanShifted.lo) = q11EdgeS001G004082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G004082P02AtanValue_exact : atanI q11EdgeS001G004082P02AtanArgument = q11EdgeS001G004082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G004082P02AtanArgument q11EdgeS001G004082P02AtanMagnitude q11EdgeS001G004082P02AtanPositive q11EdgeS001G004082P02AtanValue
    q11EdgeS001G004082P02AtanMagnitude_exact q11EdgeS001G004082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082P02AtanArgument = N3.frac (595513116818092627861) (24434537587500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24434537587500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24434537587499999999 rfl
  have hInt7 : (0 : Int) * 24434537587500000000 ≤ (595513116818092627861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 595513116818092627861 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G004082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G004082P02AtanPositive.lo = N3.frac (410121992502161638525305446111920617917829515320858128250928789071524886952864054564531241249335161541471696699778236422753780953739960894991848641312390190789211328559437437) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_13b9ef70f33a64db
  have hBridge10 : q11EdgeS001G004082P02AtanPositive.hi = N3.frac (410121992502405465628044207382068354120017408000106666107827640928383287796646905689982481640045377186209856698381702828372528455086272350602912730083422173792851057384630659) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9f250c6bff52152d
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1682019984504 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) ≤ (410121992502161638525305446111920617917829515320858128250928789071524886952864054564531241249335161541471696699778236422753780953739960894991848641312390190789211328559437437 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 86480706686385190776241677306875276473281866196610963984059623565117729189293232009701042472995628588266022083680797143495718951318129619675243598984572363646613522703450112 rfl
  have hInt13 : (410121992502161638525305446111920617917829515320858128250928789071524886952864054564531241249335161541471696699778236422753780953739960894991848641312390190789211328559437437 : Int) * 1099511627776 < ((1682019984504 : Int)+1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 181609984100308828377838558863305094093261117374316042274621939481955628736249614035238778088495921882391597346366372672159174359789884071392362810585322036353386477296549887 rfl
  have hBridge14 : (rdn q11EdgeS001G004082P02AtanPositive.lo) = N3.frac (1682019984504) 1099511627776 := root129_rdn_cert (1682019984504 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1682019984506 : Int)-1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) < (410121992502405465628044207382068354120017408000106666107827640928383287796646905689982481640045377186209856698381702828372528455086272350602912730083422173792851057384630659 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 86480750527892563452164148805749038266492598132499114245238521806018901682917290472828654169539707485235637051634564995456485692607160928703176177103761936898041201645584383 rfl
  have hInt17 : (410121992502405465628044207382068354120017408000106666107827640928383287796646905689982481640045377186209856698381702828372528455086272350602912730083422173792851057384630659 : Int) * 1099511627776 ≤ (1682019984506 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 181609940258801455701916087364431332300050385438427892013443041241054456242625555572111166391951842985421982378412604820198407618500852762364430232466132463101958798354415616 rfl
  have hBridge18 : (rup q11EdgeS001G004082P02AtanPositive.hi) = N3.frac (1682019984506) 1099511627776 := root129_rup_cert (1682019984506 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G004082P02AtanValue.lo = N3.frac (210252498063) (137438953472) := rfl
  have hBridge20 : q11EdgeS001G004082P02AtanValue.hi = N3.frac (841009992253) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1682019984504 : Int) * 137438953472 = (210252498063 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G004082P02AtanPositive.lo) = q11EdgeS001G004082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1682019984506 : Int) * 549755813888 = (841009992253 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G004082P02AtanPositive.hi) = q11EdgeS001G004082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G004082P02 : EV := ⟨⟨((-306324477965 : Rat) / 549755813888), ((-612648955927 : Rat) / 1099511627776)⟩, ⟨((354314794085 : Rat) / 549755813888), ((708629588171 : Rat) / 1099511627776)⟩, ⟨((210252498063 : Rat) / 137438953472), ((841009992253 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G004082P02AtU_exact : edge q11EdgeS001G004082P02U q11EdgeS001G004082Y = q11EdgeS001G004082P02 := by
  refine q11Edge082_exact q11EdgeS001G004082P02U q11EdgeS001G004082Y q11EdgeS001G004082P02LogArgument q11EdgeS001G004082P02AtanArgument q11EdgeS001G004082P02LogValue q11EdgeS001G004082P02AtanValue q11EdgeS001G004082P02
    q11EdgeS001G004082P02LogArgument_exact q11EdgeS001G004082P02AtanArgument_exact q11EdgeS001G004082P02LogValue_exact q11EdgeS001G004082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082P02U = N3.frac (595513116818092627861) (312864323564914445000) := rfl
  have hBridge5 : q11EdgeS001G004082Y = N3.frac (4886907517500000) (62572864712982889) := rfl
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
  have hInt17 : 0 < (312864323564914445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 312864323564914444999 rfl
  have hInt18 : (0 : Int) * 312864323564914445000 ≤ (595513116818092627861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 595513116818092627861 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G004082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62572864712982889 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62572864712982888 rfl
  have hInt22 : (0 : Int) * 62572864712982889 ≤ (4886907517500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4886907517500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G004082P02LogValue.lo = N3.frac (354314794085) (274877906944) := rfl
  have hBridge25 : q11EdgeS001G004082P02LogValue.hi = N3.frac (708629588171) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (354314794085 : Int) * (549755813888 : Int) = (354314794085 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P02LogValue.lo) = N3.frac (354314794085) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (708629588171 : Int) * (1099511627776 : Int) = (708629588171 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P02LogValue.hi) = N3.frac (708629588171) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G004082P02AtanValue.lo = N3.frac (210252498063) (137438953472) := rfl
  have hBridge37 : q11EdgeS001G004082P02AtanValue.hi = N3.frac (841009992253) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((354314794085 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-195441019803 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P02LogValue.lo) - (1 : Rat)) = N3.frac (-195441019803) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (171998980837948118312062812160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (595513116818092627861 : Int) * (-195441019803 : Int) * (171998980837948118312062812160000 : Int) = (-116387690856991093630470010531383 : Int) * 312864323564914445000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS001G004082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P02LogValue.lo) - (1 : Rat))) = N3.frac (-116387690856991093630470010531383) (171998980837948118312062812160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62572864712982889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (268748407559293934862598144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4886907517500000 : Int) * (210252498063 : Int) * (268748407559293934862598144 : Int) = (32108891042413402768828125 : Int) * 62572864712982889 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS001G004082Y * q11EdgeS001G004082P02AtanValue.lo) = N3.frac (32108891042413402768828125) (268748407559293934862598144) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (171998980837948118312062812160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (268748407559293934862598144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (171998980837948118312062812160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-116387690856991093630470010531383 : Int) * 268748407559293934862598144 + (32108891042413402768828125 : Int) * 171998980837948118312062812160000) * (171998980837948118312062812160000 : Int) = (-95838000589846515858420010531383 : Int) * 171998980837948118312062812160000 * 268748407559293934862598144 := rfl
  have hBridge57 : ((q11EdgeS001G004082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082P02AtanValue.lo)) = N3.frac (-95838000589846515858420010531383) (171998980837948118312062812160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((708629588171 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-390882039605 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P02LogValue.hi) - (1 : Rat)) = N3.frac (-390882039605) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (68799592335179247324825124864000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (595513116818092627861 : Int) * (-390882039605 : Int) * (68799592335179247324825124864000 : Int) = (-46555076342677334828824385686981 : Int) * 312864323564914445000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G004082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P02LogValue.hi) - (1 : Rat))) = N3.frac (-46555076342677334828824385686981) (68799592335179247324825124864000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62572864712982889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1074993630237175739450392576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4886907517500000 : Int) * (841009992253 : Int) * (1074993630237175739450392576 : Int) = (128435564169806326935234375 : Int) * 62572864712982889 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G004082Y * q11EdgeS001G004082P02AtanValue.hi) = N3.frac (128435564169806326935234375) (1074993630237175739450392576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (68799592335179247324825124864000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1074993630237175739450392576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (68799592335179247324825124864000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-46555076342677334828824385686981 : Int) * 1074993630237175739450392576 + (128435564169806326935234375 : Int) * 68799592335179247324825124864000) * (68799592335179247324825124864000 : Int) = (-38335200235809729904969385686981 : Int) * 68799592335179247324825124864000 * 1074993630237175739450392576 := rfl
  have hBridge77 : ((q11EdgeS001G004082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082P02AtanValue.hi)) = N3.frac (-38335200235809729904969385686981) (68799592335179247324825124864000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (171998980837948118312062812160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-612648955930 : Int) * 171998980837948118312062812160000 ≤ (-95838000589846515858420010531383 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53600417899812059551723046305792 rfl
  have hInt80 : (-95838000589846515858420010531383 : Int) * 1099511627776 < ((-612648955930 : Int)+1) * 171998980837948118312062812160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 118398562938136058760339765854207 rfl
  have hBridge81 : (rdn ((q11EdgeS001G004082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082P02AtanValue.lo))) = N3.frac (-612648955930) 1099511627776 := root129_rdn_cert (-612648955930 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (68799592335179247324825124864000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-612648955927 : Int)-1) * 68799592335179247324825124864000 < (-38335200235809729904969385686981 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25542125055204774972597672607743 rfl
  have hInt84 : (-38335200235809729904969385686981 : Int) * 1099511627776 ≤ (-612648955927 : Int) * 68799592335179247324825124864000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43257467279974472352227452256256 rfl
  have hBridge85 : (rup ((q11EdgeS001G004082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082P02AtanValue.hi))) = N3.frac (-612648955927) 1099511627776 := root129_rup_cert (-612648955927 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G004082P02.g.lo = N3.frac (-306324477965) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-612648955930 : Int) * 549755813888 = (-306324477965 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G004082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082P02AtanValue.lo))) = q11EdgeS001G004082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G004082P02.g.hi = N3.frac (-612648955927) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-612648955927 : Int) * 1099511627776 = (-612648955927 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G004082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082P02AtanValue.hi))) = q11EdgeS001G004082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G004082P02.l.lo = N3.frac (354314794085) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (354314794085 : Int) * 549755813888 = (354314794085 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P02LogValue.lo) = q11EdgeS001G004082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G004082P02.l.hi = N3.frac (708629588171) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (708629588171 : Int) * 1099511627776 = (708629588171 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P02LogValue.hi) = q11EdgeS001G004082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G004082P02.a.lo = N3.frac (210252498063) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (210252498063 : Int) * 137438953472 = (210252498063 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS001G004082P02AtanValue.lo = q11EdgeS001G004082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G004082P02.a.hi = N3.frac (841009992253) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (841009992253 : Int) * 549755813888 = (841009992253 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G004082P02AtanValue.hi = q11EdgeS001G004082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G004082P02_exact : edge (q11EdgeS001G004082X - pinnedEdge 2) q11EdgeS001G004082Y = q11EdgeS001G004082P02 := by
  rw [q11EdgeS001G004082P02U_exact]
  exact q11EdgeS001G004082P02AtU_exact

end Li2Lean.P0.Q11Data
end
