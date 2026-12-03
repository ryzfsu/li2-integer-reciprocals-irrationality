/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G019.Coordinates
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
def q11EdgeS002G019082P05U : Rat := ((953378694725610308173 : Rat) / 628654218956681322500)
def q11EdgeS002G019082P05LogArgument : Rat := ((920907866575916279520741101450916030597929 : Rat) / 395206127012035022258125762820349006250000)
def q11EdgeS002G019082P05AtanArgument : Rat := ((953378694725610308173 : Rat) / 109439165837500000000)
theorem q11EdgeS002G019082P05U_exact : q11EdgeS002G019082X - pinnedEdge 5 = q11EdgeS002G019082P05U := by
  have hBridge1 : q11EdgeS002G019082X = N3.frac (3006902272625412930721) (1257308437913362645000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (628654218956681322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3006902272625412930721 : Int) * 32 - (28 : Int) * 1257308437913362645000) * (628654218956681322500 : Int) = (953378694725610308173 : Int) * 1257308437913362645000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G019082X - pinnedEdge 5) = N3.frac (953378694725610308173) (628654218956681322500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G019082P05U = N3.frac (953378694725610308173) (628654218956681322500) := rfl
  have hInt9 : (628654218956681322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (628654218956681322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (953378694725610308173 : Int) * 628654218956681322500 = (953378694725610308173 : Int) * 628654218956681322500 := rfl
  have hBridge12 : (q11EdgeS002G019082X - pinnedEdge 5) = q11EdgeS002G019082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G019082P05LogArgument_exact : q11EdgeS002G019082P05U ^ 2 + q11EdgeS002G019082Y ^ 2 = q11EdgeS002G019082P05LogArgument := by
  have hBridge1 : q11EdgeS002G019082P05U = N3.frac (953378694725610308173) (628654218956681322500) := rfl
  have hInt2 : (628654218956681322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (628654218956681322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (395206127012035022258125762820349006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (953378694725610308173 : Int) * (953378694725610308173 : Int) * (395206127012035022258125762820349006250000 : Int) = (908930935556708452444334851450916030597929 : Int) * 628654218956681322500 * 628654218956681322500 := rfl
  have hBridge6 : (q11EdgeS002G019082P05U * q11EdgeS002G019082P05U) = N3.frac (908930935556708452444334851450916030597929) (395206127012035022258125762820349006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P05U ^ 2) = (q11EdgeS002G019082P05U * q11EdgeS002G019082P05U) := pow_two q11EdgeS002G019082P05U
  have hBridge8 : (q11EdgeS002G019082P05U ^ 2) = N3.frac (908930935556708452444334851450916030597929) (395206127012035022258125762820349006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082Y = N3.frac (43775666335000000) (251461687582672529) := rfl
  have hInt10 : (251461687582672529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (251461687582672529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63232980321925603561300122051255841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (43775666335000000 : Int) * (43775666335000000 : Int) * (63232980321925603561300122051255841 : Int) = (1916308963073252332225000000000000 : Int) * 251461687582672529 * 251461687582672529 := rfl
  have hBridge14 : (q11EdgeS002G019082Y * q11EdgeS002G019082Y) = N3.frac (1916308963073252332225000000000000) (63232980321925603561300122051255841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G019082Y ^ 2) = (q11EdgeS002G019082Y * q11EdgeS002G019082Y) := pow_two q11EdgeS002G019082Y
  have hBridge16 : (q11EdgeS002G019082Y ^ 2) = N3.frac (1916308963073252332225000000000000) (63232980321925603561300122051255841) := hBridge15.trans hBridge14
  have hInt17 : (395206127012035022258125762820349006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63232980321925603561300122051255841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (395206127012035022258125762820349006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((908930935556708452444334851450916030597929 : Int) * 63232980321925603561300122051255841 + (1916308963073252332225000000000000 : Int) * 395206127012035022258125762820349006250000) * (395206127012035022258125762820349006250000 : Int) = (920907866575916279520741101450916030597929 : Int) * 395206127012035022258125762820349006250000 * 63232980321925603561300122051255841 := rfl
  have hBridge21 : ((q11EdgeS002G019082P05U ^ 2) + (q11EdgeS002G019082Y ^ 2)) = N3.frac (920907866575916279520741101450916030597929) (395206127012035022258125762820349006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G019082P05LogArgument = N3.frac (920907866575916279520741101450916030597929) (395206127012035022258125762820349006250000) := rfl
  have hInt23 : (395206127012035022258125762820349006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (395206127012035022258125762820349006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (920907866575916279520741101450916030597929 : Int) * 395206127012035022258125762820349006250000 = (920907866575916279520741101450916030597929 : Int) * 395206127012035022258125762820349006250000 := rfl
  have hBridge26 : ((q11EdgeS002G019082P05U ^ 2) + (q11EdgeS002G019082Y ^ 2)) = q11EdgeS002G019082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G019082P05AtanArgument_exact : q11EdgeS002G019082P05U / q11EdgeS002G019082Y = q11EdgeS002G019082P05AtanArgument := by
  have hBridge1 : q11EdgeS002G019082P05U = N3.frac (953378694725610308173) (628654218956681322500) := rfl
  have hBridge2 : q11EdgeS002G019082Y = N3.frac (43775666335000000) (251461687582672529) := rfl
  have hInt3 : (628654218956681322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251461687582672529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (109439165837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (43775666335000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (953378694725610308173 : Int) * 251461687582672529 * (109439165837500000000 : Int) = (953378694725610308173 : Int) * 628654218956681322500 * (43775666335000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G019082P05U / q11EdgeS002G019082Y) = N3.frac (953378694725610308173) (109439165837500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G019082P05AtanArgument = N3.frac (953378694725610308173) (109439165837500000000) := rfl
  have hInt10 : (109439165837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (109439165837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (953378694725610308173 : Int) * 109439165837500000000 = (953378694725610308173 : Int) * 109439165837500000000 := rfl
  have hBridge13 : (q11EdgeS002G019082P05U / q11EdgeS002G019082Y) = q11EdgeS002G019082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G019082P05LogK : Int := 1
def q11EdgeS002G019082P05LogDown : Rat := ((640519489833 : Rat) / 549755813888)
def q11EdgeS002G019082P05LogUp : Rat := ((1281038979667 : Rat) / 1099511627776)
def q11EdgeS002G019082P05LogY : Rat := ((90763675945 : Rat) / 1190275303721)
theorem q11EdgeS002G019082P05LogK_exact : logRed q11EdgeS002G019082P05LogArgument = q11EdgeS002G019082P05LogK := by
  have hBridge1 : q11EdgeS002G019082P05LogArgument = N3.frac (920907866575916279520741101450916030597929) (395206127012035022258125762820349006250000) := rfl
  have hInt2 : (395206127012035022258125762820349006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (58993976529947501885221074630296780050169 : Int) * 920907866575916279520741101450916030597929 + (-137467547575165011385499418883586492358030 : Int) * 395206127012035022258125762820349006250000 = 1 := rfl
  have hBridge4 : q11EdgeS002G019082P05LogArgument.num = (920907866575916279520741101450916030597929 : Int) ∧ q11EdgeS002G019082P05LogArgument.den = (395206127012035022258125762820349006250000 : Nat) := N3.canonical hInt2 (58993976529947501885221074630296780050169) (-137467547575165011385499418883586492358030) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 920907866575916279520741101450916030597929 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (920907866575916279520741101450916030597929 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 920907866575916279520741101450916030597929 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 395206127012035022258125762820349006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (395206127012035022258125762820349006250000 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 395206127012035022258125762820349006250000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (395206127012035022258125762820349006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (790412254024070044516251525640698012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (920907866575916279520741101450916030597929 : Int) * 1 * (790412254024070044516251525640698012500000 : Int) = (920907866575916279520741101450916030597929 : Int) * 395206127012035022258125762820349006250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G019082P05LogArgument / pow2z (1 : Int)) = N3.frac (920907866575916279520741101450916030597929) (790412254024070044516251525640698012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (790412254024070044516251525640698012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 790412254024070044516251525640698012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (920907866575916279520741101450916030597929 : Int) * 3 ≤ (4 : Int) * 790412254024070044516251525640698012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 398925416368531339502782798210043958206213 rfl
  have hBridge42 : (q11EdgeS002G019082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (790412254024070044516251525640698012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 790412254024070044516251525640698012499999 rfl
  have hInt45 : (2 : Int) * 790412254024070044516251525640698012500000 ≤ (920907866575916279520741101450916030597929 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1181899091679608749529720253071352066793787 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G019082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 138 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G019082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G019082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 920907866575916279520741101450916030597929 : Int) - (Nat.log2 395206127012035022258125762820349006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G019082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS002G019082P05LogDown_exact : rdn (q11EdgeS002G019082P05LogArgument / pow2z q11EdgeS002G019082P05LogK) = q11EdgeS002G019082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G019082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G019082P05LogK]
  have hBridge8 : pow2z q11EdgeS002G019082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082P05LogArgument = N3.frac (920907866575916279520741101450916030597929) (395206127012035022258125762820349006250000) := rfl
  have hInt10 : (395206127012035022258125762820349006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (790412254024070044516251525640698012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (920907866575916279520741101450916030597929 : Int) * 1 * (790412254024070044516251525640698012500000 : Int) = (920907866575916279520741101450916030597929 : Int) * 395206127012035022258125762820349006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082P05LogArgument / pow2z q11EdgeS002G019082P05LogK) = N3.frac (920907866575916279520741101450916030597929) (790412254024070044516251525640698012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (790412254024070044516251525640698012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1281038979666 : Int) * 790412254024070044516251525640698012500000 ≤ (920907866575916279520741101450916030597929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 111239542933808648388221311987423539475904 rfl
  have hInt18 : (920907866575916279520741101450916030597929 : Int) * 1099511627776 < ((1281038979666 : Int)+1) * 790412254024070044516251525640698012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 679172711090261396128030213653274473024095 rfl
  have hBridge19 : (rdn (q11EdgeS002G019082P05LogArgument / pow2z q11EdgeS002G019082P05LogK)) = N3.frac (1281038979666) 1099511627776 := root129_rdn_cert (1281038979666 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G019082P05LogDown = N3.frac (640519489833) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1281038979666 : Int) * 549755813888 = (640519489833 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G019082P05LogArgument / pow2z q11EdgeS002G019082P05LogK)) = q11EdgeS002G019082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G019082P05LogUp_exact : rup (q11EdgeS002G019082P05LogArgument / pow2z q11EdgeS002G019082P05LogK) = q11EdgeS002G019082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G019082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G019082P05LogK]
  have hBridge8 : pow2z q11EdgeS002G019082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082P05LogArgument = N3.frac (920907866575916279520741101450916030597929) (395206127012035022258125762820349006250000) := rfl
  have hInt10 : (395206127012035022258125762820349006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (790412254024070044516251525640698012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (920907866575916279520741101450916030597929 : Int) * 1 * (790412254024070044516251525640698012500000 : Int) = (920907866575916279520741101450916030597929 : Int) * 395206127012035022258125762820349006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082P05LogArgument / pow2z q11EdgeS002G019082P05LogK) = N3.frac (920907866575916279520741101450916030597929) (790412254024070044516251525640698012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (790412254024070044516251525640698012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1281038979667 : Int)-1) * 790412254024070044516251525640698012500000 < (920907866575916279520741101450916030597929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 111239542933808648388221311987423539475903 rfl
  have hInt18 : (920907866575916279520741101450916030597929 : Int) * 1099511627776 ≤ (1281038979667 : Int) * 790412254024070044516251525640698012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 679172711090261396128030213653274473024096 rfl
  have hBridge19 : (rup (q11EdgeS002G019082P05LogArgument / pow2z q11EdgeS002G019082P05LogK)) = N3.frac (1281038979667) 1099511627776 := root129_rup_cert (1281038979667 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G019082P05LogUp = N3.frac (1281038979667) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1281038979667 : Int) * 1099511627776 = (1281038979667 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G019082P05LogArgument / pow2z q11EdgeS002G019082P05LogK)) = q11EdgeS002G019082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G019082P05LogY_exact : logCoordinate q11EdgeS002G019082P05LogDown = q11EdgeS002G019082P05LogY := by
  have hBridge1 : q11EdgeS002G019082P05LogDown = N3.frac (640519489833) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((640519489833 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (90763675945 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G019082P05LogDown - (1 : Rat)) = N3.frac (90763675945) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((640519489833 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1190275303721 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G019082P05LogDown + (1 : Rat)) = N3.frac (1190275303721) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1190275303721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1190275303721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (90763675945 : Int) * 549755813888 * (1190275303721 : Int) = (90763675945 : Int) * 549755813888 * (1190275303721 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G019082P05LogDown - (1 : Rat)) / (q11EdgeS002G019082P05LogDown + (1 : Rat))) = N3.frac (90763675945) (1190275303721) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G019082P05LogDown = ((q11EdgeS002G019082P05LogDown - (1 : Rat)) / (q11EdgeS002G019082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G019082P05LogDown = N3.frac (90763675945) (1190275303721) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G019082P05LogY = N3.frac (90763675945) (1190275303721) := rfl
  have hInt23 : (1190275303721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1190275303721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (90763675945 : Int) * 1190275303721 = (90763675945 : Int) * 1190275303721 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G019082P05LogDown = q11EdgeS002G019082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G019082P05LogH0 : Rat := ((566178428928279818861191826760520713977246471905901425431614010948564622715703058585227690116239431303331790153243456554724 : Rat) / 565079331174602252704470265753980228976372262657257951585861737314141108753101131336013238655299206959940763511499050994899)
def q11EdgeS002G019082P05LogH1 : Rat := ((133417306033393234723148972068784561335046051287785314262179668876754902856280170095149649928501633 : Rat) / 398854574049453885447633347697109238461880204646491028310988701240505254551235597902683685207503139)
def q11EdgeS002G019082P05LogH2 : Rat := ((282701391855025442000252234392425826071220670192686091245395067117910655904 : Rat) / 1407633959195510557228266229167676325392205533310953380272253762619389368895)
def q11EdgeS002G019082P05LogH3 : Rat := ((28516475312030333352439655193667950615962882145017 : Rat) / 198712362048504507879995443205826506564910973530819)
def q11EdgeS002G019082P05LogH4 : Rat := ((15658450688968747505691476 : Rat) / 140258774566163760848138259)
def q11EdgeS002G019082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G019082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G019082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G019082P05LogP1 : Rat := ((8238044871048971643025 : Rat) / 1416755298648118796445841)
def q11EdgeS002G019082P05LogP2 : Rat := ((67865383297416267826295486571370568031150625 : Rat) / 2007195576247520281616115587937641480453646197281)
def q11EdgeS002G019082P05LogP3 : Rat := ((559078072795052632042971718952545818685918815152307360487505640625 : Rat) / 2843704968071738499451042887207426919984253602648390667216674267917958321)
def q11EdgeS002G019082P05LogP4 : Rat := ((4605710250105226941380677702397568661498744155835505925689413659397224600580361437890625 : Rat) / 4028834081307615004521548966637467055170507117641323518292815164045507621729652504067511971792961)
def q11EdgeS002G019082P05LogP5 : Rat := ((37942047703417041212976846247200262063804455385040757871101162702607781215195629986556418008396230396494140625 : Rat) / 5707872032066689421257275411656365949256285481386443955412744821354960694475769003394073117730295019797381449611101525201)
def q11EdgeS002G019082P05LogP6 : Rat := ((312568291480230169954328787283487332116588370571158427068498567443893555468067059370622759423442227205302713205066749641191650390625 : Rat) / 8086657945435887278576738274569134438341534807130391552021916044787103518677290846011409359983431115242497069101315616440563396521098893093139041)
theorem q11EdgeS002G019082P05LogH6_exact : hsum (q11EdgeS002G019082P05LogY ^ 2) 6 0 = q11EdgeS002G019082P05LogH6 := by
  have hBridge1 : q11EdgeS002G019082P05LogY = N3.frac (90763675945) (1190275303721) := rfl
  have hInt2 : (1190275303721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1190275303721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1416755298648118796445841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (90763675945 : Int) * (90763675945 : Int) * (1416755298648118796445841 : Int) = (8238044871048971643025 : Int) * 1190275303721 * 1190275303721 := rfl
  have hBridge6 : (q11EdgeS002G019082P05LogY * q11EdgeS002G019082P05LogY) = N3.frac (8238044871048971643025) (1416755298648118796445841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P05LogY ^ 2) = (q11EdgeS002G019082P05LogY * q11EdgeS002G019082P05LogY) := pow_two q11EdgeS002G019082P05LogY
  have hBridge8 : (q11EdgeS002G019082P05LogY ^ 2) = N3.frac (8238044871048971643025) (1416755298648118796445841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G019082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G019082P05LogH5_exact : hsum (q11EdgeS002G019082P05LogY ^ 2) 5 1 = q11EdgeS002G019082P05LogH5 := by
  have hBridge1 : q11EdgeS002G019082P05LogY = N3.frac (90763675945) (1190275303721) := rfl
  have hInt2 : (1190275303721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1190275303721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1416755298648118796445841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (90763675945 : Int) * (90763675945 : Int) * (1416755298648118796445841 : Int) = (8238044871048971643025 : Int) * 1190275303721 * 1190275303721 := rfl
  have hBridge6 : (q11EdgeS002G019082P05LogY * q11EdgeS002G019082P05LogY) = N3.frac (8238044871048971643025) (1416755298648118796445841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P05LogY ^ 2) = (q11EdgeS002G019082P05LogY * q11EdgeS002G019082P05LogY) := pow_two q11EdgeS002G019082P05LogY
  have hBridge8 : (q11EdgeS002G019082P05LogY ^ 2) = N3.frac (8238044871048971643025) (1416755298648118796445841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1416755298648118796445841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8238044871048971643025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1416755298648118796445841 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G019082P05LogY ^ 2) * q11EdgeS002G019082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G019082P05LogY ^ 2) * q11EdgeS002G019082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G019082P05LogY ^ 2) * q11EdgeS002G019082P05LogH6)) = q11EdgeS002G019082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082P05LogY ^ 2) 5 0 q11EdgeS002G019082P05LogH6 q11EdgeS002G019082P05LogH5 q11EdgeS002G019082P05LogH6_exact hBridge32
theorem q11EdgeS002G019082P05LogH4_exact : hsum (q11EdgeS002G019082P05LogY ^ 2) 4 2 = q11EdgeS002G019082P05LogH4 := by
  have hBridge1 : q11EdgeS002G019082P05LogY = N3.frac (90763675945) (1190275303721) := rfl
  have hInt2 : (1190275303721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1190275303721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1416755298648118796445841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (90763675945 : Int) * (90763675945 : Int) * (1416755298648118796445841 : Int) = (8238044871048971643025 : Int) * 1190275303721 * 1190275303721 := rfl
  have hBridge6 : (q11EdgeS002G019082P05LogY * q11EdgeS002G019082P05LogY) = N3.frac (8238044871048971643025) (1416755298648118796445841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P05LogY ^ 2) = (q11EdgeS002G019082P05LogY * q11EdgeS002G019082P05LogY) := pow_two q11EdgeS002G019082P05LogY
  have hBridge8 : (q11EdgeS002G019082P05LogY ^ 2) = N3.frac (8238044871048971643025) (1416755298648118796445841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082P05LogH4 = N3.frac (15658450688968747505691476) (140258774566163760848138259) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1416755298648118796445841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15584308285129306760904251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8238044871048971643025 : Int) * (1 : Int) * (15584308285129306760904251 : Int) = (8238044871048971643025 : Int) * 1416755298648118796445841 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G019082P05LogY ^ 2) * q11EdgeS002G019082P05LogH5) = N3.frac (8238044871048971643025) (15584308285129306760904251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15584308285129306760904251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (140258774566163760848138259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15584308285129306760904251 + (8238044871048971643025 : Int) * 9) * (140258774566163760848138259 : Int) = (15658450688968747505691476 : Int) * 9 * 15584308285129306760904251 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G019082P05LogY ^ 2) * q11EdgeS002G019082P05LogH5)) = N3.frac (15658450688968747505691476) (140258774566163760848138259) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (140258774566163760848138259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (140258774566163760848138259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15658450688968747505691476 : Int) * 140258774566163760848138259 = (15658450688968747505691476 : Int) * 140258774566163760848138259 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G019082P05LogY ^ 2) * q11EdgeS002G019082P05LogH5)) = q11EdgeS002G019082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082P05LogY ^ 2) 4 1 q11EdgeS002G019082P05LogH5 q11EdgeS002G019082P05LogH4 q11EdgeS002G019082P05LogH5_exact hBridge32
theorem q11EdgeS002G019082P05LogH3_exact : hsum (q11EdgeS002G019082P05LogY ^ 2) 3 3 = q11EdgeS002G019082P05LogH3 := by
  have hBridge1 : q11EdgeS002G019082P05LogY = N3.frac (90763675945) (1190275303721) := rfl
  have hInt2 : (1190275303721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1190275303721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1416755298648118796445841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (90763675945 : Int) * (90763675945 : Int) * (1416755298648118796445841 : Int) = (8238044871048971643025 : Int) * 1190275303721 * 1190275303721 := rfl
  have hBridge6 : (q11EdgeS002G019082P05LogY * q11EdgeS002G019082P05LogY) = N3.frac (8238044871048971643025) (1416755298648118796445841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P05LogY ^ 2) = (q11EdgeS002G019082P05LogY * q11EdgeS002G019082P05LogY) := pow_two q11EdgeS002G019082P05LogY
  have hBridge8 : (q11EdgeS002G019082P05LogY ^ 2) = N3.frac (8238044871048971643025) (1416755298648118796445841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082P05LogH3 = N3.frac (28516475312030333352439655193667950615962882145017) (198712362048504507879995443205826506564910973530819) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082P05LogH4 = N3.frac (15658450688968747505691476) (140258774566163760848138259) := rfl
  have hInt19 : (1416755298648118796445841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (140258774566163760848138259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (198712362048504507879995443205826506564910973530819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8238044871048971643025 : Int) * (15658450688968747505691476 : Int) * (198712362048504507879995443205826506564910973530819 : Int) = (128995019386832226726020449978449678118457354900 : Int) * 1416755298648118796445841 * 140258774566163760848138259 := rfl
  have hBridge23 : ((q11EdgeS002G019082P05LogY ^ 2) * q11EdgeS002G019082P05LogH4) = N3.frac (128995019386832226726020449978449678118457354900) (198712362048504507879995443205826506564910973530819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (198712362048504507879995443205826506564910973530819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (198712362048504507879995443205826506564910973530819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 198712362048504507879995443205826506564910973530819 + (128995019386832226726020449978449678118457354900 : Int) * 7) * (198712362048504507879995443205826506564910973530819 : Int) = (28516475312030333352439655193667950615962882145017 : Int) * 7 * 198712362048504507879995443205826506564910973530819 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G019082P05LogY ^ 2) * q11EdgeS002G019082P05LogH4)) = N3.frac (28516475312030333352439655193667950615962882145017) (198712362048504507879995443205826506564910973530819) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (198712362048504507879995443205826506564910973530819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (198712362048504507879995443205826506564910973530819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (28516475312030333352439655193667950615962882145017 : Int) * 198712362048504507879995443205826506564910973530819 = (28516475312030333352439655193667950615962882145017 : Int) * 198712362048504507879995443205826506564910973530819 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G019082P05LogY ^ 2) * q11EdgeS002G019082P05LogH4)) = q11EdgeS002G019082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082P05LogY ^ 2) 3 2 q11EdgeS002G019082P05LogH4 q11EdgeS002G019082P05LogH3 q11EdgeS002G019082P05LogH4_exact hBridge32
theorem q11EdgeS002G019082P05LogH2_exact : hsum (q11EdgeS002G019082P05LogY ^ 2) 2 4 = q11EdgeS002G019082P05LogH2 := by
  have hBridge1 : q11EdgeS002G019082P05LogY = N3.frac (90763675945) (1190275303721) := rfl
  have hInt2 : (1190275303721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1190275303721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1416755298648118796445841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (90763675945 : Int) * (90763675945 : Int) * (1416755298648118796445841 : Int) = (8238044871048971643025 : Int) * 1190275303721 * 1190275303721 := rfl
  have hBridge6 : (q11EdgeS002G019082P05LogY * q11EdgeS002G019082P05LogY) = N3.frac (8238044871048971643025) (1416755298648118796445841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P05LogY ^ 2) = (q11EdgeS002G019082P05LogY * q11EdgeS002G019082P05LogY) := pow_two q11EdgeS002G019082P05LogY
  have hBridge8 : (q11EdgeS002G019082P05LogY ^ 2) = N3.frac (8238044871048971643025) (1416755298648118796445841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082P05LogH2 = N3.frac (282701391855025442000252234392425826071220670192686091245395067117910655904) (1407633959195510557228266229167676325392205533310953380272253762619389368895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082P05LogH3 = N3.frac (28516475312030333352439655193667950615962882145017) (198712362048504507879995443205826506564910973530819) := rfl
  have hInt19 : (1416755298648118796445841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (198712362048504507879995443205826506564910973530819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (281526791839102111445653245833535265078441106662190676054450752523877873779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8238044871048971643025 : Int) * (28516475312030333352439655193667950615962882145017 : Int) * (281526791839102111445653245833535265078441106662190676054450752523877873779 : Int) = (234920003184666110919797711778112198555912706099083038188862918806556425 : Int) * 1416755298648118796445841 * 198712362048504507879995443205826506564910973530819 := rfl
  have hBridge23 : ((q11EdgeS002G019082P05LogY ^ 2) * q11EdgeS002G019082P05LogH3) = N3.frac (234920003184666110919797711778112198555912706099083038188862918806556425) (281526791839102111445653245833535265078441106662190676054450752523877873779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (281526791839102111445653245833535265078441106662190676054450752523877873779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1407633959195510557228266229167676325392205533310953380272253762619389368895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 281526791839102111445653245833535265078441106662190676054450752523877873779 + (234920003184666110919797711778112198555912706099083038188862918806556425 : Int) * 5) * (1407633959195510557228266229167676325392205533310953380272253762619389368895 : Int) = (282701391855025442000252234392425826071220670192686091245395067117910655904 : Int) * 5 * 281526791839102111445653245833535265078441106662190676054450752523877873779 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G019082P05LogY ^ 2) * q11EdgeS002G019082P05LogH3)) = N3.frac (282701391855025442000252234392425826071220670192686091245395067117910655904) (1407633959195510557228266229167676325392205533310953380272253762619389368895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1407633959195510557228266229167676325392205533310953380272253762619389368895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1407633959195510557228266229167676325392205533310953380272253762619389368895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (282701391855025442000252234392425826071220670192686091245395067117910655904 : Int) * 1407633959195510557228266229167676325392205533310953380272253762619389368895 = (282701391855025442000252234392425826071220670192686091245395067117910655904 : Int) * 1407633959195510557228266229167676325392205533310953380272253762619389368895 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G019082P05LogY ^ 2) * q11EdgeS002G019082P05LogH3)) = q11EdgeS002G019082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082P05LogY ^ 2) 2 3 q11EdgeS002G019082P05LogH3 q11EdgeS002G019082P05LogH2 q11EdgeS002G019082P05LogH3_exact hBridge32
theorem q11EdgeS002G019082P05LogH1_exact : hsum (q11EdgeS002G019082P05LogY ^ 2) 1 5 = q11EdgeS002G019082P05LogH1 := by
  have hBridge1 : q11EdgeS002G019082P05LogY = N3.frac (90763675945) (1190275303721) := rfl
  have hInt2 : (1190275303721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1190275303721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1416755298648118796445841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (90763675945 : Int) * (90763675945 : Int) * (1416755298648118796445841 : Int) = (8238044871048971643025 : Int) * 1190275303721 * 1190275303721 := rfl
  have hBridge6 : (q11EdgeS002G019082P05LogY * q11EdgeS002G019082P05LogY) = N3.frac (8238044871048971643025) (1416755298648118796445841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P05LogY ^ 2) = (q11EdgeS002G019082P05LogY * q11EdgeS002G019082P05LogY) := pow_two q11EdgeS002G019082P05LogY
  have hBridge8 : (q11EdgeS002G019082P05LogY ^ 2) = N3.frac (8238044871048971643025) (1416755298648118796445841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082P05LogH1 = N3.frac (133417306033393234723148972068784561335046051287785314262179668876754902856280170095149649928501633) (398854574049453885447633347697109238461880204646491028310988701240505254551235597902683685207503139) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082P05LogH2 = N3.frac (282701391855025442000252234392425826071220670192686091245395067117910655904) (1407633959195510557228266229167676325392205533310953380272253762619389368895) := rfl
  have hInt19 : (1416755298648118796445841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1407633959195510557228266229167676325392205533310953380272253762619389368895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (398854574049453885447633347697109238461880204646491028310988701240505254551235597902683685207503139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8238044871048971643025 : Int) * (282701391855025442000252234392425826071220670192686091245395067117910655904 : Int) * (398854574049453885447633347697109238461880204646491028310988701240505254551235597902683685207503139 : Int) = (465781350241939573937856169748148514419316405621638158516768463253151339201637460921754859333920 : Int) * 1416755298648118796445841 * 1407633959195510557228266229167676325392205533310953380272253762619389368895 := rfl
  have hBridge23 : ((q11EdgeS002G019082P05LogY ^ 2) * q11EdgeS002G019082P05LogH2) = N3.frac (465781350241939573937856169748148514419316405621638158516768463253151339201637460921754859333920) (398854574049453885447633347697109238461880204646491028310988701240505254551235597902683685207503139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (398854574049453885447633347697109238461880204646491028310988701240505254551235597902683685207503139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (398854574049453885447633347697109238461880204646491028310988701240505254551235597902683685207503139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 398854574049453885447633347697109238461880204646491028310988701240505254551235597902683685207503139 + (465781350241939573937856169748148514419316405621638158516768463253151339201637460921754859333920 : Int) * 3) * (398854574049453885447633347697109238461880204646491028310988701240505254551235597902683685207503139 : Int) = (133417306033393234723148972068784561335046051287785314262179668876754902856280170095149649928501633 : Int) * 3 * 398854574049453885447633347697109238461880204646491028310988701240505254551235597902683685207503139 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G019082P05LogY ^ 2) * q11EdgeS002G019082P05LogH2)) = N3.frac (133417306033393234723148972068784561335046051287785314262179668876754902856280170095149649928501633) (398854574049453885447633347697109238461880204646491028310988701240505254551235597902683685207503139) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (398854574049453885447633347697109238461880204646491028310988701240505254551235597902683685207503139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (398854574049453885447633347697109238461880204646491028310988701240505254551235597902683685207503139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (133417306033393234723148972068784561335046051287785314262179668876754902856280170095149649928501633 : Int) * 398854574049453885447633347697109238461880204646491028310988701240505254551235597902683685207503139 = (133417306033393234723148972068784561335046051287785314262179668876754902856280170095149649928501633 : Int) * 398854574049453885447633347697109238461880204646491028310988701240505254551235597902683685207503139 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G019082P05LogY ^ 2) * q11EdgeS002G019082P05LogH2)) = q11EdgeS002G019082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082P05LogY ^ 2) 1 4 q11EdgeS002G019082P05LogH2 q11EdgeS002G019082P05LogH1 q11EdgeS002G019082P05LogH2_exact hBridge32
theorem q11EdgeS002G019082P05LogH0_exact : hsum (q11EdgeS002G019082P05LogY ^ 2) 0 6 = q11EdgeS002G019082P05LogH0 := by
  have hBridge1 : q11EdgeS002G019082P05LogY = N3.frac (90763675945) (1190275303721) := rfl
  have hInt2 : (1190275303721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1190275303721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1416755298648118796445841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (90763675945 : Int) * (90763675945 : Int) * (1416755298648118796445841 : Int) = (8238044871048971643025 : Int) * 1190275303721 * 1190275303721 := rfl
  have hBridge6 : (q11EdgeS002G019082P05LogY * q11EdgeS002G019082P05LogY) = N3.frac (8238044871048971643025) (1416755298648118796445841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P05LogY ^ 2) = (q11EdgeS002G019082P05LogY * q11EdgeS002G019082P05LogY) := pow_two q11EdgeS002G019082P05LogY
  have hBridge8 : (q11EdgeS002G019082P05LogY ^ 2) = N3.frac (8238044871048971643025) (1416755298648118796445841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082P05LogH0 = N3.frac (566178428928279818861191826760520713977246471905901425431614010948564622715703058585227690116239431303331790153243456554724) (565079331174602252704470265753980228976372262657257951585861737314141108753101131336013238655299206959940763511499050994899) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082P05LogH1 = N3.frac (133417306033393234723148972068784561335046051287785314262179668876754902856280170095149649928501633) (398854574049453885447633347697109238461880204646491028310988701240505254551235597902683685207503139) := rfl
  have hInt19 : (1416755298648118796445841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (398854574049453885447633347697109238461880204646491028310988701240505254551235597902683685207503139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (565079331174602252704470265753980228976372262657257951585861737314141108753101131336013238655299206959940763511499050994899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8238044871048971643025 : Int) * (133417306033393234723148972068784561335046051287785314262179668876754902856280170095149649928501633 : Int) * (565079331174602252704470265753980228976372262657257951585861737314141108753101131336013238655299206959940763511499050994899 : Int) = (1099097753677566156721561006540485000874209248643473845752273634423513962601927249214451460940224343391026641744405559825 : Int) * 1416755298648118796445841 * 398854574049453885447633347697109238461880204646491028310988701240505254551235597902683685207503139 := rfl
  have hBridge23 : ((q11EdgeS002G019082P05LogY ^ 2) * q11EdgeS002G019082P05LogH1) = N3.frac (1099097753677566156721561006540485000874209248643473845752273634423513962601927249214451460940224343391026641744405559825) (565079331174602252704470265753980228976372262657257951585861737314141108753101131336013238655299206959940763511499050994899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (565079331174602252704470265753980228976372262657257951585861737314141108753101131336013238655299206959940763511499050994899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (565079331174602252704470265753980228976372262657257951585861737314141108753101131336013238655299206959940763511499050994899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 565079331174602252704470265753980228976372262657257951585861737314141108753101131336013238655299206959940763511499050994899 + (1099097753677566156721561006540485000874209248643473845752273634423513962601927249214451460940224343391026641744405559825 : Int) * 1) * (565079331174602252704470265753980228976372262657257951585861737314141108753101131336013238655299206959940763511499050994899 : Int) = (566178428928279818861191826760520713977246471905901425431614010948564622715703058585227690116239431303331790153243456554724 : Int) * 1 * 565079331174602252704470265753980228976372262657257951585861737314141108753101131336013238655299206959940763511499050994899 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G019082P05LogY ^ 2) * q11EdgeS002G019082P05LogH1)) = N3.frac (566178428928279818861191826760520713977246471905901425431614010948564622715703058585227690116239431303331790153243456554724) (565079331174602252704470265753980228976372262657257951585861737314141108753101131336013238655299206959940763511499050994899) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (565079331174602252704470265753980228976372262657257951585861737314141108753101131336013238655299206959940763511499050994899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (565079331174602252704470265753980228976372262657257951585861737314141108753101131336013238655299206959940763511499050994899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (566178428928279818861191826760520713977246471905901425431614010948564622715703058585227690116239431303331790153243456554724 : Int) * 565079331174602252704470265753980228976372262657257951585861737314141108753101131336013238655299206959940763511499050994899 = (566178428928279818861191826760520713977246471905901425431614010948564622715703058585227690116239431303331790153243456554724 : Int) * 565079331174602252704470265753980228976372262657257951585861737314141108753101131336013238655299206959940763511499050994899 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G019082P05LogY ^ 2) * q11EdgeS002G019082P05LogH1)) = q11EdgeS002G019082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082P05LogY ^ 2) 0 5 q11EdgeS002G019082P05LogH1 q11EdgeS002G019082P05LogH0 q11EdgeS002G019082P05LogH1_exact hBridge32
theorem q11EdgeS002G019082P05LogP0_exact : (q11EdgeS002G019082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G019082P05LogP0 := by
  have hBridge1 : q11EdgeS002G019082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G019082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G019082P05LogP1_exact : (q11EdgeS002G019082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G019082P05LogP1 := by
  have hBridge1 : q11EdgeS002G019082P05LogP1 = N3.frac (8238044871048971643025) (1416755298648118796445841) := rfl
  have hBridge2 : q11EdgeS002G019082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G019082P05LogY = N3.frac (90763675945) (1190275303721) := rfl
  have hInt4 : (1190275303721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1190275303721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1416755298648118796445841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (90763675945 : Int) * (90763675945 : Int) * (1416755298648118796445841 : Int) = (8238044871048971643025 : Int) * 1190275303721 * 1190275303721 := rfl
  have hBridge8 : (q11EdgeS002G019082P05LogY * q11EdgeS002G019082P05LogY) = N3.frac (8238044871048971643025) (1416755298648118796445841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P05LogY ^ 2) = (q11EdgeS002G019082P05LogY * q11EdgeS002G019082P05LogY) := pow_two q11EdgeS002G019082P05LogY
  have hBridge10 : (q11EdgeS002G019082P05LogY ^ 2) = N3.frac (8238044871048971643025) (1416755298648118796445841) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1416755298648118796445841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1416755298648118796445841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8238044871048971643025 : Int) * (1416755298648118796445841 : Int) = (8238044871048971643025 : Int) * 1 * 1416755298648118796445841 := rfl
  have hBridge15 : (q11EdgeS002G019082P05LogP0 * (q11EdgeS002G019082P05LogY ^ 2)) = N3.frac (8238044871048971643025) (1416755298648118796445841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1416755298648118796445841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1416755298648118796445841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8238044871048971643025 : Int) * 1416755298648118796445841 = (8238044871048971643025 : Int) * 1416755298648118796445841 := rfl
  have hBridge19 : (q11EdgeS002G019082P05LogP0 * (q11EdgeS002G019082P05LogY ^ 2)) = q11EdgeS002G019082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P05LogY ^ 2) 0 q11EdgeS002G019082P05LogP0 q11EdgeS002G019082P05LogP1 q11EdgeS002G019082P05LogP0_exact hBridge19
theorem q11EdgeS002G019082P05LogP2_exact : (q11EdgeS002G019082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G019082P05LogP2 := by
  have hBridge1 : q11EdgeS002G019082P05LogP2 = N3.frac (67865383297416267826295486571370568031150625) (2007195576247520281616115587937641480453646197281) := rfl
  have hBridge2 : q11EdgeS002G019082P05LogP1 = N3.frac (8238044871048971643025) (1416755298648118796445841) := rfl
  have hBridge3 : q11EdgeS002G019082P05LogY = N3.frac (90763675945) (1190275303721) := rfl
  have hInt4 : (1190275303721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1190275303721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1416755298648118796445841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (90763675945 : Int) * (90763675945 : Int) * (1416755298648118796445841 : Int) = (8238044871048971643025 : Int) * 1190275303721 * 1190275303721 := rfl
  have hBridge8 : (q11EdgeS002G019082P05LogY * q11EdgeS002G019082P05LogY) = N3.frac (8238044871048971643025) (1416755298648118796445841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P05LogY ^ 2) = (q11EdgeS002G019082P05LogY * q11EdgeS002G019082P05LogY) := pow_two q11EdgeS002G019082P05LogY
  have hBridge10 : (q11EdgeS002G019082P05LogY ^ 2) = N3.frac (8238044871048971643025) (1416755298648118796445841) := hBridge9.trans hBridge8
  have hInt11 : (1416755298648118796445841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1416755298648118796445841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2007195576247520281616115587937641480453646197281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8238044871048971643025 : Int) * (8238044871048971643025 : Int) * (2007195576247520281616115587937641480453646197281 : Int) = (67865383297416267826295486571370568031150625 : Int) * 1416755298648118796445841 * 1416755298648118796445841 := rfl
  have hBridge15 : (q11EdgeS002G019082P05LogP1 * (q11EdgeS002G019082P05LogY ^ 2)) = N3.frac (67865383297416267826295486571370568031150625) (2007195576247520281616115587937641480453646197281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2007195576247520281616115587937641480453646197281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2007195576247520281616115587937641480453646197281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (67865383297416267826295486571370568031150625 : Int) * 2007195576247520281616115587937641480453646197281 = (67865383297416267826295486571370568031150625 : Int) * 2007195576247520281616115587937641480453646197281 := rfl
  have hBridge19 : (q11EdgeS002G019082P05LogP1 * (q11EdgeS002G019082P05LogY ^ 2)) = q11EdgeS002G019082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P05LogY ^ 2) 1 q11EdgeS002G019082P05LogP1 q11EdgeS002G019082P05LogP2 q11EdgeS002G019082P05LogP1_exact hBridge19
theorem q11EdgeS002G019082P05LogP3_exact : (q11EdgeS002G019082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G019082P05LogP3 := by
  have hBridge1 : q11EdgeS002G019082P05LogP3 = N3.frac (559078072795052632042971718952545818685918815152307360487505640625) (2843704968071738499451042887207426919984253602648390667216674267917958321) := rfl
  have hBridge2 : q11EdgeS002G019082P05LogP2 = N3.frac (67865383297416267826295486571370568031150625) (2007195576247520281616115587937641480453646197281) := rfl
  have hBridge3 : q11EdgeS002G019082P05LogY = N3.frac (90763675945) (1190275303721) := rfl
  have hInt4 : (1190275303721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1190275303721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1416755298648118796445841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (90763675945 : Int) * (90763675945 : Int) * (1416755298648118796445841 : Int) = (8238044871048971643025 : Int) * 1190275303721 * 1190275303721 := rfl
  have hBridge8 : (q11EdgeS002G019082P05LogY * q11EdgeS002G019082P05LogY) = N3.frac (8238044871048971643025) (1416755298648118796445841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P05LogY ^ 2) = (q11EdgeS002G019082P05LogY * q11EdgeS002G019082P05LogY) := pow_two q11EdgeS002G019082P05LogY
  have hBridge10 : (q11EdgeS002G019082P05LogY ^ 2) = N3.frac (8238044871048971643025) (1416755298648118796445841) := hBridge9.trans hBridge8
  have hInt11 : (2007195576247520281616115587937641480453646197281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1416755298648118796445841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2843704968071738499451042887207426919984253602648390667216674267917958321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (67865383297416267826295486571370568031150625 : Int) * (8238044871048971643025 : Int) * (2843704968071738499451042887207426919984253602648390667216674267917958321 : Int) = (559078072795052632042971718952545818685918815152307360487505640625 : Int) * 2007195576247520281616115587937641480453646197281 * 1416755298648118796445841 := rfl
  have hBridge15 : (q11EdgeS002G019082P05LogP2 * (q11EdgeS002G019082P05LogY ^ 2)) = N3.frac (559078072795052632042971718952545818685918815152307360487505640625) (2843704968071738499451042887207426919984253602648390667216674267917958321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2843704968071738499451042887207426919984253602648390667216674267917958321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2843704968071738499451042887207426919984253602648390667216674267917958321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (559078072795052632042971718952545818685918815152307360487505640625 : Int) * 2843704968071738499451042887207426919984253602648390667216674267917958321 = (559078072795052632042971718952545818685918815152307360487505640625 : Int) * 2843704968071738499451042887207426919984253602648390667216674267917958321 := rfl
  have hBridge19 : (q11EdgeS002G019082P05LogP2 * (q11EdgeS002G019082P05LogY ^ 2)) = q11EdgeS002G019082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P05LogY ^ 2) 2 q11EdgeS002G019082P05LogP2 q11EdgeS002G019082P05LogP3 q11EdgeS002G019082P05LogP2_exact hBridge19
theorem q11EdgeS002G019082P05LogP4_exact : (q11EdgeS002G019082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G019082P05LogP4 := by
  have hBridge1 : q11EdgeS002G019082P05LogP4 = N3.frac (4605710250105226941380677702397568661498744155835505925689413659397224600580361437890625) (4028834081307615004521548966637467055170507117641323518292815164045507621729652504067511971792961) := rfl
  have hBridge2 : q11EdgeS002G019082P05LogP3 = N3.frac (559078072795052632042971718952545818685918815152307360487505640625) (2843704968071738499451042887207426919984253602648390667216674267917958321) := rfl
  have hBridge3 : q11EdgeS002G019082P05LogY = N3.frac (90763675945) (1190275303721) := rfl
  have hInt4 : (1190275303721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1190275303721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1416755298648118796445841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (90763675945 : Int) * (90763675945 : Int) * (1416755298648118796445841 : Int) = (8238044871048971643025 : Int) * 1190275303721 * 1190275303721 := rfl
  have hBridge8 : (q11EdgeS002G019082P05LogY * q11EdgeS002G019082P05LogY) = N3.frac (8238044871048971643025) (1416755298648118796445841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P05LogY ^ 2) = (q11EdgeS002G019082P05LogY * q11EdgeS002G019082P05LogY) := pow_two q11EdgeS002G019082P05LogY
  have hBridge10 : (q11EdgeS002G019082P05LogY ^ 2) = N3.frac (8238044871048971643025) (1416755298648118796445841) := hBridge9.trans hBridge8
  have hInt11 : (2843704968071738499451042887207426919984253602648390667216674267917958321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1416755298648118796445841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4028834081307615004521548966637467055170507117641323518292815164045507621729652504067511971792961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (559078072795052632042971718952545818685918815152307360487505640625 : Int) * (8238044871048971643025 : Int) * (4028834081307615004521548966637467055170507117641323518292815164045507621729652504067511971792961 : Int) = (4605710250105226941380677702397568661498744155835505925689413659397224600580361437890625 : Int) * 2843704968071738499451042887207426919984253602648390667216674267917958321 * 1416755298648118796445841 := rfl
  have hBridge15 : (q11EdgeS002G019082P05LogP3 * (q11EdgeS002G019082P05LogY ^ 2)) = N3.frac (4605710250105226941380677702397568661498744155835505925689413659397224600580361437890625) (4028834081307615004521548966637467055170507117641323518292815164045507621729652504067511971792961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4028834081307615004521548966637467055170507117641323518292815164045507621729652504067511971792961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4028834081307615004521548966637467055170507117641323518292815164045507621729652504067511971792961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4605710250105226941380677702397568661498744155835505925689413659397224600580361437890625 : Int) * 4028834081307615004521548966637467055170507117641323518292815164045507621729652504067511971792961 = (4605710250105226941380677702397568661498744155835505925689413659397224600580361437890625 : Int) * 4028834081307615004521548966637467055170507117641323518292815164045507621729652504067511971792961 := rfl
  have hBridge19 : (q11EdgeS002G019082P05LogP3 * (q11EdgeS002G019082P05LogY ^ 2)) = q11EdgeS002G019082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P05LogY ^ 2) 3 q11EdgeS002G019082P05LogP3 q11EdgeS002G019082P05LogP4 q11EdgeS002G019082P05LogP3_exact hBridge19
theorem q11EdgeS002G019082P05LogP5_exact : (q11EdgeS002G019082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G019082P05LogP5 := by
  have hBridge1 : q11EdgeS002G019082P05LogP5 = N3.frac (37942047703417041212976846247200262063804455385040757871101162702607781215195629986556418008396230396494140625) (5707872032066689421257275411656365949256285481386443955412744821354960694475769003394073117730295019797381449611101525201) := rfl
  have hBridge2 : q11EdgeS002G019082P05LogP4 = N3.frac (4605710250105226941380677702397568661498744155835505925689413659397224600580361437890625) (4028834081307615004521548966637467055170507117641323518292815164045507621729652504067511971792961) := rfl
  have hBridge3 : q11EdgeS002G019082P05LogY = N3.frac (90763675945) (1190275303721) := rfl
  have hInt4 : (1190275303721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1190275303721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1416755298648118796445841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (90763675945 : Int) * (90763675945 : Int) * (1416755298648118796445841 : Int) = (8238044871048971643025 : Int) * 1190275303721 * 1190275303721 := rfl
  have hBridge8 : (q11EdgeS002G019082P05LogY * q11EdgeS002G019082P05LogY) = N3.frac (8238044871048971643025) (1416755298648118796445841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P05LogY ^ 2) = (q11EdgeS002G019082P05LogY * q11EdgeS002G019082P05LogY) := pow_two q11EdgeS002G019082P05LogY
  have hBridge10 : (q11EdgeS002G019082P05LogY ^ 2) = N3.frac (8238044871048971643025) (1416755298648118796445841) := hBridge9.trans hBridge8
  have hInt11 : (4028834081307615004521548966637467055170507117641323518292815164045507621729652504067511971792961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1416755298648118796445841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5707872032066689421257275411656365949256285481386443955412744821354960694475769003394073117730295019797381449611101525201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4605710250105226941380677702397568661498744155835505925689413659397224600580361437890625 : Int) * (8238044871048971643025 : Int) * (5707872032066689421257275411656365949256285481386443955412744821354960694475769003394073117730295019797381449611101525201 : Int) = (37942047703417041212976846247200262063804455385040757871101162702607781215195629986556418008396230396494140625 : Int) * 4028834081307615004521548966637467055170507117641323518292815164045507621729652504067511971792961 * 1416755298648118796445841 := rfl
  have hBridge15 : (q11EdgeS002G019082P05LogP4 * (q11EdgeS002G019082P05LogY ^ 2)) = N3.frac (37942047703417041212976846247200262063804455385040757871101162702607781215195629986556418008396230396494140625) (5707872032066689421257275411656365949256285481386443955412744821354960694475769003394073117730295019797381449611101525201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5707872032066689421257275411656365949256285481386443955412744821354960694475769003394073117730295019797381449611101525201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5707872032066689421257275411656365949256285481386443955412744821354960694475769003394073117730295019797381449611101525201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (37942047703417041212976846247200262063804455385040757871101162702607781215195629986556418008396230396494140625 : Int) * 5707872032066689421257275411656365949256285481386443955412744821354960694475769003394073117730295019797381449611101525201 = (37942047703417041212976846247200262063804455385040757871101162702607781215195629986556418008396230396494140625 : Int) * 5707872032066689421257275411656365949256285481386443955412744821354960694475769003394073117730295019797381449611101525201 := rfl
  have hBridge19 : (q11EdgeS002G019082P05LogP4 * (q11EdgeS002G019082P05LogY ^ 2)) = q11EdgeS002G019082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P05LogY ^ 2) 4 q11EdgeS002G019082P05LogP4 q11EdgeS002G019082P05LogP5 q11EdgeS002G019082P05LogP4_exact hBridge19
theorem q11EdgeS002G019082P05LogP6_exact : (q11EdgeS002G019082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G019082P05LogP6 := by
  have hBridge1 : q11EdgeS002G019082P05LogP6 = N3.frac (312568291480230169954328787283487332116588370571158427068498567443893555468067059370622759423442227205302713205066749641191650390625) (8086657945435887278576738274569134438341534807130391552021916044787103518677290846011409359983431115242497069101315616440563396521098893093139041) := rfl
  have hBridge2 : q11EdgeS002G019082P05LogP5 = N3.frac (37942047703417041212976846247200262063804455385040757871101162702607781215195629986556418008396230396494140625) (5707872032066689421257275411656365949256285481386443955412744821354960694475769003394073117730295019797381449611101525201) := rfl
  have hBridge3 : q11EdgeS002G019082P05LogY = N3.frac (90763675945) (1190275303721) := rfl
  have hInt4 : (1190275303721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1190275303721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1416755298648118796445841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (90763675945 : Int) * (90763675945 : Int) * (1416755298648118796445841 : Int) = (8238044871048971643025 : Int) * 1190275303721 * 1190275303721 := rfl
  have hBridge8 : (q11EdgeS002G019082P05LogY * q11EdgeS002G019082P05LogY) = N3.frac (8238044871048971643025) (1416755298648118796445841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P05LogY ^ 2) = (q11EdgeS002G019082P05LogY * q11EdgeS002G019082P05LogY) := pow_two q11EdgeS002G019082P05LogY
  have hBridge10 : (q11EdgeS002G019082P05LogY ^ 2) = N3.frac (8238044871048971643025) (1416755298648118796445841) := hBridge9.trans hBridge8
  have hInt11 : (5707872032066689421257275411656365949256285481386443955412744821354960694475769003394073117730295019797381449611101525201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1416755298648118796445841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8086657945435887278576738274569134438341534807130391552021916044787103518677290846011409359983431115242497069101315616440563396521098893093139041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37942047703417041212976846247200262063804455385040757871101162702607781215195629986556418008396230396494140625 : Int) * (8238044871048971643025 : Int) * (8086657945435887278576738274569134438341534807130391552021916044787103518677290846011409359983431115242497069101315616440563396521098893093139041 : Int) = (312568291480230169954328787283487332116588370571158427068498567443893555468067059370622759423442227205302713205066749641191650390625 : Int) * 5707872032066689421257275411656365949256285481386443955412744821354960694475769003394073117730295019797381449611101525201 * 1416755298648118796445841 := rfl
  have hBridge15 : (q11EdgeS002G019082P05LogP5 * (q11EdgeS002G019082P05LogY ^ 2)) = N3.frac (312568291480230169954328787283487332116588370571158427068498567443893555468067059370622759423442227205302713205066749641191650390625) (8086657945435887278576738274569134438341534807130391552021916044787103518677290846011409359983431115242497069101315616440563396521098893093139041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8086657945435887278576738274569134438341534807130391552021916044787103518677290846011409359983431115242497069101315616440563396521098893093139041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8086657945435887278576738274569134438341534807130391552021916044787103518677290846011409359983431115242497069101315616440563396521098893093139041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (312568291480230169954328787283487332116588370571158427068498567443893555468067059370622759423442227205302713205066749641191650390625 : Int) * 8086657945435887278576738274569134438341534807130391552021916044787103518677290846011409359983431115242497069101315616440563396521098893093139041 = (312568291480230169954328787283487332116588370571158427068498567443893555468067059370622759423442227205302713205066749641191650390625 : Int) * 8086657945435887278576738274569134438341534807130391552021916044787103518677290846011409359983431115242497069101315616440563396521098893093139041 := rfl
  have hBridge19 : (q11EdgeS002G019082P05LogP5 * (q11EdgeS002G019082P05LogY ^ 2)) = q11EdgeS002G019082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P05LogY ^ 2) 5 q11EdgeS002G019082P05LogP5 q11EdgeS002G019082P05LogP6 q11EdgeS002G019082P05LogP5_exact hBridge19
def q11EdgeS002G019082P05LogPositive : QI := ⟨((58133414905 : Rat) / 68719476736), ((465067319241 : Rat) / 549755813888)⟩
theorem q11EdgeS002G019082P05LogPositive_exact : logPos q11EdgeS002G019082P05LogArgument q11EdgeS002G019082P05LogK = q11EdgeS002G019082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G019082P05LogArgument q11EdgeS002G019082P05LogK q11EdgeS002G019082P05LogDown q11EdgeS002G019082P05LogUp q11EdgeS002G019082P05LogY q11EdgeS002G019082P05LogH0 q11EdgeS002G019082P05LogP6 q11EdgeS002G019082P05LogPositive
    q11EdgeS002G019082P05LogDown_exact q11EdgeS002G019082P05LogUp_exact q11EdgeS002G019082P05LogY_exact q11EdgeS002G019082P05LogH0_exact q11EdgeS002G019082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082P05LogDown = N3.frac (640519489833) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G019082P05LogUp = N3.frac (1281038979667) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G019082P05LogY = N3.frac (90763675945) (1190275303721) := rfl
  have hBridge7 : q11EdgeS002G019082P05LogH0 = N3.frac (566178428928279818861191826760520713977246471905901425431614010948564622715703058585227690116239431303331790153243456554724) (565079331174602252704470265753980228976372262657257951585861737314141108753101131336013238655299206959940763511499050994899) := rfl
  have hBridge8 : q11EdgeS002G019082P05LogP6 = N3.frac (312568291480230169954328787283487332116588370571158427068498567443893555468067059370622759423442227205302713205066749641191650390625) (8086657945435887278576738274569134438341534807130391552021916044787103518677290846011409359983431115242497069101315616440563396521098893093139041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (640519489833 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 640519489832 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G019082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1190275303721 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1190275303720 rfl
  have hInt15 : (0 : Int) * 1190275303721 ≤ (90763675945 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90763675945 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G019082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1190275303721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (565079331174602252704470265753980228976372262657257951585861737314141108753101131336013238655299206959940763511499050994899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (672599972540309240019184139224732402109480619867127694848903892991102027009349140701601868145713121190373929368818167398956674446719179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (90763675945 : Int) * (566178428928279818861191826760520713977246471905901425431614010948564622715703058585227690116239431303331790153243456554724 : Int) * (672599972540309240019184139224732402109480619867127694848903892991102027009349140701601868145713121190373929368818167398956674446719179 : Int) = (51388435450295603125400513900574481202890830879461783510988595848057201479059258272274956229751235124846695600285730981424655294914180 : Int) * 1190275303721 * 565079331174602252704470265753980228976372262657257951585861737314141108753101131336013238655299206959940763511499050994899 := rfl
  have hBridge21 : (q11EdgeS002G019082P05LogY * q11EdgeS002G019082P05LogH0) = N3.frac (51388435450295603125400513900574481202890830879461783510988595848057201479059258272274956229751235124846695600285730981424655294914180) (672599972540309240019184139224732402109480619867127694848903892991102027009349140701601868145713121190373929368818167398956674446719179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (672599972540309240019184139224732402109480619867127694848903892991102027009349140701601868145713121190373929368818167398956674446719179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (672599972540309240019184139224732402109480619867127694848903892991102027009349140701601868145713121190373929368818167398956674446719179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (51388435450295603125400513900574481202890830879461783510988595848057201479059258272274956229751235124846695600285730981424655294914180 : Int) * (672599972540309240019184139224732402109480619867127694848903892991102027009349140701601868145713121190373929368818167398956674446719179 : Int) = (102776870900591206250801027801148962405781661758923567021977191696114402958118516544549912459502470249693391200571461962849310589828360 : Int) * 1 * 672599972540309240019184139224732402109480619867127694848903892991102027009349140701601868145713121190373929368818167398956674446719179 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G019082P05LogY * q11EdgeS002G019082P05LogH0)) = N3.frac (102776870900591206250801027801148962405781661758923567021977191696114402958118516544549912459502470249693391200571461962849310589828360) (672599972540309240019184139224732402109480619867127694848903892991102027009349140701601868145713121190373929368818167398956674446719179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1190275303721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (8086657945435887278576738274569134438341534807130391552021916044787103518677290846011409359983431115242497069101315616440563396521098893093139041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9625349242091538576241047286368301984009051090086419961032538691857332679477480157921683317385540694222944951491020769879471937738506339761112981167557671561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (90763675945 : Int) * (312568291480230169954328787283487332116588370571158427068498567443893555468067059370622759423442227205302713205066749641191650390625 : Int) * (9625349242091538576241047286368301984009051090086419961032538691857332679477480157921683317385540694222944951491020769879471937738506339761112981167557671561 : Int) = (28369847118593915519746973498983281061742617825476198037701120293174281637577521372244279789151005346491158446973950796527563979694420166015625 : Int) * 1190275303721 * 8086657945435887278576738274569134438341534807130391552021916044787103518677290846011409359983431115242497069101315616440563396521098893093139041 := rfl
  have hBridge31 : (q11EdgeS002G019082P05LogY * q11EdgeS002G019082P05LogP6) = N3.frac (28369847118593915519746973498983281061742617825476198037701120293174281637577521372244279789151005346491158446973950796527563979694420166015625) (9625349242091538576241047286368301984009051090086419961032538691857332679477480157921683317385540694222944951491020769879471937738506339761112981167557671561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1190275303721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1190275303721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1416755298648118796445841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (90763675945 : Int) * (90763675945 : Int) * (1416755298648118796445841 : Int) = (8238044871048971643025 : Int) * 1190275303721 * 1190275303721 := rfl
  have hBridge36 : (q11EdgeS002G019082P05LogY * q11EdgeS002G019082P05LogY) = N3.frac (8238044871048971643025) (1416755298648118796445841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G019082P05LogY ^ 2) = (q11EdgeS002G019082P05LogY * q11EdgeS002G019082P05LogY) := pow_two q11EdgeS002G019082P05LogY
  have hBridge38 : (q11EdgeS002G019082P05LogY ^ 2) = N3.frac (8238044871048971643025) (1416755298648118796445841) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1416755298648118796445841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1416755298648118796445841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1416755298648118796445841 - (8238044871048971643025 : Int) * 1) * (1416755298648118796445841 : Int) = (1408517253777069824802816 : Int) * 1 * 1416755298648118796445841 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G019082P05LogY ^ 2)) = N3.frac (1408517253777069824802816) (1416755298648118796445841) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (9625349242091538576241047286368301984009051090086419961032538691857332679477480157921683317385540694222944951491020769879471937738506339761112981167557671561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1416755298648118796445841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9569380466798070155016321865496885971773057434567050786790757332907519421346145155845186909650006960855346301540880342339998091581566864060539983389614145536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1408517253777069824802816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (28369847118593915519746973498983281061742617825476198037701120293174281637577521372244279789151005346491158446973950796527563979694420166015625 : Int) * 1416755298648118796445841 * (9569380466798070155016321865496885971773057434567050786790757332907519421346145155845186909650006960855346301540880342339998091581566864060539983389614145536 : Int) = (28369847118593915519746973498983281061742617825476198037701120293174281637577521372244279789151005346491158446973950796527563979694420166015625 : Int) * 9625349242091538576241047286368301984009051090086419961032538691857332679477480157921683317385540694222944951491020769879471937738506339761112981167557671561 * (1408517253777069824802816 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G019082P05LogY * q11EdgeS002G019082P05LogP6) / ((1 : Rat) - (q11EdgeS002G019082P05LogY ^ 2))) = N3.frac (28369847118593915519746973498983281061742617825476198037701120293174281637577521372244279789151005346491158446973950796527563979694420166015625) (9569380466798070155016321865496885971773057434567050786790757332907519421346145155845186909650006960855346301540880342339998091581566864060539983389614145536) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (9569380466798070155016321865496885971773057434567050786790757332907519421346145155845186909650006960855346301540880342339998091581566864060539983389614145536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4784690233399035077508160932748442985886528717283525393395378666453759710673072577922593454825003480427673150770440171169999045790783432030269991694807072768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (28369847118593915519746973498983281061742617825476198037701120293174281637577521372244279789151005346491158446973950796527563979694420166015625 : Int) * (4784690233399035077508160932748442985886528717283525393395378666453759710673072577922593454825003480427673150770440171169999045790783432030269991694807072768 : Int) = (28369847118593915519746973498983281061742617825476198037701120293174281637577521372244279789151005346491158446973950796527563979694420166015625 : Int) * 1 * 9569380466798070155016321865496885971773057434567050786790757332907519421346145155845186909650006960855346301540880342339998091581566864060539983389614145536 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G019082P05LogY * q11EdgeS002G019082P05LogP6) / ((1 : Rat) - (q11EdgeS002G019082P05LogY ^ 2)))) = N3.frac (28369847118593915519746973498983281061742617825476198037701120293174281637577521372244279789151005346491158446973950796527563979694420166015625) (4784690233399035077508160932748442985886528717283525393395378666453759710673072577922593454825003480427673150770440171169999045790783432030269991694807072768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS002G019082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G019082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS002G019082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G019082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1281038979667 : Int) * 549755813888 - (640519489833 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS002G019082P05LogUp - q11EdgeS002G019082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1281038979666 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (640519489833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1281038979666 : Int) = (1 : Int) * 1099511627776 * (640519489833 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G019082P05LogUp - q11EdgeS002G019082P05LogDown) / q11EdgeS002G019082P05LogDown) = N3.frac (1) (1281038979666) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (672599972540309240019184139224732402109480619867127694848903892991102027009349140701601868145713121190373929368818167398956674446719179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (4784690233399035077508160932748442985886528717283525393395378666453759710673072577922593454825003480427673150770440171169999045790783432030269991694807072768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (157894777702168157557769310780698618534255447670356337982047495992974070452211395071445584009225114854113213975424525648609968511095853256998909725928633401344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((102776870900591206250801027801148962405781661758923567021977191696114402958118516544549912459502470249693391200571461962849310589828360 : Int) * 4784690233399035077508160932748442985886528717283525393395378666453759710673072577922593454825003480427673150770440171169999045790783432030269991694807072768 - (28369847118593915519746973498983281061742617825476198037701120293174281637577521372244279789151005346491158446973950796527563979694420166015625 : Int) * 672599972540309240019184139224732402109480619867127694848903892991102027009349140701601868145713121190373929368818167398956674446719179) * (157894777702168157557769310780698618534255447670356337982047495992974070452211395071445584009225114854113213975424525648609968511095853256998909725928633401344 : Int) = (24127165992115924956518209609827456873456677999742420618103589601854334612019273363873045002876092064627413628767849515817177059940521006125532088449902261335 : Int) * 672599972540309240019184139224732402109480619867127694848903892991102027009349140701601868145713121190373929368818167398956674446719179 * 4784690233399035077508160932748442985886528717283525393395378666453759710673072577922593454825003480427673150770440171169999045790783432030269991694807072768 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G019082P05LogY * q11EdgeS002G019082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G019082P05LogY * q11EdgeS002G019082P05LogP6) / ((1 : Rat) - (q11EdgeS002G019082P05LogY ^ 2))))) = N3.frac (24127165992115924956518209609827456873456677999742420618103589601854334612019273363873045002876092064627413628767849515817177059940521006125532088449902261335) (157894777702168157557769310780698618534255447670356337982047495992974070452211395071445584009225114854113213975424525648609968511095853256998909725928633401344) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G019082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (157894777702168157557769310780698618534255447670356337982047495992974070452211395071445584009225114854113213975424525648609968511095853256998909725928633401344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (75290097094616011408695845976208981768729900202921074858688114162909541345697114501688758854496533801132781017029059242539390807674337986468748915638272000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((24127165992115924956518209609827456873456677999742420618103589601854334612019273363873045002876092064627413628767849515817177059940521006125532088449902261335 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 157894777702168157557769310780698618534255447670356337982047495992974070452211395071445584009225114854113213975424525648609968511095853256998909725928633401344) * (75290097094616011408695845976208981768729900202921074858688114162909541345697114501688758854496533801132781017029059242539390807674337986468748915638272000000000000000000000 : Int) = (63691847792393256859422052251559375056160305375421335003367535383916008898766927794901331332920742402294122512800090401938563490646730344202201832670111232780056527850879299 : Int) * 157894777702168157557769310780698618534255447670356337982047495992974070452211395071445584009225114854113213975424525648609968511095853256998909725928633401344 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G019082P05LogY * q11EdgeS002G019082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G019082P05LogY * q11EdgeS002G019082P05LogP6) / ((1 : Rat) - (q11EdgeS002G019082P05LogY ^ 2))))) + ((q11EdgeS002G019082P05LogK : Rat) * L2.lo)) = N3.frac (63691847792393256859422052251559375056160305375421335003367535383916008898766927794901331332920742402294122512800090401938563490646730344202201832670111232780056527850879299) (75290097094616011408695845976208981768729900202921074858688114162909541345697114501688758854496533801132781017029059242539390807674337986468748915638272000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (672599972540309240019184139224732402109480619867127694848903892991102027009349140701601868145713121190373929368818167398956674446719179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (4784690233399035077508160932748442985886528717283525393395378666453759710673072577922593454825003480427673150770440171169999045790783432030269991694807072768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (157894777702168157557769310780698618534255447670356337982047495992974070452211395071445584009225114854113213975424525648609968511095853256998909725928633401344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((102776870900591206250801027801148962405781661758923567021977191696114402958118516544549912459502470249693391200571461962849310589828360 : Int) * 4784690233399035077508160932748442985886528717283525393395378666453759710673072577922593454825003480427673150770440171169999045790783432030269991694807072768 + (28369847118593915519746973498983281061742617825476198037701120293174281637577521372244279789151005346491158446973950796527563979694420166015625 : Int) * 672599972540309240019184139224732402109480619867127694848903892991102027009349140701601868145713121190373929368818167398956674446719179) * (157894777702168157557769310780698618534255447670356337982047495992974070452211395071445584009225114854113213975424525648609968511095853256998909725928633401344 : Int) = (24127165992117797366428036808251760173707610896292495630880071030924822885958622866461125119286660187093497595120717932274677340693091825348191920180859292585 : Int) * 672599972540309240019184139224732402109480619867127694848903892991102027009349140701601868145713121190373929368818167398956674446719179 * 4784690233399035077508160932748442985886528717283525393395378666453759710673072577922593454825003480427673150770440171169999045790783432030269991694807072768 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G019082P05LogY * q11EdgeS002G019082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G019082P05LogY * q11EdgeS002G019082P05LogP6) / ((1 : Rat) - (q11EdgeS002G019082P05LogY ^ 2))))) = N3.frac (24127165992117797366428036808251760173707610896292495630880071030924822885958622866461125119286660187093497595120717932274677340693091825348191920180859292585) (157894777702168157557769310780698618534255447670356337982047495992974070452211395071445584009225114854113213975424525648609968511095853256998909725928633401344) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (157894777702168157557769310780698618534255447670356337982047495992974070452211395071445584009225114854113213975424525648609968511095853256998909725928633401344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1281038979666 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (157894777702168157557769310780698618534255447670356337982047495992974070452211395071445584009225114854113213975424525648609968511095853256998909725928633401344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((24127165992117797366428036808251760173707610896292495630880071030924822885958622866461125119286660187093497595120717932274677340693091825348191920180859292585 : Int) * 1281038979666 + (1 : Int) * 157894777702168157557769310780698618534255447670356337982047495992974070452211395071445584009225114854113213975424525648609968511095853256998909725928633401344) * (157894777702168157557769310780698618534255447670356337982047495992974070452211395071445584009225114854113213975424525648609968511095853256998909725928633401344 : Int) = (24127165992241052614869684860629744612772022051979396566298742873690984374250627850994648884430514374549426854560109531918414426608789843535693904961700678569 : Int) * 157894777702168157557769310780698618534255447670356337982047495992974070452211395071445584009225114854113213975424525648609968511095853256998909725928633401344 * 1281038979666 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G019082P05LogY * q11EdgeS002G019082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G019082P05LogY * q11EdgeS002G019082P05LogP6) / ((1 : Rat) - (q11EdgeS002G019082P05LogY ^ 2))))) + ((q11EdgeS002G019082P05LogUp - q11EdgeS002G019082P05LogDown) / q11EdgeS002G019082P05LogDown)) = N3.frac (24127165992241052614869684860629744612772022051979396566298742873690984374250627850994648884430514374549426854560109531918414426608789843535693904961700678569) (157894777702168157557769310780698618534255447670356337982047495992974070452211395071445584009225114854113213975424525648609968511095853256998909725928633401344) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G019082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (157894777702168157557769310780698618534255447670356337982047495992974070452211395071445584009225114854113213975424525648609968511095853256998909725928633401344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (75290097094616011408695845976208981768729900202921074858688114162909541345697114501688758854496533801132781017029059242539390807674337986468748915638272000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((24127165992241052614869684860629744612772022051979396566298742873690984374250627850994648884430514374549426854560109531918414426608789843535693904961700678569 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 157894777702168157557769310780698618534255447670356337982047495992974070452211395071445584009225114854113213975424525648609968511095853256998909725928633401344) * (75290097094616011408695845976208981768729900202921074858688114162909541345697114501688758854496533801132781017029059242539390807674337986468748915638272000000000000000000000 : Int) = (63691847792452922376518271327956534583401589442106856399398633139113059994831210204147097949745194661831561291582689436703497353639824484759858971982328120488243111239173821 : Int) * 157894777702168157557769310780698618534255447670356337982047495992974070452211395071445584009225114854113213975424525648609968511095853256998909725928633401344 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G019082P05LogY * q11EdgeS002G019082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G019082P05LogY * q11EdgeS002G019082P05LogP6) / ((1 : Rat) - (q11EdgeS002G019082P05LogY ^ 2))))) + ((q11EdgeS002G019082P05LogUp - q11EdgeS002G019082P05LogDown) / q11EdgeS002G019082P05LogDown)) + ((q11EdgeS002G019082P05LogK : Rat) * L2.hi)) = N3.frac (63691847792452922376518271327956534583401589442106856399398633139113059994831210204147097949745194661831561291582689436703497353639824484759858971982328120488243111239173821) (75290097094616011408695845976208981768729900202921074858688114162909541345697114501688758854496533801132781017029059242539390807674337986468748915638272000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (75290097094616011408695845976208981768729900202921074858688114162909541345697114501688758854496533801132781017029059242539390807674337986468748915638272000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (930134638480 : Int) * 75290097094616011408695845976208981768729900202921074858688114162909541345697114501688758854496533801132781017029059242539390807674337986468748915638272000000000000000000000 ≤ (63691847792393256859422052251559375056160305375421335003367535383916008898766927794901331332920742402294122512800090401938563490646730344202201832670111232780056527850879299 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50779834182352048343670363925612085716282227732759117571933969025927678399182020562164865611055795015064051301545143492505459108454796657308232805075442726614977036391809024 rfl
  have hInt114 : (63691847792393256859422052251559375056160305375421335003367535383916008898766927794901331332920742402294122512800090401938563490646730344202201832670111232780056527850879299 : Int) * 1099511627776 < ((930134638480 : Int)+1) * 75290097094616011408695845976208981768729900202921074858688114162909541345697114501688758854496533801132781017029059242539390807674337986468748915638272000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24510262912263963065025482050596896052447672470161957286754145136981862946515093939523893243440738786068729715483915750033931699219541329160516110562829273385022963608190975 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G019082P05LogY * q11EdgeS002G019082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G019082P05LogY * q11EdgeS002G019082P05LogP6) / ((1 : Rat) - (q11EdgeS002G019082P05LogY ^ 2))))) + ((q11EdgeS002G019082P05LogK : Rat) * L2.lo))) = N3.frac (930134638480) 1099511627776 := root129_rdn_cert (930134638480 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (75290097094616011408695845976208981768729900202921074858688114162909541345697114501688758854496533801132781017029059242539390807674337986468748915638272000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((930134638482 : Int)-1) * 75290097094616011408695845976208981768729900202921074858688114162909541345697114501688758854496533801132781017029059242539390807674337986468748915638272000000000000000000000 < (63691847792452922376518271327956534583401589442106856399398633139113059994831210204147097949745194661831561291582689436703497353639824484759858971982328120488243111239173821 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41092666912296630439518691209213962817362890771266281446135069131702235976660751362130078680169793687132306622834929474486774232137800296922675176622007109002648385115652095 rfl
  have hInt118 : (63691847792452922376518271327956534583401589442106856399398633139113059994831210204147097949745194661831561291582689436703497353639824484759858971982328120488243111239173821 : Int) * 1099511627776 ≤ (930134638482 : Int) * 75290097094616011408695845976208981768729900202921074858688114162909541345697114501688758854496533801132781017029059242539390807674337986468748915638272000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34197430182319380969177154766995018951367009431654793412553045031207305369036363139558680174326740114000474394194129768052616575536537689546073739016264890997351614884347904 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G019082P05LogY * q11EdgeS002G019082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G019082P05LogY * q11EdgeS002G019082P05LogP6) / ((1 : Rat) - (q11EdgeS002G019082P05LogY ^ 2))))) + ((q11EdgeS002G019082P05LogUp - q11EdgeS002G019082P05LogDown) / q11EdgeS002G019082P05LogDown)) + ((q11EdgeS002G019082P05LogK : Rat) * L2.hi))) = N3.frac (930134638482) 1099511627776 := root129_rup_cert (930134638482 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G019082P05LogPositive.lo = N3.frac (58133414905) (68719476736) := rfl
  have hBridge121 : q11EdgeS002G019082P05LogPositive.hi = N3.frac (465067319241) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (930134638480 : Int) * 68719476736 = (58133414905 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G019082P05LogY * q11EdgeS002G019082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G019082P05LogY * q11EdgeS002G019082P05LogP6) / ((1 : Rat) - (q11EdgeS002G019082P05LogY ^ 2))))) + ((q11EdgeS002G019082P05LogK : Rat) * L2.lo))) = q11EdgeS002G019082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (930134638482 : Int) * 549755813888 = (465067319241 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G019082P05LogY * q11EdgeS002G019082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G019082P05LogY * q11EdgeS002G019082P05LogP6) / ((1 : Rat) - (q11EdgeS002G019082P05LogY ^ 2))))) + ((q11EdgeS002G019082P05LogUp - q11EdgeS002G019082P05LogDown) / q11EdgeS002G019082P05LogDown)) + ((q11EdgeS002G019082P05LogK : Rat) * L2.hi))) = q11EdgeS002G019082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G019082P05LogValue : QI := ⟨((58133414905 : Rat) / 68719476736), ((465067319241 : Rat) / 549755813888)⟩
theorem q11EdgeS002G019082P05LogValue_exact : logI q11EdgeS002G019082P05LogArgument = q11EdgeS002G019082P05LogValue := by
  refine q11LogI082_exact q11EdgeS002G019082P05LogArgument q11EdgeS002G019082P05LogK q11EdgeS002G019082P05LogPositive q11EdgeS002G019082P05LogValue q11EdgeS002G019082P05LogK_exact q11EdgeS002G019082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082P05LogArgument = N3.frac (920907866575916279520741101450916030597929) (395206127012035022258125762820349006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (395206127012035022258125762820349006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 395206127012035022258125762820349006249999 rfl
  have hInt7 : (0 : Int) * 395206127012035022258125762820349006250000 < (920907866575916279520741101450916030597929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 920907866575916279520741101450916030597928 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G019082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G019082P05LogPositive.lo = N3.frac (58133414905) (68719476736) := rfl
  have hBridge10 : q11EdgeS002G019082P05LogPositive.hi = N3.frac (465067319241) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G019082P05LogValue.lo = N3.frac (58133414905) (68719476736) := rfl
  have hBridge12 : q11EdgeS002G019082P05LogValue.hi = N3.frac (465067319241) (549755813888) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (58133414905 : Int) * 68719476736 = (58133414905 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS002G019082P05LogPositive.lo = q11EdgeS002G019082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (465067319241 : Int) * 549755813888 = (465067319241 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G019082P05LogPositive.hi = q11EdgeS002G019082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G019082P05AtanMagnitude : Rat := ((953378694725610308173 : Rat) / 109439165837500000000)
def q11EdgeS002G019082P05AtanReduced : Rat := ((109439165837500000000 : Rat) / 953378694725610308173)
def q11EdgeS002G019082P05AtanRatio : Rat := ((109439165837500000000 : Rat) / 953378694725610308173)
def q11EdgeS002G019082P05AtanDown : Rat := ((126213891749 : Rat) / 1099511627776)
def q11EdgeS002G019082P05AtanUp : Rat := ((63106945875 : Rat) / 549755813888)
def q11EdgeS002G019082P05AtanIndex : Nat := 0
theorem q11EdgeS002G019082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G019082P05AtanArgument = q11EdgeS002G019082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS002G019082P05AtanArgument = N3.frac (953378694725610308173) (109439165837500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (109439165837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 109439165837499999999 rfl
  have hInt5 : (0 : Int) * 109439165837500000000 ≤ (953378694725610308173 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 953378694725610308173 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G019082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G019082P05AtanMagnitude = N3.frac (953378694725610308173) (109439165837500000000) := rfl
  have hInt8 : (109439165837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (109439165837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (953378694725610308173 : Int) * 109439165837500000000 = (953378694725610308173 : Int) * 109439165837500000000 := rfl
  have hBridge11 : q11EdgeS002G019082P05AtanArgument = q11EdgeS002G019082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G019082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS002G019082P05AtanMagnitude = q11EdgeS002G019082P05AtanReduced := by
  have hBridge1 : q11EdgeS002G019082P05AtanMagnitude = N3.frac (953378694725610308173) (109439165837500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (109439165837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 109439165837499999999 rfl
  have hInt5 : (1 : Int) * 109439165837500000000 < (953378694725610308173 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 843939528888110308172 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G019082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (109439165837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (953378694725610308173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (953378694725610308173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 109439165837500000000 * (953378694725610308173 : Int) = (109439165837500000000 : Int) * 1 * (953378694725610308173 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G019082P05AtanMagnitude) = N3.frac (109439165837500000000) (953378694725610308173) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G019082P05AtanReduced = N3.frac (109439165837500000000) (953378694725610308173) := rfl
  have hInt14 : (953378694725610308173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (953378694725610308173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (109439165837500000000 : Int) * 953378694725610308173 = (109439165837500000000 : Int) * 953378694725610308173 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G019082P05AtanMagnitude) = q11EdgeS002G019082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G019082P05AtanIndex_exact : atIdx q11EdgeS002G019082P05AtanReduced = q11EdgeS002G019082P05AtanIndex := by
  have hBridge1 : q11EdgeS002G019082P05AtanReduced = N3.frac (109439165837500000000) (953378694725610308173) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (953378694725610308173 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 953378694725610308172 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (109439165837500000000 : Int) * 8 < (1 : Int) * 953378694725610308173 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 77865368025610308172 rfl
  have hBridge13 : q11EdgeS002G019082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G019082P05AtanIndex]
theorem q11EdgeS002G019082P05AtanRatio_exact : (q11EdgeS002G019082P05AtanReduced - (q11EdgeS002G019082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS002G019082P05AtanReduced * ((q11EdgeS002G019082P05AtanIndex : Rat) / 4)) = q11EdgeS002G019082P05AtanRatio := by
  have hBridge1 : q11EdgeS002G019082P05AtanReduced = N3.frac (109439165837500000000) (953378694725610308173) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G019082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G019082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G019082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G019082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (953378694725610308173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (953378694725610308173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((109439165837500000000 : Int) * 1 - (0 : Int) * 953378694725610308173) * (953378694725610308173 : Int) = (109439165837500000000 : Int) * 953378694725610308173 * 1 := rfl
  have hBridge16 : (q11EdgeS002G019082P05AtanReduced - ((q11EdgeS002G019082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (109439165837500000000) (953378694725610308173) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (953378694725610308173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (109439165837500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 953378694725610308173 * 1 := rfl
  have hBridge22 : (q11EdgeS002G019082P05AtanReduced * ((q11EdgeS002G019082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G019082P05AtanReduced * ((q11EdgeS002G019082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (953378694725610308173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (953378694725610308173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (109439165837500000000 : Int) * 1 * (953378694725610308173 : Int) = (109439165837500000000 : Int) * 953378694725610308173 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G019082P05AtanReduced - ((q11EdgeS002G019082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G019082P05AtanReduced * ((q11EdgeS002G019082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (109439165837500000000) (953378694725610308173) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G019082P05AtanRatio = N3.frac (109439165837500000000) (953378694725610308173) := rfl
  have hInt35 : (953378694725610308173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (953378694725610308173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (109439165837500000000 : Int) * 953378694725610308173 = (109439165837500000000 : Int) * 953378694725610308173 := rfl
  have hBridge38 : ((q11EdgeS002G019082P05AtanReduced - ((q11EdgeS002G019082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G019082P05AtanReduced * ((q11EdgeS002G019082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G019082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G019082P05AtanDown_exact : rdn q11EdgeS002G019082P05AtanRatio = q11EdgeS002G019082P05AtanDown := by
  have hBridge1 : q11EdgeS002G019082P05AtanRatio = N3.frac (109439165837500000000) (953378694725610308173) := rfl
  have hInt2 : 0 < (953378694725610308173 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (126213891749 : Int) * 953378694725610308173 ≤ (109439165837500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 536138608694448035423 rfl
  have hInt4 : (109439165837500000000 : Int) * 1099511627776 < ((126213891749 : Int)+1) * 953378694725610308173 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 417240086031162272749 rfl
  have hBridge5 : (rdn q11EdgeS002G019082P05AtanRatio) = N3.frac (126213891749) 1099511627776 := root129_rdn_cert (126213891749 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G019082P05AtanDown = N3.frac (126213891749) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (126213891749 : Int) * 1099511627776 = (126213891749 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G019082P05AtanRatio) = q11EdgeS002G019082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G019082P05AtanUp_exact : rup q11EdgeS002G019082P05AtanRatio = q11EdgeS002G019082P05AtanUp := by
  have hBridge1 : q11EdgeS002G019082P05AtanRatio = N3.frac (109439165837500000000) (953378694725610308173) := rfl
  have hInt2 : 0 < (953378694725610308173 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((126213891750 : Int)-1) * 953378694725610308173 < (109439165837500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 536138608694448035422 rfl
  have hInt4 : (109439165837500000000 : Int) * 1099511627776 ≤ (126213891750 : Int) * 953378694725610308173 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 417240086031162272750 rfl
  have hBridge5 : (rup q11EdgeS002G019082P05AtanRatio) = N3.frac (126213891750) 1099511627776 := root129_rup_cert (126213891750 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G019082P05AtanUp = N3.frac (63106945875) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (126213891750 : Int) * 549755813888 = (63106945875 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G019082P05AtanRatio) = q11EdgeS002G019082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G019082P05AtanH0 : Rat := ((809863948449156030732116278419636377097318701579039898962792550497528942335035531926063104296204826950243051819004771466423 : Rat) / (315 * 2 ^ 400))
def q11EdgeS002G019082P05AtanH1 : Rat := ((222521974872955804150675781173741010843272971863070324018603560375469824782268867392040110838204017 : Rat) / (315 * 2 ^ 320))
def q11EdgeS002G019082P05AtanH2 : Rat := ((110274312722943197977911667633251389252472771525295929615894291441329959463 : Rat) / (315 * 2 ^ 240))
def q11EdgeS002G019082P05AtanH3 : Rat := ((13020161241849204322926100852984195489058233502285 : Rat) / (63 * 2 ^ 160))
def q11EdgeS002G019082P05AtanH4 : Rat := ((1195892227047915119023357 : Rat) / (9 * 2 ^ 80))
def q11EdgeS002G019082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G019082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G019082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G019082P05AtanP1 : Rat := ((15929946470428290279001 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G019082P05AtanP2 : Rat := ((253763194550710743336398022716026754421558001 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G019082P05AtanP3 : Rat := ((4042434105357702151197038651586544219770686604375596056617393837001 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G019082P05AtanP4 : Rat := ((64395758908581870701599480225535067563447935138032324182287530436818174335228656207116001 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G019082P05AtanP5 : Rat := ((1025820992336314901438378724028635702396309931872145486763332097577197639876508463878133667880542492509861395001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G019082P05AtanP6 : Rat := ((16341273496159125775989502069324306526227394707945329673186362366023905552370873773399026466021904059322196985941740086078817356674001 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G019082P05AtanH6_exact : hsum (-q11EdgeS002G019082P05AtanDown ^ 2) 6 0 = q11EdgeS002G019082P05AtanH6 := by
  have hBridge1 : q11EdgeS002G019082P05AtanDown = N3.frac (126213891749) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (126213891749 : Int) * (126213891749 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15929946470428290279001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G019082P05AtanDown * q11EdgeS002G019082P05AtanDown) = N3.frac (15929946470428290279001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P05AtanDown ^ 2) = (q11EdgeS002G019082P05AtanDown * q11EdgeS002G019082P05AtanDown) := pow_two q11EdgeS002G019082P05AtanDown
  have hBridge8 : (q11EdgeS002G019082P05AtanDown ^ 2) = N3.frac (15929946470428290279001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082P05AtanDown ^ 2)) = N3.frac (-15929946470428290279001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15929946470428290279001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G019082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G019082P05AtanH5_exact : hsum (-q11EdgeS002G019082P05AtanDown ^ 2) 5 1 = q11EdgeS002G019082P05AtanH5 := by
  have hBridge1 : q11EdgeS002G019082P05AtanDown = N3.frac (126213891749) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (126213891749 : Int) * (126213891749 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15929946470428290279001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G019082P05AtanDown * q11EdgeS002G019082P05AtanDown) = N3.frac (15929946470428290279001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P05AtanDown ^ 2) = (q11EdgeS002G019082P05AtanDown * q11EdgeS002G019082P05AtanDown) := pow_two q11EdgeS002G019082P05AtanDown
  have hBridge8 : (q11EdgeS002G019082P05AtanDown ^ 2) = N3.frac (15929946470428290279001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082P05AtanDown ^ 2)) = N3.frac (-15929946470428290279001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15929946470428290279001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-15929946470428290279001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G019082P05AtanDown ^ 2)) * q11EdgeS002G019082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G019082P05AtanDown ^ 2)) * q11EdgeS002G019082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G019082P05AtanDown ^ 2)) * q11EdgeS002G019082P05AtanH6)) = q11EdgeS002G019082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082P05AtanDown ^ 2) 5 0 q11EdgeS002G019082P05AtanH6 q11EdgeS002G019082P05AtanH5 q11EdgeS002G019082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d6a3d51973d2a73e : q11EdgeS002G019082P05AtanH4 = N3.frac (1195892227047915119023357) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G019082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P05AtanH4_exact : hsum (-q11EdgeS002G019082P05AtanDown ^ 2) 4 2 = q11EdgeS002G019082P05AtanH4 := by
  have hBridge1 : q11EdgeS002G019082P05AtanDown = N3.frac (126213891749) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (126213891749 : Int) * (126213891749 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15929946470428290279001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G019082P05AtanDown * q11EdgeS002G019082P05AtanDown) = N3.frac (15929946470428290279001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P05AtanDown ^ 2) = (q11EdgeS002G019082P05AtanDown * q11EdgeS002G019082P05AtanDown) := pow_two q11EdgeS002G019082P05AtanDown
  have hBridge8 : (q11EdgeS002G019082P05AtanDown ^ 2) = N3.frac (15929946470428290279001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082P05AtanDown ^ 2)) = N3.frac (-15929946470428290279001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15929946470428290279001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082P05AtanH4 = N3.frac (1195892227047915119023357) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d6a3d51973d2a73e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-15929946470428290279001 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-1448176951857117298091 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G019082P05AtanDown ^ 2)) * q11EdgeS002G019082P05AtanH5) = N3.frac (-1448176951857117298091) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-1448176951857117298091 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1195892227047915119023357 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G019082P05AtanDown ^ 2)) * q11EdgeS002G019082P05AtanH5)) = N3.frac (1195892227047915119023357) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1195892227047915119023357 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1195892227047915119023357 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G019082P05AtanDown ^ 2)) * q11EdgeS002G019082P05AtanH5)) = q11EdgeS002G019082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082P05AtanDown ^ 2) 4 1 q11EdgeS002G019082P05AtanH5 q11EdgeS002G019082P05AtanH4 q11EdgeS002G019082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f24b87bfb97af421 : q11EdgeS002G019082P05AtanH3 = N3.frac (13020161241849204322926100852984195489058233502285) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G019082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P05AtanH3_exact : hsum (-q11EdgeS002G019082P05AtanDown ^ 2) 3 3 = q11EdgeS002G019082P05AtanH3 := by
  have hBridge1 : q11EdgeS002G019082P05AtanDown = N3.frac (126213891749) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (126213891749 : Int) * (126213891749 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15929946470428290279001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G019082P05AtanDown * q11EdgeS002G019082P05AtanDown) = N3.frac (15929946470428290279001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P05AtanDown ^ 2) = (q11EdgeS002G019082P05AtanDown * q11EdgeS002G019082P05AtanDown) := pow_two q11EdgeS002G019082P05AtanDown
  have hBridge8 : (q11EdgeS002G019082P05AtanDown ^ 2) = N3.frac (15929946470428290279001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082P05AtanDown ^ 2)) = N3.frac (-15929946470428290279001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15929946470428290279001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082P05AtanH3 = N3.frac (13020161241849204322926100852984195489058233502285) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f24b87bfb97af421
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082P05AtanH4 = N3.frac (1195892227047915119023357) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d6a3d51973d2a73e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-15929946470428290279001 : Int) * (1195892227047915119023357 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-19050499161274562986723234494621669692165626357 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G019082P05AtanDown ^ 2)) * q11EdgeS002G019082P05AtanH4) = N3.frac (-19050499161274562986723234494621669692165626357) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-19050499161274562986723234494621669692165626357 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13020161241849204322926100852984195489058233502285 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G019082P05AtanDown ^ 2)) * q11EdgeS002G019082P05AtanH4)) = N3.frac (13020161241849204322926100852984195489058233502285) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13020161241849204322926100852984195489058233502285 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13020161241849204322926100852984195489058233502285 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G019082P05AtanDown ^ 2)) * q11EdgeS002G019082P05AtanH4)) = q11EdgeS002G019082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082P05AtanDown ^ 2) 3 2 q11EdgeS002G019082P05AtanH4 q11EdgeS002G019082P05AtanH3 q11EdgeS002G019082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9f13c8d2066d2d80 : q11EdgeS002G019082P05AtanH2 = N3.frac (110274312722943197977911667633251389252472771525295929615894291441329959463) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G019082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P05AtanH2_exact : hsum (-q11EdgeS002G019082P05AtanDown ^ 2) 2 4 = q11EdgeS002G019082P05AtanH2 := by
  have hBridge1 : q11EdgeS002G019082P05AtanDown = N3.frac (126213891749) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (126213891749 : Int) * (126213891749 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15929946470428290279001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G019082P05AtanDown * q11EdgeS002G019082P05AtanDown) = N3.frac (15929946470428290279001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P05AtanDown ^ 2) = (q11EdgeS002G019082P05AtanDown * q11EdgeS002G019082P05AtanDown) := pow_two q11EdgeS002G019082P05AtanDown
  have hBridge8 : (q11EdgeS002G019082P05AtanDown ^ 2) = N3.frac (15929946470428290279001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082P05AtanDown ^ 2)) = N3.frac (-15929946470428290279001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15929946470428290279001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082P05AtanH2 = N3.frac (110274312722943197977911667633251389252472771525295929615894291441329959463) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9f13c8d2066d2d80
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082P05AtanH3 = N3.frac (13020161241849204322926100852984195489058233502285) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f24b87bfb97af421
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-15929946470428290279001 : Int) * (13020161241849204322926100852984195489058233502285 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-207410471619002957167214982710495448931742795573612949153379848021017285 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G019082P05AtanDown ^ 2)) * q11EdgeS002G019082P05AtanH3) = N3.frac (-207410471619002957167214982710495448931742795573612949153379848021017285) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-207410471619002957167214982710495448931742795573612949153379848021017285 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (110274312722943197977911667633251389252472771525295929615894291441329959463 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G019082P05AtanDown ^ 2)) * q11EdgeS002G019082P05AtanH3)) = N3.frac (110274312722943197977911667633251389252472771525295929615894291441329959463) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (110274312722943197977911667633251389252472771525295929615894291441329959463 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (110274312722943197977911667633251389252472771525295929615894291441329959463 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G019082P05AtanDown ^ 2)) * q11EdgeS002G019082P05AtanH3)) = q11EdgeS002G019082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082P05AtanDown ^ 2) 2 3 q11EdgeS002G019082P05AtanH3 q11EdgeS002G019082P05AtanH2 q11EdgeS002G019082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_eedcb78e785d24e9 : q11EdgeS002G019082P05AtanH1 = N3.frac (222521974872955804150675781173741010843272971863070324018603560375469824782268867392040110838204017) (((315 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G019082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P05AtanH1_exact : hsum (-q11EdgeS002G019082P05AtanDown ^ 2) 1 5 = q11EdgeS002G019082P05AtanH1 := by
  have hBridge1 : q11EdgeS002G019082P05AtanDown = N3.frac (126213891749) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (126213891749 : Int) * (126213891749 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15929946470428290279001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G019082P05AtanDown * q11EdgeS002G019082P05AtanDown) = N3.frac (15929946470428290279001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P05AtanDown ^ 2) = (q11EdgeS002G019082P05AtanDown * q11EdgeS002G019082P05AtanDown) := pow_two q11EdgeS002G019082P05AtanDown
  have hBridge8 : (q11EdgeS002G019082P05AtanDown ^ 2) = N3.frac (15929946470428290279001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082P05AtanDown ^ 2)) = N3.frac (-15929946470428290279001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15929946470428290279001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082P05AtanH1 = N3.frac (222521974872955804150675781173741010843272971863070324018603560375469824782268867392040110838204017) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_eedcb78e785d24e9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082P05AtanH2 = N3.frac (110274312722943197977911667633251389252472771525295929615894291441329959463) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9f13c8d2066d2d80
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-15929946470428290279001 : Int) * (110274312722943197977911667633251389252472771525295929615894291441329959463 : Int) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (-1756663898739754500801497974061961190011002984378216825835808445863246424698390360370908290136463 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G019082P05AtanDown ^ 2)) * q11EdgeS002G019082P05AtanH2) = N3.frac (-1756663898739754500801497974061961190011002984378216825835808445863246424698390360370908290136463) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 320 : Nat) : Int) + (-1756663898739754500801497974061961190011002984378216825835808445863246424698390360370908290136463 : Int) * 3) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (222521974872955804150675781173741010843272971863070324018603560375469824782268867392040110838204017 : Int) * 3 * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G019082P05AtanDown ^ 2)) * q11EdgeS002G019082P05AtanH2)) = N3.frac (222521974872955804150675781173741010843272971863070324018603560375469824782268867392040110838204017) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (222521974872955804150675781173741010843272971863070324018603560375469824782268867392040110838204017 : Int) * ((315 * 2 ^ 320 : Nat) : Int) = (222521974872955804150675781173741010843272971863070324018603560375469824782268867392040110838204017 : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G019082P05AtanDown ^ 2)) * q11EdgeS002G019082P05AtanH2)) = q11EdgeS002G019082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082P05AtanDown ^ 2) 1 4 q11EdgeS002G019082P05AtanH2 q11EdgeS002G019082P05AtanH1 q11EdgeS002G019082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f46e1e3bfb114227 : q11EdgeS002G019082P05AtanH0 = N3.frac (809863948449156030732116278419636377097318701579039898962792550497528942335035531926063104296204826950243051819004771466423) (((315 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G019082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P05AtanH0_exact : hsum (-q11EdgeS002G019082P05AtanDown ^ 2) 0 6 = q11EdgeS002G019082P05AtanH0 := by
  have hBridge1 : q11EdgeS002G019082P05AtanDown = N3.frac (126213891749) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (126213891749 : Int) * (126213891749 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15929946470428290279001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G019082P05AtanDown * q11EdgeS002G019082P05AtanDown) = N3.frac (15929946470428290279001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P05AtanDown ^ 2) = (q11EdgeS002G019082P05AtanDown * q11EdgeS002G019082P05AtanDown) := pow_two q11EdgeS002G019082P05AtanDown
  have hBridge8 : (q11EdgeS002G019082P05AtanDown ^ 2) = N3.frac (15929946470428290279001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082P05AtanDown ^ 2)) = N3.frac (-15929946470428290279001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15929946470428290279001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082P05AtanH0 = N3.frac (809863948449156030732116278419636377097318701579039898962792550497528942335035531926063104296204826950243051819004771466423) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f46e1e3bfb114227
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082P05AtanH1 = N3.frac (222521974872955804150675781173741010843272971863070324018603560375469824782268867392040110838204017) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_eedcb78e785d24e9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-15929946470428290279001 : Int) * (222521974872955804150675781173741010843272971863070324018603560375469824782268867392040110838204017 : Int) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (-3544763148220175009498260761312363316538623162165507578865146812775058600269444382275181987038589952066447352410688947017 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G019082P05AtanDown ^ 2)) * q11EdgeS002G019082P05AtanH1) = N3.frac (-3544763148220175009498260761312363316538623162165507578865146812775058600269444382275181987038589952066447352410688947017) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 400 : Nat) : Int) + (-3544763148220175009498260761312363316538623162165507578865146812775058600269444382275181987038589952066447352410688947017 : Int) * 1) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (809863948449156030732116278419636377097318701579039898962792550497528942335035531926063104296204826950243051819004771466423 : Int) * 1 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G019082P05AtanDown ^ 2)) * q11EdgeS002G019082P05AtanH1)) = N3.frac (809863948449156030732116278419636377097318701579039898962792550497528942335035531926063104296204826950243051819004771466423) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (809863948449156030732116278419636377097318701579039898962792550497528942335035531926063104296204826950243051819004771466423 : Int) * ((315 * 2 ^ 400 : Nat) : Int) = (809863948449156030732116278419636377097318701579039898962792550497528942335035531926063104296204826950243051819004771466423 : Int) * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G019082P05AtanDown ^ 2)) * q11EdgeS002G019082P05AtanH1)) = q11EdgeS002G019082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082P05AtanDown ^ 2) 0 5 q11EdgeS002G019082P05AtanH1 q11EdgeS002G019082P05AtanH0 q11EdgeS002G019082P05AtanH1_exact hBridge33
theorem q11EdgeS002G019082P05AtanP0_exact : (q11EdgeS002G019082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G019082P05AtanP0 := by
  have hBridge1 : q11EdgeS002G019082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G019082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_167abda8f1fc6480 : q11EdgeS002G019082P05AtanP1 = N3.frac (15929946470428290279001) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G019082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P05AtanP1_exact : (q11EdgeS002G019082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G019082P05AtanP1 := by
  have hBridge1 : q11EdgeS002G019082P05AtanP1 = N3.frac (15929946470428290279001) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_167abda8f1fc6480
  have hBridge2 : q11EdgeS002G019082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G019082P05AtanDown = N3.frac (126213891749) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (126213891749 : Int) * (126213891749 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15929946470428290279001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G019082P05AtanDown * q11EdgeS002G019082P05AtanDown) = N3.frac (15929946470428290279001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P05AtanDown ^ 2) = (q11EdgeS002G019082P05AtanDown * q11EdgeS002G019082P05AtanDown) := pow_two q11EdgeS002G019082P05AtanDown
  have hBridge10 : (q11EdgeS002G019082P05AtanDown ^ 2) = N3.frac (15929946470428290279001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (15929946470428290279001 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15929946470428290279001 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082P05AtanP0 * (q11EdgeS002G019082P05AtanDown ^ 2)) = N3.frac (15929946470428290279001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15929946470428290279001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (15929946470428290279001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082P05AtanP0 * (q11EdgeS002G019082P05AtanDown ^ 2)) = q11EdgeS002G019082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P05AtanDown ^ 2) 0 q11EdgeS002G019082P05AtanP0 q11EdgeS002G019082P05AtanP1 q11EdgeS002G019082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8ae585140f3bc45f : q11EdgeS002G019082P05AtanP2 = N3.frac (253763194550710743336398022716026754421558001) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G019082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P05AtanP2_exact : (q11EdgeS002G019082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G019082P05AtanP2 := by
  have hBridge1 : q11EdgeS002G019082P05AtanP2 = N3.frac (253763194550710743336398022716026754421558001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8ae585140f3bc45f
  have hBridge2 : q11EdgeS002G019082P05AtanP1 = N3.frac (15929946470428290279001) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_167abda8f1fc6480
  have hBridge3 : q11EdgeS002G019082P05AtanDown = N3.frac (126213891749) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (126213891749 : Int) * (126213891749 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15929946470428290279001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G019082P05AtanDown * q11EdgeS002G019082P05AtanDown) = N3.frac (15929946470428290279001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P05AtanDown ^ 2) = (q11EdgeS002G019082P05AtanDown * q11EdgeS002G019082P05AtanDown) := pow_two q11EdgeS002G019082P05AtanDown
  have hBridge10 : (q11EdgeS002G019082P05AtanDown ^ 2) = N3.frac (15929946470428290279001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15929946470428290279001 : Int) * (15929946470428290279001 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (253763194550710743336398022716026754421558001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082P05AtanP1 * (q11EdgeS002G019082P05AtanDown ^ 2)) = N3.frac (253763194550710743336398022716026754421558001) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (253763194550710743336398022716026754421558001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (253763194550710743336398022716026754421558001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082P05AtanP1 * (q11EdgeS002G019082P05AtanDown ^ 2)) = q11EdgeS002G019082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P05AtanDown ^ 2) 1 q11EdgeS002G019082P05AtanP1 q11EdgeS002G019082P05AtanP2 q11EdgeS002G019082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_63b86fa70cf81080 : q11EdgeS002G019082P05AtanP3 = N3.frac (4042434105357702151197038651586544219770686604375596056617393837001) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G019082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P05AtanP3_exact : (q11EdgeS002G019082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G019082P05AtanP3 := by
  have hBridge1 : q11EdgeS002G019082P05AtanP3 = N3.frac (4042434105357702151197038651586544219770686604375596056617393837001) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_63b86fa70cf81080
  have hBridge2 : q11EdgeS002G019082P05AtanP2 = N3.frac (253763194550710743336398022716026754421558001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8ae585140f3bc45f
  have hBridge3 : q11EdgeS002G019082P05AtanDown = N3.frac (126213891749) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (126213891749 : Int) * (126213891749 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15929946470428290279001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G019082P05AtanDown * q11EdgeS002G019082P05AtanDown) = N3.frac (15929946470428290279001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P05AtanDown ^ 2) = (q11EdgeS002G019082P05AtanDown * q11EdgeS002G019082P05AtanDown) := pow_two q11EdgeS002G019082P05AtanDown
  have hBridge10 : (q11EdgeS002G019082P05AtanDown ^ 2) = N3.frac (15929946470428290279001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (253763194550710743336398022716026754421558001 : Int) * (15929946470428290279001 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (4042434105357702151197038651586544219770686604375596056617393837001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082P05AtanP2 * (q11EdgeS002G019082P05AtanDown ^ 2)) = N3.frac (4042434105357702151197038651586544219770686604375596056617393837001) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4042434105357702151197038651586544219770686604375596056617393837001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (4042434105357702151197038651586544219770686604375596056617393837001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082P05AtanP2 * (q11EdgeS002G019082P05AtanDown ^ 2)) = q11EdgeS002G019082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P05AtanDown ^ 2) 2 q11EdgeS002G019082P05AtanP2 q11EdgeS002G019082P05AtanP3 q11EdgeS002G019082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1396fee0f0680e5c : q11EdgeS002G019082P05AtanP4 = N3.frac (64395758908581870701599480225535067563447935138032324182287530436818174335228656207116001) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G019082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P05AtanP4_exact : (q11EdgeS002G019082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G019082P05AtanP4 := by
  have hBridge1 : q11EdgeS002G019082P05AtanP4 = N3.frac (64395758908581870701599480225535067563447935138032324182287530436818174335228656207116001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1396fee0f0680e5c
  have hBridge2 : q11EdgeS002G019082P05AtanP3 = N3.frac (4042434105357702151197038651586544219770686604375596056617393837001) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_63b86fa70cf81080
  have hBridge3 : q11EdgeS002G019082P05AtanDown = N3.frac (126213891749) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (126213891749 : Int) * (126213891749 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15929946470428290279001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G019082P05AtanDown * q11EdgeS002G019082P05AtanDown) = N3.frac (15929946470428290279001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P05AtanDown ^ 2) = (q11EdgeS002G019082P05AtanDown * q11EdgeS002G019082P05AtanDown) := pow_two q11EdgeS002G019082P05AtanDown
  have hBridge10 : (q11EdgeS002G019082P05AtanDown ^ 2) = N3.frac (15929946470428290279001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4042434105357702151197038651586544219770686604375596056617393837001 : Int) * (15929946470428290279001 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (64395758908581870701599480225535067563447935138032324182287530436818174335228656207116001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082P05AtanP3 * (q11EdgeS002G019082P05AtanDown ^ 2)) = N3.frac (64395758908581870701599480225535067563447935138032324182287530436818174335228656207116001) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (64395758908581870701599480225535067563447935138032324182287530436818174335228656207116001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (64395758908581870701599480225535067563447935138032324182287530436818174335228656207116001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082P05AtanP3 * (q11EdgeS002G019082P05AtanDown ^ 2)) = q11EdgeS002G019082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P05AtanDown ^ 2) 3 q11EdgeS002G019082P05AtanP3 q11EdgeS002G019082P05AtanP4 q11EdgeS002G019082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8b8a52cc1607a1e2 : q11EdgeS002G019082P05AtanP5 = N3.frac (1025820992336314901438378724028635702396309931872145486763332097577197639876508463878133667880542492509861395001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G019082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P05AtanP5_exact : (q11EdgeS002G019082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G019082P05AtanP5 := by
  have hBridge1 : q11EdgeS002G019082P05AtanP5 = N3.frac (1025820992336314901438378724028635702396309931872145486763332097577197639876508463878133667880542492509861395001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8b8a52cc1607a1e2
  have hBridge2 : q11EdgeS002G019082P05AtanP4 = N3.frac (64395758908581870701599480225535067563447935138032324182287530436818174335228656207116001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1396fee0f0680e5c
  have hBridge3 : q11EdgeS002G019082P05AtanDown = N3.frac (126213891749) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (126213891749 : Int) * (126213891749 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15929946470428290279001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G019082P05AtanDown * q11EdgeS002G019082P05AtanDown) = N3.frac (15929946470428290279001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P05AtanDown ^ 2) = (q11EdgeS002G019082P05AtanDown * q11EdgeS002G019082P05AtanDown) := pow_two q11EdgeS002G019082P05AtanDown
  have hBridge10 : (q11EdgeS002G019082P05AtanDown ^ 2) = N3.frac (15929946470428290279001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (64395758908581870701599480225535067563447935138032324182287530436818174335228656207116001 : Int) * (15929946470428290279001 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1025820992336314901438378724028635702396309931872145486763332097577197639876508463878133667880542492509861395001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082P05AtanP4 * (q11EdgeS002G019082P05AtanDown ^ 2)) = N3.frac (1025820992336314901438378724028635702396309931872145486763332097577197639876508463878133667880542492509861395001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1025820992336314901438378724028635702396309931872145486763332097577197639876508463878133667880542492509861395001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1025820992336314901438378724028635702396309931872145486763332097577197639876508463878133667880542492509861395001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082P05AtanP4 * (q11EdgeS002G019082P05AtanDown ^ 2)) = q11EdgeS002G019082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P05AtanDown ^ 2) 4 q11EdgeS002G019082P05AtanP4 q11EdgeS002G019082P05AtanP5 q11EdgeS002G019082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2d7e6a5b0554fb04 : q11EdgeS002G019082P05AtanP6 = N3.frac (16341273496159125775989502069324306526227394707945329673186362366023905552370873773399026466021904059322196985941740086078817356674001) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G019082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P05AtanP6_exact : (q11EdgeS002G019082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G019082P05AtanP6 := by
  have hBridge1 : q11EdgeS002G019082P05AtanP6 = N3.frac (16341273496159125775989502069324306526227394707945329673186362366023905552370873773399026466021904059322196985941740086078817356674001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2d7e6a5b0554fb04
  have hBridge2 : q11EdgeS002G019082P05AtanP5 = N3.frac (1025820992336314901438378724028635702396309931872145486763332097577197639876508463878133667880542492509861395001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8b8a52cc1607a1e2
  have hBridge3 : q11EdgeS002G019082P05AtanDown = N3.frac (126213891749) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (126213891749 : Int) * (126213891749 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15929946470428290279001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G019082P05AtanDown * q11EdgeS002G019082P05AtanDown) = N3.frac (15929946470428290279001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P05AtanDown ^ 2) = (q11EdgeS002G019082P05AtanDown * q11EdgeS002G019082P05AtanDown) := pow_two q11EdgeS002G019082P05AtanDown
  have hBridge10 : (q11EdgeS002G019082P05AtanDown ^ 2) = N3.frac (15929946470428290279001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1025820992336314901438378724028635702396309931872145486763332097577197639876508463878133667880542492509861395001 : Int) * (15929946470428290279001 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (16341273496159125775989502069324306526227394707945329673186362366023905552370873773399026466021904059322196985941740086078817356674001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082P05AtanP5 * (q11EdgeS002G019082P05AtanDown ^ 2)) = N3.frac (16341273496159125775989502069324306526227394707945329673186362366023905552370873773399026466021904059322196985941740086078817356674001) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16341273496159125775989502069324306526227394707945329673186362366023905552370873773399026466021904059322196985941740086078817356674001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (16341273496159125775989502069324306526227394707945329673186362366023905552370873773399026466021904059322196985941740086078817356674001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082P05AtanP5 * (q11EdgeS002G019082P05AtanDown ^ 2)) = q11EdgeS002G019082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P05AtanDown ^ 2) 5 q11EdgeS002G019082P05AtanP5 q11EdgeS002G019082P05AtanP6 q11EdgeS002G019082P05AtanP5_exact hBridge19
def q11EdgeS002G019082P05AtanSeries : QI := ⟨((1606431569123618338275920674129921937563868035378359040444122256547087946307667450737825865320385928876733021583265406336364853258148295009956817645006489991241 : Rat) / (4095 * 2 ^ 520)), ((1606431569137701270895638231638250183441520060396409277772102265014892640542501458108780682167802468934541640219296775549465811439473533321677935824820680443831 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS002G019082P05AtanShifted : QI := ⟨((1606431569123618338275920674129921937563868035378359040444122256547087946307667450737825865320385928876733021583265406336364853258148295009956817645006489991241 : Rat) / (4095 * 2 ^ 520)), ((1606431569137701270895638231638250183441520060396409277772102265014892640542501458108780682167802468934541640219296775549465811439473533321677935824820680443831 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS002G019082P05AtanPositive : QI := ⟨((390475621764629062840862854994522664340410490484505282606895217019110320706274312039567129652383533194186433189674695677668625523766312252733985127517446954588192041450062437 : Rat) / (78105926513671875 * 2 ^ 520)), ((390475621764897673464985396871390251674753050956014186117747570159998950302288522302521208616377560215430736377184289836216618786423392399444879798613510369993870344494005659 : Rat) / (78105926513671875 * 2 ^ 520))⟩
def q11EdgeS002G019082P05AtanValue : QI := ⟨((800722481697 : Rat) / 549755813888), ((400361240849 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_e9c497f57302c08d : q11EdgeS002G019082P05AtanSeries.lo = N3.frac (1606431569123618338275920674129921937563868035378359040444122256547087946307667450737825865320385928876733021583265406336364853258148295009956817645006489991241) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G019082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_41966694ca6a58fb : q11EdgeS002G019082P05AtanSeries.hi = N3.frac (1606431569137701270895638231638250183441520060396409277772102265014892640542501458108780682167802468934541640219296775549465811439473533321677935824820680443831) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G019082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P05AtanSeries_exact : atser q11EdgeS002G019082P05AtanRatio = q11EdgeS002G019082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G019082P05AtanRatio q11EdgeS002G019082P05AtanDown q11EdgeS002G019082P05AtanUp q11EdgeS002G019082P05AtanH0 q11EdgeS002G019082P05AtanP6 q11EdgeS002G019082P05AtanSeries
    q11EdgeS002G019082P05AtanDown_exact q11EdgeS002G019082P05AtanUp_exact q11EdgeS002G019082P05AtanH0_exact q11EdgeS002G019082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082P05AtanDown = N3.frac (126213891749) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G019082P05AtanUp = N3.frac (63106945875) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G019082P05AtanH0 = N3.frac (809863948449156030732116278419636377097318701579039898962792550497528942335035531926063104296204826950243051819004771466423) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f46e1e3bfb114227
  have hBridge7 : q11EdgeS002G019082P05AtanP6 = N3.frac (16341273496159125775989502069324306526227394707945329673186362366023905552370873773399026466021904059322196985941740086078817356674001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2d7e6a5b0554fb04
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (126213891749 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 126213891749 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G019082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (126213891749 : Int) * (809863948449156030732116278419636377097318701579039898962792550497528942335035531926063104296204826950243051819004771466423 : Int) * (((315 * 2 ^ 440 : Nat) : Int) : Int) = (102216080720979495693233841182136730494903525439250177175041796347238734019868637916584762117384092860229254351523265766777596510243827 : Int) * 1099511627776 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G019082P05AtanDown * q11EdgeS002G019082P05AtanH0) = N3.frac (102216080720979495693233841182136730494903525439250177175041796347238734019868637916584762117384092860229254351523265766777596510243827) (((315 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (126213891749 : Int) * (16341273496159125775989502069324306526227394707945329673186362366023905552370873773399026466021904059322196985941740086078817356674001 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2062495724085030667969214637538109517475758625026907309581661087568428730933137512736327882164474625606155444696504858045045795737194684896717749 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G019082P05AtanDown * q11EdgeS002G019082P05AtanP6) = N3.frac (2062495724085030667969214637538109517475758625026907309581661087568428730933137512736327882164474625606155444696504858045045795737194684896717749) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2062495724085030667969214637538109517475758625026907309581661087568428730933137512736327882164474625606155444696504858045045795737194684896717749 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2062495724085030667969214637538109517475758625026907309581661087568428730933137512736327882164474625606155444696504858045045795737194684896717749 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G019082P05AtanDown * q11EdgeS002G019082P05AtanP6) / (13 : Rat)) = N3.frac (2062495724085030667969214637538109517475758625026907309581661087568428730933137512736327882164474625606155444696504858045045795737194684896717749) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((102216080720979495693233841182136730494903525439250177175041796347238734019868637916584762117384092860229254351523265766777596510243827 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2062495724085030667969214637538109517475758625026907309581661087568428730933137512736327882164474625606155444696504858045045795737194684896717749 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (1606431569123618338275920674129921937563868035378359040444122256547087946307667450737825865320385928876733021583265406336364853258148295009956817645006489991241 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G019082P05AtanDown * q11EdgeS002G019082P05AtanH0) - ((q11EdgeS002G019082P05AtanDown * q11EdgeS002G019082P05AtanP6) / (13 : Rat))) = N3.frac (1606431569123618338275920674129921937563868035378359040444122256547087946307667450737825865320385928876733021583265406336364853258148295009956817645006489991241) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((102216080720979495693233841182136730494903525439250177175041796347238734019868637916584762117384092860229254351523265766777596510243827 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2062495724085030667969214637538109517475758625026907309581661087568428730933137512736327882164474625606155444696504858045045795737194684896717749 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (1606431569124917710582094243450742542785517044374368768377889208152124392792835560838313741953409815442496640597397284266523651318716673861271250296491422173111 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G019082P05AtanDown * q11EdgeS002G019082P05AtanH0) + ((q11EdgeS002G019082P05AtanDown * q11EdgeS002G019082P05AtanP6) / (13 : Rat))) = N3.frac (1606431569124917710582094243450742542785517044374368768377889208152124392792835560838313741953409815442496640597397284266523651318716673861271250296491422173111) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((63106945875 : Int) * 1099511627776 - (126213891749 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G019082P05AtanUp - q11EdgeS002G019082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((1606431569124917710582094243450742542785517044374368768377889208152124392792835560838313741953409815442496640597397284266523651318716673861271250296491422173111 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 520 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (1606431569137701270895638231638250183441520060396409277772102265014892640542501458108780682167802468934541640219296775549465811439473533321677935824820680443831 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G019082P05AtanDown * q11EdgeS002G019082P05AtanH0) + ((q11EdgeS002G019082P05AtanDown * q11EdgeS002G019082P05AtanP6) / (13 : Rat))) + (q11EdgeS002G019082P05AtanUp - q11EdgeS002G019082P05AtanDown)) = N3.frac (1606431569137701270895638231638250183441520060396409277772102265014892640542501458108780682167802468934541640219296775549465811439473533321677935824820680443831) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G019082P05AtanSeries.lo = N3.frac (1606431569123618338275920674129921937563868035378359040444122256547087946307667450737825865320385928876733021583265406336364853258148295009956817645006489991241) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e9c497f57302c08d
  have hBridge52 : q11EdgeS002G019082P05AtanSeries.hi = N3.frac (1606431569137701270895638231638250183441520060396409277772102265014892640542501458108780682167802468934541640219296775549465811439473533321677935824820680443831) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_41966694ca6a58fb
  have hInt53 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (1606431569123618338275920674129921937563868035378359040444122256547087946307667450737825865320385928876733021583265406336364853258148295009956817645006489991241 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (1606431569123618338275920674129921937563868035378359040444122256547087946307667450737825865320385928876733021583265406336364853258148295009956817645006489991241 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G019082P05AtanDown * q11EdgeS002G019082P05AtanH0) - ((q11EdgeS002G019082P05AtanDown * q11EdgeS002G019082P05AtanP6) / (13 : Rat))) = q11EdgeS002G019082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (1606431569137701270895638231638250183441520060396409277772102265014892640542501458108780682167802468934541640219296775549465811439473533321677935824820680443831 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (1606431569137701270895638231638250183441520060396409277772102265014892640542501458108780682167802468934541640219296775549465811439473533321677935824820680443831 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G019082P05AtanDown * q11EdgeS002G019082P05AtanH0) + ((q11EdgeS002G019082P05AtanDown * q11EdgeS002G019082P05AtanP6) / (13 : Rat))) + (q11EdgeS002G019082P05AtanUp - q11EdgeS002G019082P05AtanDown)) = q11EdgeS002G019082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a963c492d1820cc7 : q11EdgeS002G019082P05AtanShifted.lo = N3.frac (1606431569123618338275920674129921937563868035378359040444122256547087946307667450737825865320385928876733021583265406336364853258148295009956817645006489991241) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G019082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_591096517c3e7056 : q11EdgeS002G019082P05AtanShifted.hi = N3.frac (1606431569137701270895638231638250183441520060396409277772102265014892640542501458108780682167802468934541640219296775549465811439473533321677935824820680443831) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G019082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P05AtanShifted_exact : atanS q11EdgeS002G019082P05AtanReduced = q11EdgeS002G019082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G019082P05AtanReduced q11EdgeS002G019082P05AtanRatio q11EdgeS002G019082P05AtanIndex q11EdgeS002G019082P05AtanSeries q11EdgeS002G019082P05AtanShifted
    q11EdgeS002G019082P05AtanIndex_exact q11EdgeS002G019082P05AtanRatio_exact q11EdgeS002G019082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082P05AtanSeries.lo = N3.frac (1606431569123618338275920674129921937563868035378359040444122256547087946307667450737825865320385928876733021583265406336364853258148295009956817645006489991241) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e9c497f57302c08d
  have hBridge5 : q11EdgeS002G019082P05AtanSeries.hi = N3.frac (1606431569137701270895638231638250183441520060396409277772102265014892640542501458108780682167802468934541640219296775549465811439473533321677935824820680443831) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_41966694ca6a58fb
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt8 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt9 : ((0 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (1606431569123618338275920674129921937563868035378359040444122256547087946307667450737825865320385928876733021583265406336364853258148295009956817645006489991241 : Int) * 1) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (1606431569123618338275920674129921937563868035378359040444122256547087946307667450737825865320385928876733021583265406336364853258148295009956817645006489991241 : Int) * 1 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G019082P05AtanSeries.lo) = N3.frac (1606431569123618338275920674129921937563868035378359040444122256547087946307667450737825865320385928876733021583265406336364853258148295009956817645006489991241) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt13 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt14 : ((0 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (1606431569137701270895638231638250183441520060396409277772102265014892640542501458108780682167802468934541640219296775549465811439473533321677935824820680443831 : Int) * 1) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (1606431569137701270895638231638250183441520060396409277772102265014892640542501458108780682167802468934541640219296775549465811439473533321677935824820680443831 : Int) * 1 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G019082P05AtanSeries.hi) = N3.frac (1606431569137701270895638231638250183441520060396409277772102265014892640542501458108780682167802468934541640219296775549465811439473533321677935824820680443831) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G019082P05AtanShifted.lo = N3.frac (1606431569123618338275920674129921937563868035378359040444122256547087946307667450737825865320385928876733021583265406336364853258148295009956817645006489991241) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a963c492d1820cc7
  have hBridge17 : q11EdgeS002G019082P05AtanShifted.hi = N3.frac (1606431569137701270895638231638250183441520060396409277772102265014892640542501458108780682167802468934541640219296775549465811439473533321677935824820680443831) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_591096517c3e7056
  have hInt18 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt19 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt20 : (1606431569123618338275920674129921937563868035378359040444122256547087946307667450737825865320385928876733021583265406336364853258148295009956817645006489991241 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (1606431569123618338275920674129921937563868035378359040444122256547087946307667450737825865320385928876733021583265406336364853258148295009956817645006489991241 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G019082P05AtanSeries.lo) = q11EdgeS002G019082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt23 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt24 : (1606431569137701270895638231638250183441520060396409277772102265014892640542501458108780682167802468934541640219296775549465811439473533321677935824820680443831 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (1606431569137701270895638231638250183441520060396409277772102265014892640542501458108780682167802468934541640219296775549465811439473533321677935824820680443831 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G019082P05AtanSeries.hi) = q11EdgeS002G019082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G019082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_577bcc41de3357e1 : q11EdgeS002G019082P05AtanPositive.lo = N3.frac (390475621764629062840862854994522664340410490484505282606895217019110320706274312039567129652383533194186433189674695677668625523766312252733985127517446954588192041450062437) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G019082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d19146d4493a3ae1 : q11EdgeS002G019082P05AtanPositive.hi = N3.frac (390475621764897673464985396871390251674753050956014186117747570159998950302288522302521208616377560215430736377184289836216618786423392399444879798613510369993870344494005659) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G019082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P05AtanPositive_exact : atanP q11EdgeS002G019082P05AtanMagnitude = q11EdgeS002G019082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G019082P05AtanMagnitude q11EdgeS002G019082P05AtanReduced q11EdgeS002G019082P05AtanShifted q11EdgeS002G019082P05AtanPositive
    q11EdgeS002G019082P05AtanReduced_exact q11EdgeS002G019082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082P05AtanMagnitude = N3.frac (953378694725610308173) (109439165837500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (109439165837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 109439165837499999999 rfl
  have hInt7 : (1 : Int) * 109439165837500000000 < (953378694725610308173 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 843939528888110308172 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G019082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G019082P05AtanShifted.lo = N3.frac (1606431569123618338275920674129921937563868035378359040444122256547087946307667450737825865320385928876733021583265406336364853258148295009956817645006489991241) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a963c492d1820cc7
  have hBridge24 : q11EdgeS002G019082P05AtanShifted.hi = N3.frac (1606431569137701270895638231638250183441520060396409277772102265014892640542501458108780682167802468934541640219296775549465811439473533321677935824820680443831) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_591096517c3e7056
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) - (1606431569137701270895638231638250183441520060396409277772102265014892640542501458108780682167802468934541640219296775549465811439473533321677935824820680443831 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (390475621764629062840862854994522664340410490484505282606895217019110320706274312039567129652383533194186433189674695677668625523766312252733985127517446954588192041450062437 : Int) * 100000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G019082P05AtanShifted.hi) = N3.frac (390475621764629062840862854994522664340410490484505282606895217019110320706274312039567129652383533194186433189674695677668625523766312252733985127517446954588192041450062437) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt42 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) - (1606431569123618338275920674129921937563868035378359040444122256547087946307667450737825865320385928876733021583265406336364853258148295009956817645006489991241 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (390475621764897673464985396871390251674753050956014186117747570159998950302288522302521208616377560215430736377184289836216618786423392399444879798613510369993870344494005659 : Int) * 200000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G019082P05AtanShifted.lo) = N3.frac (390475621764897673464985396871390251674753050956014186117747570159998950302288522302521208616377560215430736377184289836216618786423392399444879798613510369993870344494005659) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G019082P05AtanPositive.lo = N3.frac (390475621764629062840862854994522664340410490484505282606895217019110320706274312039567129652383533194186433189674695677668625523766312252733985127517446954588192041450062437) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_577bcc41de3357e1
  have hBridge46 : q11EdgeS002G019082P05AtanPositive.hi = N3.frac (390475621764897673464985396871390251674753050956014186117747570159998950302288522302521208616377560215430736377184289836216618786423392399444879798613510369993870344494005659) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d19146d4493a3ae1
  have hInt47 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (390475621764629062840862854994522664340410490484505282606895217019110320706274312039567129652383533194186433189674695677668625523766312252733985127517446954588192041450062437 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (390475621764629062840862854994522664340410490484505282606895217019110320706274312039567129652383533194186433189674695677668625523766312252733985127517446954588192041450062437 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G019082P05AtanShifted.hi) = q11EdgeS002G019082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (390475621764897673464985396871390251674753050956014186117747570159998950302288522302521208616377560215430736377184289836216618786423392399444879798613510369993870344494005659 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (390475621764897673464985396871390251674753050956014186117747570159998950302288522302521208616377560215430736377184289836216618786423392399444879798613510369993870344494005659 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G019082P05AtanShifted.lo) = q11EdgeS002G019082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G019082P05AtanValue_exact : atanI q11EdgeS002G019082P05AtanArgument = q11EdgeS002G019082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G019082P05AtanArgument q11EdgeS002G019082P05AtanMagnitude q11EdgeS002G019082P05AtanPositive q11EdgeS002G019082P05AtanValue
    q11EdgeS002G019082P05AtanMagnitude_exact q11EdgeS002G019082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082P05AtanArgument = N3.frac (953378694725610308173) (109439165837500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (109439165837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 109439165837499999999 rfl
  have hInt7 : (0 : Int) * 109439165837500000000 ≤ (953378694725610308173 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 953378694725610308173 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G019082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G019082P05AtanPositive.lo = N3.frac (390475621764629062840862854994522664340410490484505282606895217019110320706274312039567129652383533194186433189674695677668625523766312252733985127517446954588192041450062437) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_577bcc41de3357e1
  have hBridge10 : q11EdgeS002G019082P05AtanPositive.hi = N3.frac (390475621764897673464985396871390251674753050956014186117747570159998950302288522302521208616377560215430736377184289836216618786423392399444879798613510369993870344494005659) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d19146d4493a3ae1
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1601444963394 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) ≤ (390475621764629062840862854994522664340410490484505282606895217019110320706274312039567129652383533194186433189674695677668625523766312252733985127517446954588192041450062437 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 103617858509753884108887936734424402774219244597956157527670437173443944981780624485491051075459037135623391346109515616530120164423722519223722186551389643646613522703450112 rfl
  have hInt13 : (390475621764629062840862854994522664340410490484505282606895217019110320706274312039567129652383533194186433189674695677668625523766312252733985127517446954588192041450062437 : Int) * 1099511627776 < ((1601444963394 : Int)+1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 164472832276940135045192299435755967792323738972970848731011125873629412943762221559448769486032513335034228083937654199124773146684291171843884223018504756353386477296549887 rfl
  have hBridge14 : (rdn q11EdgeS002G019082P05AtanPositive.lo) = N3.frac (1601444963394) 1099511627776 := root129_rdn_cert (1601444963394 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1601444963396 : Int)-1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) < (390475621764897673464985396871390251674753050956014186117747570159998950302288522302521208616377560215430736377184289836216618786423392399444879798613510369993870344494005659 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 130867672289963175684214810561073443032144831121221234407432264369884194904002130480463574983619817330504996798307442643242533854704401118272939715400921616898041201645584383 rfl
  have hInt17 : (390475621764897673464985396871390251674753050956014186117747570159998950302288522302521208616377560215430736377184289836216618786423392399444879798613510369993870344494005659 : Int) * 1099511627776 ≤ (1601444963396 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 137223018496730843469865425609106927534398152449705771851249298677189163021540715564476245577871733140152622631739727172412359456403612572794666694168972783101958798354415616 rfl
  have hBridge18 : (rup q11EdgeS002G019082P05AtanPositive.hi) = N3.frac (1601444963396) 1099511627776 := root129_rup_cert (1601444963396 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G019082P05AtanValue.lo = N3.frac (800722481697) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G019082P05AtanValue.hi = N3.frac (400361240849) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1601444963394 : Int) * 549755813888 = (800722481697 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G019082P05AtanPositive.lo) = q11EdgeS002G019082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1601444963396 : Int) * 274877906944 = (400361240849 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G019082P05AtanPositive.hi) = q11EdgeS002G019082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G019082P05 : EV := ⟨⟨((-42710769377 : Rat) / 68719476736), ((-683372310029 : Rat) / 1099511627776)⟩, ⟨((58133414905 : Rat) / 137438953472), ((465067319241 : Rat) / 1099511627776)⟩, ⟨((800722481697 : Rat) / 549755813888), ((400361240849 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS002G019082P05AtU_exact : edge q11EdgeS002G019082P05U q11EdgeS002G019082Y = q11EdgeS002G019082P05 := by
  refine q11Edge082_exact q11EdgeS002G019082P05U q11EdgeS002G019082Y q11EdgeS002G019082P05LogArgument q11EdgeS002G019082P05AtanArgument q11EdgeS002G019082P05LogValue q11EdgeS002G019082P05AtanValue q11EdgeS002G019082P05
    q11EdgeS002G019082P05LogArgument_exact q11EdgeS002G019082P05AtanArgument_exact q11EdgeS002G019082P05LogValue_exact q11EdgeS002G019082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082P05U = N3.frac (953378694725610308173) (628654218956681322500) := rfl
  have hBridge5 : q11EdgeS002G019082Y = N3.frac (43775666335000000) (251461687582672529) := rfl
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
  have hInt17 : 0 < (628654218956681322500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 628654218956681322499 rfl
  have hInt18 : (0 : Int) * 628654218956681322500 ≤ (953378694725610308173 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 953378694725610308173 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G019082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251461687582672529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251461687582672528 rfl
  have hInt22 : (0 : Int) * 251461687582672529 ≤ (43775666335000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43775666335000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G019082P05LogValue.lo = N3.frac (58133414905) (68719476736) := rfl
  have hBridge25 : q11EdgeS002G019082P05LogValue.hi = N3.frac (465067319241) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (58133414905 : Int) * (137438953472 : Int) = (58133414905 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P05LogValue.lo) = N3.frac (58133414905) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (465067319241 : Int) * (1099511627776 : Int) = (465067319241 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P05LogValue.hi) = N3.frac (465067319241) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G019082P05AtanValue.lo = N3.frac (800722481697) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G019082P05AtanValue.hi = N3.frac (400361240849) (274877906944) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((58133414905 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-79305538567 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P05LogValue.lo) - (1 : Rat)) = N3.frac (-79305538567) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (628654218956681322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (86401577949163824666608926720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (953378694725610308173 : Int) * (-79305538567 : Int) * (86401577949163824666608926720000 : Int) = (-75608210843518007777426606808091 : Int) * 628654218956681322500 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS002G019082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P05LogValue.lo) - (1 : Rat))) = N3.frac (-75608210843518007777426606808091) (86401577949163824666608926720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251461687582672529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2160039448729095616665223168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (43775666335000000 : Int) * (800722481697 : Int) * (2160039448729095616665223168 : Int) = (547690002901578383913984375 : Int) * 251461687582672529 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G019082Y * q11EdgeS002G019082P05AtanValue.lo) = N3.frac (547690002901578383913984375) (2160039448729095616665223168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (86401577949163824666608926720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2160039448729095616665223168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (86401577949163824666608926720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-75608210843518007777426606808091 : Int) * 2160039448729095616665223168 + (547690002901578383913984375 : Int) * 86401577949163824666608926720000) * (86401577949163824666608926720000 : Int) = (-53700610727454872420867231808091 : Int) * 86401577949163824666608926720000 * 2160039448729095616665223168 := rfl
  have hBridge57 : ((q11EdgeS002G019082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082P05AtanValue.lo)) = N3.frac (-53700610727454872420867231808091) (86401577949163824666608926720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((465067319241 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-634444308535 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P05LogValue.hi) - (1 : Rat)) = N3.frac (-634444308535) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (628654218956681322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (138242524718662119466574282752000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (953378694725610308173 : Int) * (-634444308535 : Int) * (138242524718662119466574282752000 : Int) = (-120973137349438136704937448831311 : Int) * 628654218956681322500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G019082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P05LogValue.hi) - (1 : Rat))) = N3.frac (-120973137349438136704937448831311) (138242524718662119466574282752000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251461687582672529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (29189722280122913738719232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (43775666335000000 : Int) * (400361240849 : Int) * (29189722280122913738719232 : Int) = (7401216255435978090546875 : Int) * 251461687582672529 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS002G019082Y * q11EdgeS002G019082P05AtanValue.hi) = N3.frac (7401216255435978090546875) (29189722280122913738719232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (138242524718662119466574282752000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (29189722280122913738719232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (138242524718662119466574282752000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-120973137349438136704937448831311 : Int) * 29189722280122913738719232 + (7401216255435978090546875 : Int) * 138242524718662119466574282752000) * (138242524718662119466574282752000 : Int) = (-85920977163693344468107448831311 : Int) * 138242524718662119466574282752000 * 29189722280122913738719232 := rfl
  have hBridge77 : ((q11EdgeS002G019082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082P05AtanValue.hi)) = N3.frac (-85920977163693344468107448831311) (138242524718662119466574282752000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (86401577949163824666608926720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-683372310032 : Int) * 86401577949163824666608926720000 ≤ (-53700610727454872420867231808091 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20761656178624713705349797904384 rfl
  have hInt80 : (-53700610727454872420867231808091 : Int) * 1099511627776 < ((-683372310032 : Int)+1) * 86401577949163824666608926720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65639921770539110961259128815615 rfl
  have hBridge81 : (rdn ((q11EdgeS002G019082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082P05AtanValue.lo))) = N3.frac (-683372310032) 1099511627776 := root129_rdn_cert (-683372310032 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (138242524718662119466574282752000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-683372310029 : Int)-1) * 138242524718662119466574282752000 < (-85920977163693344468107448831311 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14515646702392992239239156465663 rfl
  have hInt84 : (-85920977163693344468107448831311 : Int) * 1099511627776 ≤ (-683372310029 : Int) * 138242524718662119466574282752000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 123726878016269127227335126286336 rfl
  have hBridge85 : (rup ((q11EdgeS002G019082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082P05AtanValue.hi))) = N3.frac (-683372310029) 1099511627776 := root129_rup_cert (-683372310029 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G019082P05.g.lo = N3.frac (-42710769377) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-683372310032 : Int) * 68719476736 = (-42710769377 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G019082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082P05AtanValue.lo))) = q11EdgeS002G019082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G019082P05.g.hi = N3.frac (-683372310029) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-683372310029 : Int) * 1099511627776 = (-683372310029 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G019082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082P05AtanValue.hi))) = q11EdgeS002G019082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G019082P05.l.lo = N3.frac (58133414905) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (58133414905 : Int) * 137438953472 = (58133414905 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P05LogValue.lo) = q11EdgeS002G019082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G019082P05.l.hi = N3.frac (465067319241) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (465067319241 : Int) * 1099511627776 = (465067319241 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P05LogValue.hi) = q11EdgeS002G019082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G019082P05.a.lo = N3.frac (800722481697) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (800722481697 : Int) * 549755813888 = (800722481697 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G019082P05AtanValue.lo = q11EdgeS002G019082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G019082P05.a.hi = N3.frac (400361240849) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (400361240849 : Int) * 274877906944 = (400361240849 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS002G019082P05AtanValue.hi = q11EdgeS002G019082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G019082P05_exact : edge (q11EdgeS002G019082X - pinnedEdge 5) q11EdgeS002G019082Y = q11EdgeS002G019082P05 := by
  rw [q11EdgeS002G019082P05U_exact]
  exact q11EdgeS002G019082P05AtU_exact

end Li2Lean.P0.Q11Data
end
