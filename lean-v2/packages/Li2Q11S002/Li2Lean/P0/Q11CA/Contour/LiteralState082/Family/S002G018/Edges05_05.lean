/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G018.Coordinates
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
def q11EdgeS002G018082P05U : Rat := ((59590869051005080973 : Rat) / 39286303598317322500)
def q11EdgeS002G018082P05LogArgument : Rat := ((3596917316829655157694779984062286626729 : Rat) / 1543413650419160601751053403569006250000)
def q11EdgeS002G018082P05AtanArgument : Rat := ((59590869051005080973 : Rat) / 6770941040625000000)
theorem q11EdgeS002G018082P05U_exact : q11EdgeS002G018082X - pinnedEdge 5 = q11EdgeS002G018082P05U := by
  have hBridge1 : q11EdgeS002G018082X = N3.frac (187932769399065476321) (78572607196634645000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39286303598317322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187932769399065476321 : Int) * 32 - (28 : Int) * 78572607196634645000) * (39286303598317322500 : Int) = (59590869051005080973 : Int) * 78572607196634645000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G018082X - pinnedEdge 5) = N3.frac (59590869051005080973) (39286303598317322500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G018082P05U = N3.frac (59590869051005080973) (39286303598317322500) := rfl
  have hInt9 : (39286303598317322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (39286303598317322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (59590869051005080973 : Int) * 39286303598317322500 = (59590869051005080973 : Int) * 39286303598317322500 := rfl
  have hBridge12 : (q11EdgeS002G018082X - pinnedEdge 5) = q11EdgeS002G018082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G018082P05LogArgument_exact : q11EdgeS002G018082P05U ^ 2 + q11EdgeS002G018082Y ^ 2 = q11EdgeS002G018082P05LogArgument := by
  have hBridge1 : q11EdgeS002G018082P05U = N3.frac (59590869051005080973) (39286303598317322500) := rfl
  have hInt2 : (39286303598317322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (39286303598317322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1543413650419160601751053403569006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59590869051005080973 : Int) * (59590869051005080973 : Int) * (1543413650419160601751053403569006250000 : Int) = (3551071674254035199794389359062286626729 : Int) * 39286303598317322500 * 39286303598317322500 := rfl
  have hBridge6 : (q11EdgeS002G018082P05U * q11EdgeS002G018082P05U) = N3.frac (3551071674254035199794389359062286626729) (1543413650419160601751053403569006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P05U ^ 2) = (q11EdgeS002G018082P05U * q11EdgeS002G018082P05U) := pow_two q11EdgeS002G018082P05U
  have hBridge8 : (q11EdgeS002G018082P05U ^ 2) = N3.frac (3551071674254035199794389359062286626729) (1543413650419160601751053403569006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082Y = N3.frac (2708376416250000) (15714521439326929) := rfl
  have hInt10 : (15714521439326929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15714521439326929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (246946184067065696280168544571041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2708376416250000 : Int) * (2708376416250000 : Int) * (246946184067065696280168544571041 : Int) = (7335302812099193264062500000000 : Int) * 15714521439326929 * 15714521439326929 := rfl
  have hBridge14 : (q11EdgeS002G018082Y * q11EdgeS002G018082Y) = N3.frac (7335302812099193264062500000000) (246946184067065696280168544571041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G018082Y ^ 2) = (q11EdgeS002G018082Y * q11EdgeS002G018082Y) := pow_two q11EdgeS002G018082Y
  have hBridge16 : (q11EdgeS002G018082Y ^ 2) = N3.frac (7335302812099193264062500000000) (246946184067065696280168544571041) := hBridge15.trans hBridge14
  have hInt17 : (1543413650419160601751053403569006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (246946184067065696280168544571041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1543413650419160601751053403569006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((3551071674254035199794389359062286626729 : Int) * 246946184067065696280168544571041 + (7335302812099193264062500000000 : Int) * 1543413650419160601751053403569006250000) * (1543413650419160601751053403569006250000 : Int) = (3596917316829655157694779984062286626729 : Int) * 1543413650419160601751053403569006250000 * 246946184067065696280168544571041 := rfl
  have hBridge21 : ((q11EdgeS002G018082P05U ^ 2) + (q11EdgeS002G018082Y ^ 2)) = N3.frac (3596917316829655157694779984062286626729) (1543413650419160601751053403569006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G018082P05LogArgument = N3.frac (3596917316829655157694779984062286626729) (1543413650419160601751053403569006250000) := rfl
  have hInt23 : (1543413650419160601751053403569006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1543413650419160601751053403569006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3596917316829655157694779984062286626729 : Int) * 1543413650419160601751053403569006250000 = (3596917316829655157694779984062286626729 : Int) * 1543413650419160601751053403569006250000 := rfl
  have hBridge26 : ((q11EdgeS002G018082P05U ^ 2) + (q11EdgeS002G018082Y ^ 2)) = q11EdgeS002G018082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G018082P05AtanArgument_exact : q11EdgeS002G018082P05U / q11EdgeS002G018082Y = q11EdgeS002G018082P05AtanArgument := by
  have hBridge1 : q11EdgeS002G018082P05U = N3.frac (59590869051005080973) (39286303598317322500) := rfl
  have hBridge2 : q11EdgeS002G018082Y = N3.frac (2708376416250000) (15714521439326929) := rfl
  have hInt3 : (39286303598317322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15714521439326929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6770941040625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2708376416250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (59590869051005080973 : Int) * 15714521439326929 * (6770941040625000000 : Int) = (59590869051005080973 : Int) * 39286303598317322500 * (2708376416250000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G018082P05U / q11EdgeS002G018082Y) = N3.frac (59590869051005080973) (6770941040625000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G018082P05AtanArgument = N3.frac (59590869051005080973) (6770941040625000000) := rfl
  have hInt10 : (6770941040625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6770941040625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (59590869051005080973 : Int) * 6770941040625000000 = (59590869051005080973 : Int) * 6770941040625000000 := rfl
  have hBridge13 : (q11EdgeS002G018082P05U / q11EdgeS002G018082Y) = q11EdgeS002G018082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G018082P05LogK : Int := 1
def q11EdgeS002G018082P05LogDown : Rat := ((1281203005081 : Rat) / 1099511627776)
def q11EdgeS002G018082P05LogUp : Rat := ((640601502541 : Rat) / 549755813888)
def q11EdgeS002G018082P05LogY : Rat := ((181691377305 : Rat) / 2380714632857)
theorem q11EdgeS002G018082P05LogK_exact : logRed q11EdgeS002G018082P05LogArgument = q11EdgeS002G018082P05LogK := by
  have hBridge1 : q11EdgeS002G018082P05LogArgument = N3.frac (3596917316829655157694779984062286626729) (1543413650419160601751053403569006250000) := rfl
  have hInt2 : (1543413650419160601751053403569006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (761757754452294778053244596169110203369 : Int) * 3596917316829655157694779984062286626729 + (-1775272401844189459372984053705877895869 : Int) * 1543413650419160601751053403569006250000 = 1 := rfl
  have hBridge4 : q11EdgeS002G018082P05LogArgument.num = (3596917316829655157694779984062286626729 : Int) ∧ q11EdgeS002G018082P05LogArgument.den = (1543413650419160601751053403569006250000 : Nat) := N3.canonical hInt2 (761757754452294778053244596169110203369) (-1775272401844189459372984053705877895869) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 131 ≤ 3596917316829655157694779984062286626729 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3596917316829655157694779984062286626729 : Nat) < 2 ^ (131 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3596917316829655157694779984062286626729 = 131 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 1543413650419160601751053403569006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1543413650419160601751053403569006250000 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1543413650419160601751053403569006250000 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1543413650419160601751053403569006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3086827300838321203502106807138012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3596917316829655157694779984062286626729 : Int) * 1 * (3086827300838321203502106807138012500000 : Int) = (3596917316829655157694779984062286626729 : Int) * 1543413650419160601751053403569006250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G018082P05LogArgument / pow2z (1 : Int)) = N3.frac (3596917316829655157694779984062286626729) (3086827300838321203502106807138012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3086827300838321203502106807138012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3086827300838321203502106807138012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3596917316829655157694779984062286626729 : Int) * 3 ≤ (4 : Int) * 3086827300838321203502106807138012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1556557252864319340924087276365190119813 rfl
  have hBridge42 : (q11EdgeS002G018082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (3086827300838321203502106807138012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3086827300838321203502106807138012499999 rfl
  have hInt45 : (2 : Int) * 3086827300838321203502106807138012500000 ≤ (3596917316829655157694779984062286626729 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4617097348812323066080126337910834880187 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G018082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (131 : Int) - 130 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G018082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G018082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3596917316829655157694779984062286626729 : Int) - (Nat.log2 1543413650419160601751053403569006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G018082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS002G018082P05LogDown_exact : rdn (q11EdgeS002G018082P05LogArgument / pow2z q11EdgeS002G018082P05LogK) = q11EdgeS002G018082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G018082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G018082P05LogK]
  have hBridge8 : pow2z q11EdgeS002G018082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082P05LogArgument = N3.frac (3596917316829655157694779984062286626729) (1543413650419160601751053403569006250000) := rfl
  have hInt10 : (1543413650419160601751053403569006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3086827300838321203502106807138012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3596917316829655157694779984062286626729 : Int) * 1 * (3086827300838321203502106807138012500000 : Int) = (3596917316829655157694779984062286626729 : Int) * 1543413650419160601751053403569006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082P05LogArgument / pow2z q11EdgeS002G018082P05LogK) = N3.frac (3596917316829655157694779984062286626729) (3086827300838321203502106807138012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3086827300838321203502106807138012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1281203005081 : Int) * 3086827300838321203502106807138012500000 ≤ (3596917316829655157694779984062286626729 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2927305695721729434660389821737387924704 rfl
  have hInt18 : (3596917316829655157694779984062286626729 : Int) * 1099511627776 < ((1281203005081 : Int)+1) * 3086827300838321203502106807138012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 159521605116591768841716985400624575295 rfl
  have hBridge19 : (rdn (q11EdgeS002G018082P05LogArgument / pow2z q11EdgeS002G018082P05LogK)) = N3.frac (1281203005081) 1099511627776 := root129_rdn_cert (1281203005081 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G018082P05LogDown = N3.frac (1281203005081) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1281203005081 : Int) * 1099511627776 = (1281203005081 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G018082P05LogArgument / pow2z q11EdgeS002G018082P05LogK)) = q11EdgeS002G018082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G018082P05LogUp_exact : rup (q11EdgeS002G018082P05LogArgument / pow2z q11EdgeS002G018082P05LogK) = q11EdgeS002G018082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G018082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G018082P05LogK]
  have hBridge8 : pow2z q11EdgeS002G018082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082P05LogArgument = N3.frac (3596917316829655157694779984062286626729) (1543413650419160601751053403569006250000) := rfl
  have hInt10 : (1543413650419160601751053403569006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3086827300838321203502106807138012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3596917316829655157694779984062286626729 : Int) * 1 * (3086827300838321203502106807138012500000 : Int) = (3596917316829655157694779984062286626729 : Int) * 1543413650419160601751053403569006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082P05LogArgument / pow2z q11EdgeS002G018082P05LogK) = N3.frac (3596917316829655157694779984062286626729) (3086827300838321203502106807138012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3086827300838321203502106807138012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1281203005082 : Int)-1) * 3086827300838321203502106807138012500000 < (3596917316829655157694779984062286626729 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2927305695721729434660389821737387924703 rfl
  have hInt18 : (3596917316829655157694779984062286626729 : Int) * 1099511627776 ≤ (1281203005082 : Int) * 3086827300838321203502106807138012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 159521605116591768841716985400624575296 rfl
  have hBridge19 : (rup (q11EdgeS002G018082P05LogArgument / pow2z q11EdgeS002G018082P05LogK)) = N3.frac (1281203005082) 1099511627776 := root129_rup_cert (1281203005082 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G018082P05LogUp = N3.frac (640601502541) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1281203005082 : Int) * 549755813888 = (640601502541 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G018082P05LogArgument / pow2z q11EdgeS002G018082P05LogK)) = q11EdgeS002G018082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G018082P05LogY_exact : logCoordinate q11EdgeS002G018082P05LogDown = q11EdgeS002G018082P05LogY := by
  have hBridge1 : q11EdgeS002G018082P05LogDown = N3.frac (1281203005081) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1281203005081 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (181691377305 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G018082P05LogDown - (1 : Rat)) = N3.frac (181691377305) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1281203005081 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2380714632857 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G018082P05LogDown + (1 : Rat)) = N3.frac (2380714632857) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2380714632857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2380714632857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (181691377305 : Int) * 1099511627776 * (2380714632857 : Int) = (181691377305 : Int) * 1099511627776 * (2380714632857 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G018082P05LogDown - (1 : Rat)) / (q11EdgeS002G018082P05LogDown + (1 : Rat))) = N3.frac (181691377305) (2380714632857) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G018082P05LogDown = ((q11EdgeS002G018082P05LogDown - (1 : Rat)) / (q11EdgeS002G018082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G018082P05LogDown = N3.frac (181691377305) (2380714632857) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G018082P05LogY = N3.frac (181691377305) (2380714632857) := rfl
  have hInt23 : (2380714632857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2380714632857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (181691377305 : Int) * 2380714632857 = (181691377305 : Int) * 2380714632857 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G018082P05LogDown = q11EdgeS002G018082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G018082P05LogH0 : Rat := ((451241929520123459965929499976770216667021036655660918921196619020209077531120591334817194273411780498296347135179284689885148 : Rat) / 450364487916336534975543547180614290656820971488455399063639642524938087409626163304467429828527681366209074876873547743818173)
def q11EdgeS002G018082P05LogH1 : Rat := ((79739010689250914294916388316426755551181560665896675617280129844450243430463197408340677569503943597 : Rat) / 238380491214986851759089325794491449133794936941436114027529955818889644664973588098057732063195931431)
def q11EdgeS002G018082P05LogH2 : Rat := ((14078163849858863885945139986763511982453477423317661266992248883443171697248 : Rat) / 70097862850311735579444664025214196527869862801029152196686851774211464966865)
def q11EdgeS002G018082P05LogH3 : Rat := ((354972202961241353486762763381375558652889473613911 : Rat) / 2473546564722671477193931106062848181408596102895277)
def q11EdgeS002G018082P05LogH4 : Rat := ((62642929603376734165374164 : Rat) / 561112414146844590094262451)
def q11EdgeS002G018082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G018082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G018082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G018082P05LogP1 : Rat := ((33011756586987869063025 : Rat) / 5667802163099440303982449)
def q11EdgeS002G018082P05LogP2 : Rat := ((1089776072958536961491818270950981891422150625 : Rat) / 32123981360034694509012092286530495862449300037601)
def q11EdgeS002G018082P05LogP3 : Rat := ((35975422454830755111552574139004961958849839857910708472649168140625 : Rat) / 182072371039770741764791335130426484487973669613062732978407407205744064849)
def q11EdgeS002G018082P05LogP4 : Rat := ((1187611889192930474441531057455553003199466339790543894529007727946688580476874900187890625 : Rat) / 1031950178419856501121598812963166446466644748664225601850779029519002790757461420337912260013835201)
def q11EdgeS002G018082P05LogP5 : Rat := ((39205154605849829858499687909122420251517116600119682911008971102932498291338145362122848692620158158169931640625 : Rat) / 5848889453458916038643422690657328450088584045304615572255060292531663472852287835122953634136723134626091881517838282387249)
def q11EdgeS002G018082P05LogP6 : Rat := ((1294231020803540914304537655019088381245319637059617369536241958472474121123338994827970932402006543537250392416510769024802519775390625 : Rat) / 33150348296043947500670277315426406345778746182845720987077849520235410830539317753580368002316927903128121329141861415292897967430493306589517392801)
theorem q11EdgeS002G018082P05LogH6_exact : hsum (q11EdgeS002G018082P05LogY ^ 2) 6 0 = q11EdgeS002G018082P05LogH6 := by
  have hBridge1 : q11EdgeS002G018082P05LogY = N3.frac (181691377305) (2380714632857) := rfl
  have hInt2 : (2380714632857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2380714632857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5667802163099440303982449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (181691377305 : Int) * (181691377305 : Int) * (5667802163099440303982449 : Int) = (33011756586987869063025 : Int) * 2380714632857 * 2380714632857 := rfl
  have hBridge6 : (q11EdgeS002G018082P05LogY * q11EdgeS002G018082P05LogY) = N3.frac (33011756586987869063025) (5667802163099440303982449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P05LogY ^ 2) = (q11EdgeS002G018082P05LogY * q11EdgeS002G018082P05LogY) := pow_two q11EdgeS002G018082P05LogY
  have hBridge8 : (q11EdgeS002G018082P05LogY ^ 2) = N3.frac (33011756586987869063025) (5667802163099440303982449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G018082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G018082P05LogH5_exact : hsum (q11EdgeS002G018082P05LogY ^ 2) 5 1 = q11EdgeS002G018082P05LogH5 := by
  have hBridge1 : q11EdgeS002G018082P05LogY = N3.frac (181691377305) (2380714632857) := rfl
  have hInt2 : (2380714632857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2380714632857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5667802163099440303982449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (181691377305 : Int) * (181691377305 : Int) * (5667802163099440303982449 : Int) = (33011756586987869063025 : Int) * 2380714632857 * 2380714632857 := rfl
  have hBridge6 : (q11EdgeS002G018082P05LogY * q11EdgeS002G018082P05LogY) = N3.frac (33011756586987869063025) (5667802163099440303982449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P05LogY ^ 2) = (q11EdgeS002G018082P05LogY * q11EdgeS002G018082P05LogY) := pow_two q11EdgeS002G018082P05LogY
  have hBridge8 : (q11EdgeS002G018082P05LogY ^ 2) = N3.frac (33011756586987869063025) (5667802163099440303982449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5667802163099440303982449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33011756586987869063025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5667802163099440303982449 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G018082P05LogY ^ 2) * q11EdgeS002G018082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G018082P05LogY ^ 2) * q11EdgeS002G018082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G018082P05LogY ^ 2) * q11EdgeS002G018082P05LogH6)) = q11EdgeS002G018082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082P05LogY ^ 2) 5 0 q11EdgeS002G018082P05LogH6 q11EdgeS002G018082P05LogH5 q11EdgeS002G018082P05LogH6_exact hBridge32
theorem q11EdgeS002G018082P05LogH4_exact : hsum (q11EdgeS002G018082P05LogY ^ 2) 4 2 = q11EdgeS002G018082P05LogH4 := by
  have hBridge1 : q11EdgeS002G018082P05LogY = N3.frac (181691377305) (2380714632857) := rfl
  have hInt2 : (2380714632857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2380714632857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5667802163099440303982449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (181691377305 : Int) * (181691377305 : Int) * (5667802163099440303982449 : Int) = (33011756586987869063025 : Int) * 2380714632857 * 2380714632857 := rfl
  have hBridge6 : (q11EdgeS002G018082P05LogY * q11EdgeS002G018082P05LogY) = N3.frac (33011756586987869063025) (5667802163099440303982449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P05LogY ^ 2) = (q11EdgeS002G018082P05LogY * q11EdgeS002G018082P05LogY) := pow_two q11EdgeS002G018082P05LogY
  have hBridge8 : (q11EdgeS002G018082P05LogY ^ 2) = N3.frac (33011756586987869063025) (5667802163099440303982449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082P05LogH4 = N3.frac (62642929603376734165374164) (561112414146844590094262451) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5667802163099440303982449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62345823794093843343806939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33011756586987869063025 : Int) * (1 : Int) * (62345823794093843343806939 : Int) = (33011756586987869063025 : Int) * 5667802163099440303982449 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G018082P05LogY ^ 2) * q11EdgeS002G018082P05LogH5) = N3.frac (33011756586987869063025) (62345823794093843343806939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62345823794093843343806939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (561112414146844590094262451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62345823794093843343806939 + (33011756586987869063025 : Int) * 9) * (561112414146844590094262451 : Int) = (62642929603376734165374164 : Int) * 9 * 62345823794093843343806939 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G018082P05LogY ^ 2) * q11EdgeS002G018082P05LogH5)) = N3.frac (62642929603376734165374164) (561112414146844590094262451) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (561112414146844590094262451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (561112414146844590094262451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62642929603376734165374164 : Int) * 561112414146844590094262451 = (62642929603376734165374164 : Int) * 561112414146844590094262451 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G018082P05LogY ^ 2) * q11EdgeS002G018082P05LogH5)) = q11EdgeS002G018082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082P05LogY ^ 2) 4 1 q11EdgeS002G018082P05LogH5 q11EdgeS002G018082P05LogH4 q11EdgeS002G018082P05LogH5_exact hBridge32
theorem q11EdgeS002G018082P05LogH3_exact : hsum (q11EdgeS002G018082P05LogY ^ 2) 3 3 = q11EdgeS002G018082P05LogH3 := by
  have hBridge1 : q11EdgeS002G018082P05LogY = N3.frac (181691377305) (2380714632857) := rfl
  have hInt2 : (2380714632857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2380714632857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5667802163099440303982449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (181691377305 : Int) * (181691377305 : Int) * (5667802163099440303982449 : Int) = (33011756586987869063025 : Int) * 2380714632857 * 2380714632857 := rfl
  have hBridge6 : (q11EdgeS002G018082P05LogY * q11EdgeS002G018082P05LogY) = N3.frac (33011756586987869063025) (5667802163099440303982449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P05LogY ^ 2) = (q11EdgeS002G018082P05LogY * q11EdgeS002G018082P05LogY) := pow_two q11EdgeS002G018082P05LogY
  have hBridge8 : (q11EdgeS002G018082P05LogY ^ 2) = N3.frac (33011756586987869063025) (5667802163099440303982449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082P05LogH3 = N3.frac (354972202961241353486762763381375558652889473613911) (2473546564722671477193931106062848181408596102895277) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082P05LogH4 = N3.frac (62642929603376734165374164) (561112414146844590094262451) := rfl
  have hInt19 : (5667802163099440303982449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (561112414146844590094262451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (353363794960381639599133015151835454486942300413611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33011756586987869063025 : Int) * (62642929603376734165374164 : Int) * (353363794960381639599133015151835454486942300413611 : Int) = (229772571551387698232821175648586309421024742900 : Int) * 5667802163099440303982449 * 561112414146844590094262451 := rfl
  have hBridge23 : ((q11EdgeS002G018082P05LogY ^ 2) * q11EdgeS002G018082P05LogH4) = N3.frac (229772571551387698232821175648586309421024742900) (353363794960381639599133015151835454486942300413611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (353363794960381639599133015151835454486942300413611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2473546564722671477193931106062848181408596102895277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 353363794960381639599133015151835454486942300413611 + (229772571551387698232821175648586309421024742900 : Int) * 7) * (2473546564722671477193931106062848181408596102895277 : Int) = (354972202961241353486762763381375558652889473613911 : Int) * 7 * 353363794960381639599133015151835454486942300413611 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G018082P05LogY ^ 2) * q11EdgeS002G018082P05LogH4)) = N3.frac (354972202961241353486762763381375558652889473613911) (2473546564722671477193931106062848181408596102895277) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2473546564722671477193931106062848181408596102895277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2473546564722671477193931106062848181408596102895277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (354972202961241353486762763381375558652889473613911 : Int) * 2473546564722671477193931106062848181408596102895277 = (354972202961241353486762763381375558652889473613911 : Int) * 2473546564722671477193931106062848181408596102895277 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G018082P05LogY ^ 2) * q11EdgeS002G018082P05LogH4)) = q11EdgeS002G018082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082P05LogY ^ 2) 3 2 q11EdgeS002G018082P05LogH4 q11EdgeS002G018082P05LogH3 q11EdgeS002G018082P05LogH4_exact hBridge32
theorem q11EdgeS002G018082P05LogH2_exact : hsum (q11EdgeS002G018082P05LogY ^ 2) 2 4 = q11EdgeS002G018082P05LogH2 := by
  have hBridge1 : q11EdgeS002G018082P05LogY = N3.frac (181691377305) (2380714632857) := rfl
  have hInt2 : (2380714632857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2380714632857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5667802163099440303982449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (181691377305 : Int) * (181691377305 : Int) * (5667802163099440303982449 : Int) = (33011756586987869063025 : Int) * 2380714632857 * 2380714632857 := rfl
  have hBridge6 : (q11EdgeS002G018082P05LogY * q11EdgeS002G018082P05LogY) = N3.frac (33011756586987869063025) (5667802163099440303982449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P05LogY ^ 2) = (q11EdgeS002G018082P05LogY * q11EdgeS002G018082P05LogY) := pow_two q11EdgeS002G018082P05LogY
  have hBridge8 : (q11EdgeS002G018082P05LogY ^ 2) = N3.frac (33011756586987869063025) (5667802163099440303982449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082P05LogH2 = N3.frac (14078163849858863885945139986763511982453477423317661266992248883443171697248) (70097862850311735579444664025214196527869862801029152196686851774211464966865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082P05LogH3 = N3.frac (354972202961241353486762763381375558652889473613911) (2473546564722671477193931106062848181408596102895277) := rfl
  have hInt19 : (5667802163099440303982449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2473546564722671477193931106062848181408596102895277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14019572570062347115888932805042839305573972560205830439337370354842292993373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33011756586987869063025 : Int) * (354972202961241353486762763381375558652889473613911 : Int) * (14019572570062347115888932805042839305573972560205830439337370354842292993373 : Int) = (11718255959303354011241436344134535375900972622366165530975705720175740775 : Int) * 5667802163099440303982449 * 2473546564722671477193931106062848181408596102895277 := rfl
  have hBridge23 : ((q11EdgeS002G018082P05LogY ^ 2) * q11EdgeS002G018082P05LogH3) = N3.frac (11718255959303354011241436344134535375900972622366165530975705720175740775) (14019572570062347115888932805042839305573972560205830439337370354842292993373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14019572570062347115888932805042839305573972560205830439337370354842292993373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (70097862850311735579444664025214196527869862801029152196686851774211464966865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14019572570062347115888932805042839305573972560205830439337370354842292993373 + (11718255959303354011241436344134535375900972622366165530975705720175740775 : Int) * 5) * (70097862850311735579444664025214196527869862801029152196686851774211464966865 : Int) = (14078163849858863885945139986763511982453477423317661266992248883443171697248 : Int) * 5 * 14019572570062347115888932805042839305573972560205830439337370354842292993373 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G018082P05LogY ^ 2) * q11EdgeS002G018082P05LogH3)) = N3.frac (14078163849858863885945139986763511982453477423317661266992248883443171697248) (70097862850311735579444664025214196527869862801029152196686851774211464966865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (70097862850311735579444664025214196527869862801029152196686851774211464966865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (70097862850311735579444664025214196527869862801029152196686851774211464966865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14078163849858863885945139986763511982453477423317661266992248883443171697248 : Int) * 70097862850311735579444664025214196527869862801029152196686851774211464966865 = (14078163849858863885945139986763511982453477423317661266992248883443171697248 : Int) * 70097862850311735579444664025214196527869862801029152196686851774211464966865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G018082P05LogY ^ 2) * q11EdgeS002G018082P05LogH3)) = q11EdgeS002G018082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082P05LogY ^ 2) 2 3 q11EdgeS002G018082P05LogH3 q11EdgeS002G018082P05LogH2 q11EdgeS002G018082P05LogH3_exact hBridge32
theorem q11EdgeS002G018082P05LogH1_exact : hsum (q11EdgeS002G018082P05LogY ^ 2) 1 5 = q11EdgeS002G018082P05LogH1 := by
  have hBridge1 : q11EdgeS002G018082P05LogY = N3.frac (181691377305) (2380714632857) := rfl
  have hInt2 : (2380714632857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2380714632857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5667802163099440303982449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (181691377305 : Int) * (181691377305 : Int) * (5667802163099440303982449 : Int) = (33011756586987869063025 : Int) * 2380714632857 * 2380714632857 := rfl
  have hBridge6 : (q11EdgeS002G018082P05LogY * q11EdgeS002G018082P05LogY) = N3.frac (33011756586987869063025) (5667802163099440303982449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P05LogY ^ 2) = (q11EdgeS002G018082P05LogY * q11EdgeS002G018082P05LogY) := pow_two q11EdgeS002G018082P05LogY
  have hBridge8 : (q11EdgeS002G018082P05LogY ^ 2) = N3.frac (33011756586987869063025) (5667802163099440303982449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082P05LogH1 = N3.frac (79739010689250914294916388316426755551181560665896675617280129844450243430463197408340677569503943597) (238380491214986851759089325794491449133794936941436114027529955818889644664973588098057732063195931431) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082P05LogH2 = N3.frac (14078163849858863885945139986763511982453477423317661266992248883443171697248) (70097862850311735579444664025214196527869862801029152196686851774211464966865) := rfl
  have hInt19 : (5667802163099440303982449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (70097862850311735579444664025214196527869862801029152196686851774211464966865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (79460163738328950586363108598163816377931645647145371342509985272963214888324529366019244021065310477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33011756586987869063025 : Int) * (14078163849858863885945139986763511982453477423317661266992248883443171697248 : Int) * (79460163738328950586363108598163816377931645647145371342509985272963214888324529366019244021065310477 : Int) = (92948983640654569517759906087646391083305006250434758256714857162342847379556014107144516146211040 : Int) * 5667802163099440303982449 * 70097862850311735579444664025214196527869862801029152196686851774211464966865 := rfl
  have hBridge23 : ((q11EdgeS002G018082P05LogY ^ 2) * q11EdgeS002G018082P05LogH2) = N3.frac (92948983640654569517759906087646391083305006250434758256714857162342847379556014107144516146211040) (79460163738328950586363108598163816377931645647145371342509985272963214888324529366019244021065310477) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (79460163738328950586363108598163816377931645647145371342509985272963214888324529366019244021065310477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (238380491214986851759089325794491449133794936941436114027529955818889644664973588098057732063195931431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 79460163738328950586363108598163816377931645647145371342509985272963214888324529366019244021065310477 + (92948983640654569517759906087646391083305006250434758256714857162342847379556014107144516146211040 : Int) * 3) * (238380491214986851759089325794491449133794936941436114027529955818889644664973588098057732063195931431 : Int) = (79739010689250914294916388316426755551181560665896675617280129844450243430463197408340677569503943597 : Int) * 3 * 79460163738328950586363108598163816377931645647145371342509985272963214888324529366019244021065310477 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G018082P05LogY ^ 2) * q11EdgeS002G018082P05LogH2)) = N3.frac (79739010689250914294916388316426755551181560665896675617280129844450243430463197408340677569503943597) (238380491214986851759089325794491449133794936941436114027529955818889644664973588098057732063195931431) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (238380491214986851759089325794491449133794936941436114027529955818889644664973588098057732063195931431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (238380491214986851759089325794491449133794936941436114027529955818889644664973588098057732063195931431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (79739010689250914294916388316426755551181560665896675617280129844450243430463197408340677569503943597 : Int) * 238380491214986851759089325794491449133794936941436114027529955818889644664973588098057732063195931431 = (79739010689250914294916388316426755551181560665896675617280129844450243430463197408340677569503943597 : Int) * 238380491214986851759089325794491449133794936941436114027529955818889644664973588098057732063195931431 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G018082P05LogY ^ 2) * q11EdgeS002G018082P05LogH2)) = q11EdgeS002G018082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082P05LogY ^ 2) 1 4 q11EdgeS002G018082P05LogH2 q11EdgeS002G018082P05LogH1 q11EdgeS002G018082P05LogH2_exact hBridge32
theorem q11EdgeS002G018082P05LogH0_exact : hsum (q11EdgeS002G018082P05LogY ^ 2) 0 6 = q11EdgeS002G018082P05LogH0 := by
  have hBridge1 : q11EdgeS002G018082P05LogY = N3.frac (181691377305) (2380714632857) := rfl
  have hInt2 : (2380714632857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2380714632857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5667802163099440303982449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (181691377305 : Int) * (181691377305 : Int) * (5667802163099440303982449 : Int) = (33011756586987869063025 : Int) * 2380714632857 * 2380714632857 := rfl
  have hBridge6 : (q11EdgeS002G018082P05LogY * q11EdgeS002G018082P05LogY) = N3.frac (33011756586987869063025) (5667802163099440303982449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P05LogY ^ 2) = (q11EdgeS002G018082P05LogY * q11EdgeS002G018082P05LogY) := pow_two q11EdgeS002G018082P05LogY
  have hBridge8 : (q11EdgeS002G018082P05LogY ^ 2) = N3.frac (33011756586987869063025) (5667802163099440303982449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082P05LogH0 = N3.frac (451241929520123459965929499976770216667021036655660918921196619020209077531120591334817194273411780498296347135179284689885148) (450364487916336534975543547180614290656820971488455399063639642524938087409626163304467429828527681366209074876873547743818173) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082P05LogH1 = N3.frac (79739010689250914294916388316426755551181560665896675617280129844450243430463197408340677569503943597) (238380491214986851759089325794491449133794936941436114027529955818889644664973588098057732063195931431) := rfl
  have hInt19 : (5667802163099440303982449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (238380491214986851759089325794491449133794936941436114027529955818889644664973588098057732063195931431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (450364487916336534975543547180614290656820971488455399063639642524938087409626163304467429828527681366209074876873547743818173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33011756586987869063025 : Int) * (79739010689250914294916388316426755551181560665896675617280129844450243430463197408340677569503943597 : Int) * (450364487916336534975543547180614290656820971488455399063639642524938087409626163304467429828527681366209074876873547743818173 : Int) = (877441603786924990385952796155926010200065167205519857556976495270990121494428030349764444884099132087272258305736946066975 : Int) * 5667802163099440303982449 * 238380491214986851759089325794491449133794936941436114027529955818889644664973588098057732063195931431 := rfl
  have hBridge23 : ((q11EdgeS002G018082P05LogY ^ 2) * q11EdgeS002G018082P05LogH1) = N3.frac (877441603786924990385952796155926010200065167205519857556976495270990121494428030349764444884099132087272258305736946066975) (450364487916336534975543547180614290656820971488455399063639642524938087409626163304467429828527681366209074876873547743818173) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (450364487916336534975543547180614290656820971488455399063639642524938087409626163304467429828527681366209074876873547743818173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (450364487916336534975543547180614290656820971488455399063639642524938087409626163304467429828527681366209074876873547743818173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 450364487916336534975543547180614290656820971488455399063639642524938087409626163304467429828527681366209074876873547743818173 + (877441603786924990385952796155926010200065167205519857556976495270990121494428030349764444884099132087272258305736946066975 : Int) * 1) * (450364487916336534975543547180614290656820971488455399063639642524938087409626163304467429828527681366209074876873547743818173 : Int) = (451241929520123459965929499976770216667021036655660918921196619020209077531120591334817194273411780498296347135179284689885148 : Int) * 1 * 450364487916336534975543547180614290656820971488455399063639642524938087409626163304467429828527681366209074876873547743818173 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G018082P05LogY ^ 2) * q11EdgeS002G018082P05LogH1)) = N3.frac (451241929520123459965929499976770216667021036655660918921196619020209077531120591334817194273411780498296347135179284689885148) (450364487916336534975543547180614290656820971488455399063639642524938087409626163304467429828527681366209074876873547743818173) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (450364487916336534975543547180614290656820971488455399063639642524938087409626163304467429828527681366209074876873547743818173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (450364487916336534975543547180614290656820971488455399063639642524938087409626163304467429828527681366209074876873547743818173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (451241929520123459965929499976770216667021036655660918921196619020209077531120591334817194273411780498296347135179284689885148 : Int) * 450364487916336534975543547180614290656820971488455399063639642524938087409626163304467429828527681366209074876873547743818173 = (451241929520123459965929499976770216667021036655660918921196619020209077531120591334817194273411780498296347135179284689885148 : Int) * 450364487916336534975543547180614290656820971488455399063639642524938087409626163304467429828527681366209074876873547743818173 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G018082P05LogY ^ 2) * q11EdgeS002G018082P05LogH1)) = q11EdgeS002G018082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082P05LogY ^ 2) 0 5 q11EdgeS002G018082P05LogH1 q11EdgeS002G018082P05LogH0 q11EdgeS002G018082P05LogH1_exact hBridge32
theorem q11EdgeS002G018082P05LogP0_exact : (q11EdgeS002G018082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G018082P05LogP0 := by
  have hBridge1 : q11EdgeS002G018082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G018082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G018082P05LogP1_exact : (q11EdgeS002G018082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G018082P05LogP1 := by
  have hBridge1 : q11EdgeS002G018082P05LogP1 = N3.frac (33011756586987869063025) (5667802163099440303982449) := rfl
  have hBridge2 : q11EdgeS002G018082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G018082P05LogY = N3.frac (181691377305) (2380714632857) := rfl
  have hInt4 : (2380714632857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2380714632857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5667802163099440303982449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (181691377305 : Int) * (181691377305 : Int) * (5667802163099440303982449 : Int) = (33011756586987869063025 : Int) * 2380714632857 * 2380714632857 := rfl
  have hBridge8 : (q11EdgeS002G018082P05LogY * q11EdgeS002G018082P05LogY) = N3.frac (33011756586987869063025) (5667802163099440303982449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P05LogY ^ 2) = (q11EdgeS002G018082P05LogY * q11EdgeS002G018082P05LogY) := pow_two q11EdgeS002G018082P05LogY
  have hBridge10 : (q11EdgeS002G018082P05LogY ^ 2) = N3.frac (33011756586987869063025) (5667802163099440303982449) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5667802163099440303982449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5667802163099440303982449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (33011756586987869063025 : Int) * (5667802163099440303982449 : Int) = (33011756586987869063025 : Int) * 1 * 5667802163099440303982449 := rfl
  have hBridge15 : (q11EdgeS002G018082P05LogP0 * (q11EdgeS002G018082P05LogY ^ 2)) = N3.frac (33011756586987869063025) (5667802163099440303982449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5667802163099440303982449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5667802163099440303982449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33011756586987869063025 : Int) * 5667802163099440303982449 = (33011756586987869063025 : Int) * 5667802163099440303982449 := rfl
  have hBridge19 : (q11EdgeS002G018082P05LogP0 * (q11EdgeS002G018082P05LogY ^ 2)) = q11EdgeS002G018082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P05LogY ^ 2) 0 q11EdgeS002G018082P05LogP0 q11EdgeS002G018082P05LogP1 q11EdgeS002G018082P05LogP0_exact hBridge19
theorem q11EdgeS002G018082P05LogP2_exact : (q11EdgeS002G018082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G018082P05LogP2 := by
  have hBridge1 : q11EdgeS002G018082P05LogP2 = N3.frac (1089776072958536961491818270950981891422150625) (32123981360034694509012092286530495862449300037601) := rfl
  have hBridge2 : q11EdgeS002G018082P05LogP1 = N3.frac (33011756586987869063025) (5667802163099440303982449) := rfl
  have hBridge3 : q11EdgeS002G018082P05LogY = N3.frac (181691377305) (2380714632857) := rfl
  have hInt4 : (2380714632857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2380714632857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5667802163099440303982449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (181691377305 : Int) * (181691377305 : Int) * (5667802163099440303982449 : Int) = (33011756586987869063025 : Int) * 2380714632857 * 2380714632857 := rfl
  have hBridge8 : (q11EdgeS002G018082P05LogY * q11EdgeS002G018082P05LogY) = N3.frac (33011756586987869063025) (5667802163099440303982449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P05LogY ^ 2) = (q11EdgeS002G018082P05LogY * q11EdgeS002G018082P05LogY) := pow_two q11EdgeS002G018082P05LogY
  have hBridge10 : (q11EdgeS002G018082P05LogY ^ 2) = N3.frac (33011756586987869063025) (5667802163099440303982449) := hBridge9.trans hBridge8
  have hInt11 : (5667802163099440303982449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5667802163099440303982449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32123981360034694509012092286530495862449300037601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33011756586987869063025 : Int) * (33011756586987869063025 : Int) * (32123981360034694509012092286530495862449300037601 : Int) = (1089776072958536961491818270950981891422150625 : Int) * 5667802163099440303982449 * 5667802163099440303982449 := rfl
  have hBridge15 : (q11EdgeS002G018082P05LogP1 * (q11EdgeS002G018082P05LogY ^ 2)) = N3.frac (1089776072958536961491818270950981891422150625) (32123981360034694509012092286530495862449300037601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32123981360034694509012092286530495862449300037601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32123981360034694509012092286530495862449300037601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1089776072958536961491818270950981891422150625 : Int) * 32123981360034694509012092286530495862449300037601 = (1089776072958536961491818270950981891422150625 : Int) * 32123981360034694509012092286530495862449300037601 := rfl
  have hBridge19 : (q11EdgeS002G018082P05LogP1 * (q11EdgeS002G018082P05LogY ^ 2)) = q11EdgeS002G018082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P05LogY ^ 2) 1 q11EdgeS002G018082P05LogP1 q11EdgeS002G018082P05LogP2 q11EdgeS002G018082P05LogP1_exact hBridge19
theorem q11EdgeS002G018082P05LogP3_exact : (q11EdgeS002G018082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G018082P05LogP3 := by
  have hBridge1 : q11EdgeS002G018082P05LogP3 = N3.frac (35975422454830755111552574139004961958849839857910708472649168140625) (182072371039770741764791335130426484487973669613062732978407407205744064849) := rfl
  have hBridge2 : q11EdgeS002G018082P05LogP2 = N3.frac (1089776072958536961491818270950981891422150625) (32123981360034694509012092286530495862449300037601) := rfl
  have hBridge3 : q11EdgeS002G018082P05LogY = N3.frac (181691377305) (2380714632857) := rfl
  have hInt4 : (2380714632857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2380714632857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5667802163099440303982449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (181691377305 : Int) * (181691377305 : Int) * (5667802163099440303982449 : Int) = (33011756586987869063025 : Int) * 2380714632857 * 2380714632857 := rfl
  have hBridge8 : (q11EdgeS002G018082P05LogY * q11EdgeS002G018082P05LogY) = N3.frac (33011756586987869063025) (5667802163099440303982449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P05LogY ^ 2) = (q11EdgeS002G018082P05LogY * q11EdgeS002G018082P05LogY) := pow_two q11EdgeS002G018082P05LogY
  have hBridge10 : (q11EdgeS002G018082P05LogY ^ 2) = N3.frac (33011756586987869063025) (5667802163099440303982449) := hBridge9.trans hBridge8
  have hInt11 : (32123981360034694509012092286530495862449300037601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5667802163099440303982449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (182072371039770741764791335130426484487973669613062732978407407205744064849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1089776072958536961491818270950981891422150625 : Int) * (33011756586987869063025 : Int) * (182072371039770741764791335130426484487973669613062732978407407205744064849 : Int) = (35975422454830755111552574139004961958849839857910708472649168140625 : Int) * 32123981360034694509012092286530495862449300037601 * 5667802163099440303982449 := rfl
  have hBridge15 : (q11EdgeS002G018082P05LogP2 * (q11EdgeS002G018082P05LogY ^ 2)) = N3.frac (35975422454830755111552574139004961958849839857910708472649168140625) (182072371039770741764791335130426484487973669613062732978407407205744064849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (182072371039770741764791335130426484487973669613062732978407407205744064849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (182072371039770741764791335130426484487973669613062732978407407205744064849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35975422454830755111552574139004961958849839857910708472649168140625 : Int) * 182072371039770741764791335130426484487973669613062732978407407205744064849 = (35975422454830755111552574139004961958849839857910708472649168140625 : Int) * 182072371039770741764791335130426484487973669613062732978407407205744064849 := rfl
  have hBridge19 : (q11EdgeS002G018082P05LogP2 * (q11EdgeS002G018082P05LogY ^ 2)) = q11EdgeS002G018082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P05LogY ^ 2) 2 q11EdgeS002G018082P05LogP2 q11EdgeS002G018082P05LogP3 q11EdgeS002G018082P05LogP2_exact hBridge19
theorem q11EdgeS002G018082P05LogP4_exact : (q11EdgeS002G018082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G018082P05LogP4 := by
  have hBridge1 : q11EdgeS002G018082P05LogP4 = N3.frac (1187611889192930474441531057455553003199466339790543894529007727946688580476874900187890625) (1031950178419856501121598812963166446466644748664225601850779029519002790757461420337912260013835201) := rfl
  have hBridge2 : q11EdgeS002G018082P05LogP3 = N3.frac (35975422454830755111552574139004961958849839857910708472649168140625) (182072371039770741764791335130426484487973669613062732978407407205744064849) := rfl
  have hBridge3 : q11EdgeS002G018082P05LogY = N3.frac (181691377305) (2380714632857) := rfl
  have hInt4 : (2380714632857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2380714632857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5667802163099440303982449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (181691377305 : Int) * (181691377305 : Int) * (5667802163099440303982449 : Int) = (33011756586987869063025 : Int) * 2380714632857 * 2380714632857 := rfl
  have hBridge8 : (q11EdgeS002G018082P05LogY * q11EdgeS002G018082P05LogY) = N3.frac (33011756586987869063025) (5667802163099440303982449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P05LogY ^ 2) = (q11EdgeS002G018082P05LogY * q11EdgeS002G018082P05LogY) := pow_two q11EdgeS002G018082P05LogY
  have hBridge10 : (q11EdgeS002G018082P05LogY ^ 2) = N3.frac (33011756586987869063025) (5667802163099440303982449) := hBridge9.trans hBridge8
  have hInt11 : (182072371039770741764791335130426484487973669613062732978407407205744064849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5667802163099440303982449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1031950178419856501121598812963166446466644748664225601850779029519002790757461420337912260013835201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35975422454830755111552574139004961958849839857910708472649168140625 : Int) * (33011756586987869063025 : Int) * (1031950178419856501121598812963166446466644748664225601850779029519002790757461420337912260013835201 : Int) = (1187611889192930474441531057455553003199466339790543894529007727946688580476874900187890625 : Int) * 182072371039770741764791335130426484487973669613062732978407407205744064849 * 5667802163099440303982449 := rfl
  have hBridge15 : (q11EdgeS002G018082P05LogP3 * (q11EdgeS002G018082P05LogY ^ 2)) = N3.frac (1187611889192930474441531057455553003199466339790543894529007727946688580476874900187890625) (1031950178419856501121598812963166446466644748664225601850779029519002790757461420337912260013835201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1031950178419856501121598812963166446466644748664225601850779029519002790757461420337912260013835201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1031950178419856501121598812963166446466644748664225601850779029519002790757461420337912260013835201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1187611889192930474441531057455553003199466339790543894529007727946688580476874900187890625 : Int) * 1031950178419856501121598812963166446466644748664225601850779029519002790757461420337912260013835201 = (1187611889192930474441531057455553003199466339790543894529007727946688580476874900187890625 : Int) * 1031950178419856501121598812963166446466644748664225601850779029519002790757461420337912260013835201 := rfl
  have hBridge19 : (q11EdgeS002G018082P05LogP3 * (q11EdgeS002G018082P05LogY ^ 2)) = q11EdgeS002G018082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P05LogY ^ 2) 3 q11EdgeS002G018082P05LogP3 q11EdgeS002G018082P05LogP4 q11EdgeS002G018082P05LogP3_exact hBridge19
theorem q11EdgeS002G018082P05LogP5_exact : (q11EdgeS002G018082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G018082P05LogP5 := by
  have hBridge1 : q11EdgeS002G018082P05LogP5 = N3.frac (39205154605849829858499687909122420251517116600119682911008971102932498291338145362122848692620158158169931640625) (5848889453458916038643422690657328450088584045304615572255060292531663472852287835122953634136723134626091881517838282387249) := rfl
  have hBridge2 : q11EdgeS002G018082P05LogP4 = N3.frac (1187611889192930474441531057455553003199466339790543894529007727946688580476874900187890625) (1031950178419856501121598812963166446466644748664225601850779029519002790757461420337912260013835201) := rfl
  have hBridge3 : q11EdgeS002G018082P05LogY = N3.frac (181691377305) (2380714632857) := rfl
  have hInt4 : (2380714632857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2380714632857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5667802163099440303982449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (181691377305 : Int) * (181691377305 : Int) * (5667802163099440303982449 : Int) = (33011756586987869063025 : Int) * 2380714632857 * 2380714632857 := rfl
  have hBridge8 : (q11EdgeS002G018082P05LogY * q11EdgeS002G018082P05LogY) = N3.frac (33011756586987869063025) (5667802163099440303982449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P05LogY ^ 2) = (q11EdgeS002G018082P05LogY * q11EdgeS002G018082P05LogY) := pow_two q11EdgeS002G018082P05LogY
  have hBridge10 : (q11EdgeS002G018082P05LogY ^ 2) = N3.frac (33011756586987869063025) (5667802163099440303982449) := hBridge9.trans hBridge8
  have hInt11 : (1031950178419856501121598812963166446466644748664225601850779029519002790757461420337912260013835201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5667802163099440303982449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5848889453458916038643422690657328450088584045304615572255060292531663472852287835122953634136723134626091881517838282387249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1187611889192930474441531057455553003199466339790543894529007727946688580476874900187890625 : Int) * (33011756586987869063025 : Int) * (5848889453458916038643422690657328450088584045304615572255060292531663472852287835122953634136723134626091881517838282387249 : Int) = (39205154605849829858499687909122420251517116600119682911008971102932498291338145362122848692620158158169931640625 : Int) * 1031950178419856501121598812963166446466644748664225601850779029519002790757461420337912260013835201 * 5667802163099440303982449 := rfl
  have hBridge15 : (q11EdgeS002G018082P05LogP4 * (q11EdgeS002G018082P05LogY ^ 2)) = N3.frac (39205154605849829858499687909122420251517116600119682911008971102932498291338145362122848692620158158169931640625) (5848889453458916038643422690657328450088584045304615572255060292531663472852287835122953634136723134626091881517838282387249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5848889453458916038643422690657328450088584045304615572255060292531663472852287835122953634136723134626091881517838282387249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5848889453458916038643422690657328450088584045304615572255060292531663472852287835122953634136723134626091881517838282387249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39205154605849829858499687909122420251517116600119682911008971102932498291338145362122848692620158158169931640625 : Int) * 5848889453458916038643422690657328450088584045304615572255060292531663472852287835122953634136723134626091881517838282387249 = (39205154605849829858499687909122420251517116600119682911008971102932498291338145362122848692620158158169931640625 : Int) * 5848889453458916038643422690657328450088584045304615572255060292531663472852287835122953634136723134626091881517838282387249 := rfl
  have hBridge19 : (q11EdgeS002G018082P05LogP4 * (q11EdgeS002G018082P05LogY ^ 2)) = q11EdgeS002G018082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P05LogY ^ 2) 4 q11EdgeS002G018082P05LogP4 q11EdgeS002G018082P05LogP5 q11EdgeS002G018082P05LogP4_exact hBridge19
theorem q11EdgeS002G018082P05LogP6_exact : (q11EdgeS002G018082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G018082P05LogP6 := by
  have hBridge1 : q11EdgeS002G018082P05LogP6 = N3.frac (1294231020803540914304537655019088381245319637059617369536241958472474121123338994827970932402006543537250392416510769024802519775390625) (33150348296043947500670277315426406345778746182845720987077849520235410830539317753580368002316927903128121329141861415292897967430493306589517392801) := rfl
  have hBridge2 : q11EdgeS002G018082P05LogP5 = N3.frac (39205154605849829858499687909122420251517116600119682911008971102932498291338145362122848692620158158169931640625) (5848889453458916038643422690657328450088584045304615572255060292531663472852287835122953634136723134626091881517838282387249) := rfl
  have hBridge3 : q11EdgeS002G018082P05LogY = N3.frac (181691377305) (2380714632857) := rfl
  have hInt4 : (2380714632857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2380714632857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5667802163099440303982449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (181691377305 : Int) * (181691377305 : Int) * (5667802163099440303982449 : Int) = (33011756586987869063025 : Int) * 2380714632857 * 2380714632857 := rfl
  have hBridge8 : (q11EdgeS002G018082P05LogY * q11EdgeS002G018082P05LogY) = N3.frac (33011756586987869063025) (5667802163099440303982449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P05LogY ^ 2) = (q11EdgeS002G018082P05LogY * q11EdgeS002G018082P05LogY) := pow_two q11EdgeS002G018082P05LogY
  have hBridge10 : (q11EdgeS002G018082P05LogY ^ 2) = N3.frac (33011756586987869063025) (5667802163099440303982449) := hBridge9.trans hBridge8
  have hInt11 : (5848889453458916038643422690657328450088584045304615572255060292531663472852287835122953634136723134626091881517838282387249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5667802163099440303982449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (33150348296043947500670277315426406345778746182845720987077849520235410830539317753580368002316927903128121329141861415292897967430493306589517392801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39205154605849829858499687909122420251517116600119682911008971102932498291338145362122848692620158158169931640625 : Int) * (33011756586987869063025 : Int) * (33150348296043947500670277315426406345778746182845720987077849520235410830539317753580368002316927903128121329141861415292897967430493306589517392801 : Int) = (1294231020803540914304537655019088381245319637059617369536241958472474121123338994827970932402006543537250392416510769024802519775390625 : Int) * 5848889453458916038643422690657328450088584045304615572255060292531663472852287835122953634136723134626091881517838282387249 * 5667802163099440303982449 := rfl
  have hBridge15 : (q11EdgeS002G018082P05LogP5 * (q11EdgeS002G018082P05LogY ^ 2)) = N3.frac (1294231020803540914304537655019088381245319637059617369536241958472474121123338994827970932402006543537250392416510769024802519775390625) (33150348296043947500670277315426406345778746182845720987077849520235410830539317753580368002316927903128121329141861415292897967430493306589517392801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (33150348296043947500670277315426406345778746182845720987077849520235410830539317753580368002316927903128121329141861415292897967430493306589517392801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (33150348296043947500670277315426406345778746182845720987077849520235410830539317753580368002316927903128121329141861415292897967430493306589517392801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1294231020803540914304537655019088381245319637059617369536241958472474121123338994827970932402006543537250392416510769024802519775390625 : Int) * 33150348296043947500670277315426406345778746182845720987077849520235410830539317753580368002316927903128121329141861415292897967430493306589517392801 = (1294231020803540914304537655019088381245319637059617369536241958472474121123338994827970932402006543537250392416510769024802519775390625 : Int) * 33150348296043947500670277315426406345778746182845720987077849520235410830539317753580368002316927903128121329141861415292897967430493306589517392801 := rfl
  have hBridge19 : (q11EdgeS002G018082P05LogP5 * (q11EdgeS002G018082P05LogY ^ 2)) = q11EdgeS002G018082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P05LogY ^ 2) 5 q11EdgeS002G018082P05LogP5 q11EdgeS002G018082P05LogP6 q11EdgeS002G018082P05LogP5_exact hBridge19
def q11EdgeS002G018082P05LogPositive : QI := ⟨((930275411953 : Rat) / 1099511627776), ((930275411955 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G018082P05LogPositive_exact : logPos q11EdgeS002G018082P05LogArgument q11EdgeS002G018082P05LogK = q11EdgeS002G018082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G018082P05LogArgument q11EdgeS002G018082P05LogK q11EdgeS002G018082P05LogDown q11EdgeS002G018082P05LogUp q11EdgeS002G018082P05LogY q11EdgeS002G018082P05LogH0 q11EdgeS002G018082P05LogP6 q11EdgeS002G018082P05LogPositive
    q11EdgeS002G018082P05LogDown_exact q11EdgeS002G018082P05LogUp_exact q11EdgeS002G018082P05LogY_exact q11EdgeS002G018082P05LogH0_exact q11EdgeS002G018082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082P05LogDown = N3.frac (1281203005081) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G018082P05LogUp = N3.frac (640601502541) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G018082P05LogY = N3.frac (181691377305) (2380714632857) := rfl
  have hBridge7 : q11EdgeS002G018082P05LogH0 = N3.frac (451241929520123459965929499976770216667021036655660918921196619020209077531120591334817194273411780498296347135179284689885148) (450364487916336534975543547180614290656820971488455399063639642524938087409626163304467429828527681366209074876873547743818173) := rfl
  have hBridge8 : q11EdgeS002G018082P05LogP6 = N3.frac (1294231020803540914304537655019088381245319637059617369536241958472474121123338994827970932402006543537250392416510769024802519775390625) (33150348296043947500670277315426406345778746182845720987077849520235410830539317753580368002316927903128121329141861415292897967430493306589517392801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1281203005081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1281203005080 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G018082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2380714632857 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2380714632856 rfl
  have hInt15 : (0 : Int) * 2380714632857 ≤ (181691377305 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 181691377305 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G018082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2380714632857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (450364487916336534975543547180614290656820971488455399063639642524938087409626163304467429828527681366209074876873547743818173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1072189326501571946796756695400111608448781024519916160195812273131908703234063925539016703112137689408615917861397630696939142425059510261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (181691377305 : Int) * (451241929520123459965929499976770216667021036655660918921196619020209077531120591334817194273411780498296347135179284689885148 : Int) * (1072189326501571946796756695400111608448781024519916160195812273131908703234063925539016703112137689408615917861397630696939142425059510261 : Int) = (81986767672276969154851759225309346171734318721375923383854148468491146925692829239668984427931945140147802517041115253409932342383766140 : Int) * 2380714632857 * 450364487916336534975543547180614290656820971488455399063639642524938087409626163304467429828527681366209074876873547743818173 := rfl
  have hBridge21 : (q11EdgeS002G018082P05LogY * q11EdgeS002G018082P05LogH0) = N3.frac (81986767672276969154851759225309346171734318721375923383854148468491146925692829239668984427931945140147802517041115253409932342383766140) (1072189326501571946796756695400111608448781024519916160195812273131908703234063925539016703112137689408615917861397630696939142425059510261) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1072189326501571946796756695400111608448781024519916160195812273131908703234063925539016703112137689408615917861397630696939142425059510261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1072189326501571946796756695400111608448781024519916160195812273131908703234063925539016703112137689408615917861397630696939142425059510261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (81986767672276969154851759225309346171734318721375923383854148468491146925692829239668984427931945140147802517041115253409932342383766140 : Int) * (1072189326501571946796756695400111608448781024519916160195812273131908703234063925539016703112137689408615917861397630696939142425059510261 : Int) = (163973535344553938309703518450618692343468637442751846767708296936982293851385658479337968855863890280295605034082230506819864684767532280 : Int) * 1 * 1072189326501571946796756695400111608448781024519916160195812273131908703234063925539016703112137689408615917861397630696939142425059510261 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G018082P05LogY * q11EdgeS002G018082P05LogH0)) = N3.frac (163973535344553938309703518450618692343468637442751846767708296936982293851385658479337968855863890280295605034082230506819864684767532280) (1072189326501571946796756695400111608448781024519916160195812273131908703234063925539016703112137689408615917861397630696939142425059510261) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2380714632857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (33150348296043947500670277315426406345778746182845720987077849520235410830539317753580368002316927903128121329141861415292897967430493306589517392801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (78921519272697942019595222020407752565893542710447340831224502161844339687637973309018347805878895538251804231940117454178605989650848416063658838607048569862457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (181691377305 : Int) * (1294231020803540914304537655019088381245319637059617369536241958472474121123338994827970932402006543537250392416510769024802519775390625 : Int) * (78921519272697942019595222020407752565893542710447340831224502161844339687637973309018347805878895538251804231940117454178605989650848416063658838607048569862457 : Int) = (235150616720651456540910422751653114053985055942324600267340950548594436997868855750708310246625620840905470370807568846481101523625221900634765625 : Int) * 2380714632857 * 33150348296043947500670277315426406345778746182845720987077849520235410830539317753580368002316927903128121329141861415292897967430493306589517392801 := rfl
  have hBridge31 : (q11EdgeS002G018082P05LogY * q11EdgeS002G018082P05LogP6) = N3.frac (235150616720651456540910422751653114053985055942324600267340950548594436997868855750708310246625620840905470370807568846481101523625221900634765625) (78921519272697942019595222020407752565893542710447340831224502161844339687637973309018347805878895538251804231940117454178605989650848416063658838607048569862457) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2380714632857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2380714632857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5667802163099440303982449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (181691377305 : Int) * (181691377305 : Int) * (5667802163099440303982449 : Int) = (33011756586987869063025 : Int) * 2380714632857 * 2380714632857 := rfl
  have hBridge36 : (q11EdgeS002G018082P05LogY * q11EdgeS002G018082P05LogY) = N3.frac (33011756586987869063025) (5667802163099440303982449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G018082P05LogY ^ 2) = (q11EdgeS002G018082P05LogY * q11EdgeS002G018082P05LogY) := pow_two q11EdgeS002G018082P05LogY
  have hBridge38 : (q11EdgeS002G018082P05LogY ^ 2) = N3.frac (33011756586987869063025) (5667802163099440303982449) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5667802163099440303982449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5667802163099440303982449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5667802163099440303982449 - (33011756586987869063025 : Int) * 1) * (5667802163099440303982449 : Int) = (5634790406512452434919424 : Int) * 1 * 5667802163099440303982449 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G018082P05LogY ^ 2)) = N3.frac (5634790406512452434919424) (5667802163099440303982449) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (78921519272697942019595222020407752565893542710447340831224502161844339687637973309018347805878895538251804231940117454178605989650848416063658838607048569862457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5667802163099440303982449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (78461845856313054295966946849978064676515128375226744821173751175028675910345435084000798120602125410154961231520035556211536954011300486873225177650848577093632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5634790406512452434919424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (235150616720651456540910422751653114053985055942324600267340950548594436997868855750708310246625620840905470370807568846481101523625221900634765625 : Int) * 5667802163099440303982449 * (78461845856313054295966946849978064676515128375226744821173751175028675910345435084000798120602125410154961231520035556211536954011300486873225177650848577093632 : Int) = (235150616720651456540910422751653114053985055942324600267340950548594436997868855750708310246625620840905470370807568846481101523625221900634765625 : Int) * 78921519272697942019595222020407752565893542710447340831224502161844339687637973309018347805878895538251804231940117454178605989650848416063658838607048569862457 * (5634790406512452434919424 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G018082P05LogY * q11EdgeS002G018082P05LogP6) / ((1 : Rat) - (q11EdgeS002G018082P05LogY ^ 2))) = N3.frac (235150616720651456540910422751653114053985055942324600267340950548594436997868855750708310246625620840905470370807568846481101523625221900634765625) (78461845856313054295966946849978064676515128375226744821173751175028675910345435084000798120602125410154961231520035556211536954011300486873225177650848577093632) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (78461845856313054295966946849978064676515128375226744821173751175028675910345435084000798120602125410154961231520035556211536954011300486873225177650848577093632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (39230922928156527147983473424989032338257564187613372410586875587514337955172717542000399060301062705077480615760017778105768477005650243436612588825424288546816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (235150616720651456540910422751653114053985055942324600267340950548594436997868855750708310246625620840905470370807568846481101523625221900634765625 : Int) * (39230922928156527147983473424989032338257564187613372410586875587514337955172717542000399060301062705077480615760017778105768477005650243436612588825424288546816 : Int) = (235150616720651456540910422751653114053985055942324600267340950548594436997868855750708310246625620840905470370807568846481101523625221900634765625 : Int) * 1 * 78461845856313054295966946849978064676515128375226744821173751175028675910345435084000798120602125410154961231520035556211536954011300486873225177650848577093632 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G018082P05LogY * q11EdgeS002G018082P05LogP6) / ((1 : Rat) - (q11EdgeS002G018082P05LogY ^ 2)))) = N3.frac (235150616720651456540910422751653114053985055942324600267340950548594436997868855750708310246625620840905470370807568846481101523625221900634765625) (39230922928156527147983473424989032338257564187613372410586875587514337955172717542000399060301062705077480615760017778105768477005650243436612588825424288546816) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS002G018082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G018082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS002G018082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G018082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((640601502541 : Int) * 1099511627776 - (1281203005081 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G018082P05LogUp - q11EdgeS002G018082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1281203005081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1281203005081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1281203005081 : Int) = (1 : Int) * 1099511627776 * (1281203005081 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G018082P05LogUp - q11EdgeS002G018082P05LogDown) / q11EdgeS002G018082P05LogDown) = N3.frac (1) (1281203005081) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1072189326501571946796756695400111608448781024519916160195812273131908703234063925539016703112137689408615917861397630696939142425059510261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (39230922928156527147983473424989032338257564187613372410586875587514337955172717542000399060301062705077480615760017778105768477005650243436612588825424288546816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3020781065468052590394727453724155490045832442446229675615189420238604022548299250734030727643181828290966007413521368914144172729435068744619169339557670218104832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((163973535344553938309703518450618692343468637442751846767708296936982293851385658479337968855863890280295605034082230506819864684767532280 : Int) * 39230922928156527147983473424989032338257564187613372410586875587514337955172717542000399060301062705077480615760017778105768477005650243436612588825424288546816 - (235150616720651456540910422751653114053985055942324600267340950548594436997868855750708310246625620840905470370807568846481101523625221900634765625 : Int) * 1072189326501571946796756695400111608448781024519916160195812273131908703234063925539016703112137689408615917861397630696939142425059510261) * (3020781065468052590394727453724155490045832442446229675615189420238604022548299250734030727643181828290966007413521368914144172729435068744619169339557670218104832 : Int) = (461978251940693430095860580118703733100491642944997737278126366122468834404590484482051143919604462611989412084291291264380292536284430550383389652407287682550235 : Int) * 1072189326501571946796756695400111608448781024519916160195812273131908703234063925539016703112137689408615917861397630696939142425059510261 * 39230922928156527147983473424989032338257564187613372410586875587514337955172717542000399060301062705077480615760017778105768477005650243436612588825424288546816 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G018082P05LogY * q11EdgeS002G018082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G018082P05LogY * q11EdgeS002G018082P05LogP6) / ((1 : Rat) - (q11EdgeS002G018082P05LogY ^ 2))))) = N3.frac (461978251940693430095860580118703733100491642944997737278126366122468834404590484482051143919604462611989412084291291264380292536284430550383389652407287682550235) (3020781065468052590394727453724155490045832442446229675615189420238604022548299250734030727643181828290966007413521368914144172729435068744619169339557670218104832) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G018082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (3020781065468052590394727453724155490045832442446229675615189420238604022548299250734030727643181828290966007413521368914144172729435068744619169339557670218104832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1440420658811594290921558119642331833861271115515818441207499227637578974985265374533667911359396852632029536921272930581161581387250456211385330838946185216000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((461978251940693430095860580118703733100491642944997737278126366122468834404590484482051143919604462611989412084291291264380292536284430550383389652407287682550235 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 3020781065468052590394727453724155490045832442446229675615189420238604022548299250734030727643181828290966007413521368914144172729435068744619169339557670218104832) * (1440420658811594290921558119642331833861271115515818441207499227637578974985265374533667911359396852632029536921272930581161581387250456211385330838946185216000000000000000000000 : Int) = (1218711915282603097726909944149583165716283448228763126878738688480418643718323943757250662612056776657516395383648608839012301808975751662518177054348276029237615315135057463447 : Int) * 3020781065468052590394727453724155490045832442446229675615189420238604022548299250734030727643181828290966007413521368914144172729435068744619169339557670218104832 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G018082P05LogY * q11EdgeS002G018082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G018082P05LogY * q11EdgeS002G018082P05LogP6) / ((1 : Rat) - (q11EdgeS002G018082P05LogY ^ 2))))) + ((q11EdgeS002G018082P05LogK : Rat) * L2.lo)) = N3.frac (1218711915282603097726909944149583165716283448228763126878738688480418643718323943757250662612056776657516395383648608839012301808975751662518177054348276029237615315135057463447) (1440420658811594290921558119642331833861271115515818441207499227637578974985265374533667911359396852632029536921272930581161581387250456211385330838946185216000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1072189326501571946796756695400111608448781024519916160195812273131908703234063925539016703112137689408615917861397630696939142425059510261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (39230922928156527147983473424989032338257564187613372410586875587514337955172717542000399060301062705077480615760017778105768477005650243436612588825424288546816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3020781065468052590394727453724155490045832442446229675615189420238604022548299250734030727643181828290966007413521368914144172729435068744619169339557670218104832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((163973535344553938309703518450618692343468637442751846767708296936982293851385658479337968855863890280295605034082230506819864684767532280 : Int) * 39230922928156527147983473424989032338257564187613372410586875587514337955172717542000399060301062705077480615760017778105768477005650243436612588825424288546816 + (235150616720651456540910422751653114053985055942324600267340950548594436997868855750708310246625620840905470370807568846481101523625221900634765625 : Int) * 1072189326501571946796756695400111608448781024519916160195812273131908703234063925539016703112137689408615917861397630696939142425059510261) * (3020781065468052590394727453724155490045832442446229675615189420238604022548299250734030727643181828290966007413521368914144172729435068744619169339557670218104832 : Int) = (461978251940729643290835560443011033305595397524562050976741484110910004910974968025348815723390071691767392429900790706817396901886788640018027936579985436456485 : Int) * 1072189326501571946796756695400111608448781024519916160195812273131908703234063925539016703112137689408615917861397630696939142425059510261 * 39230922928156527147983473424989032338257564187613372410586875587514337955172717542000399060301062705077480615760017778105768477005650243436612588825424288546816 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G018082P05LogY * q11EdgeS002G018082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G018082P05LogY * q11EdgeS002G018082P05LogP6) / ((1 : Rat) - (q11EdgeS002G018082P05LogY ^ 2))))) = N3.frac (461978251940729643290835560443011033305595397524562050976741484110910004910974968025348815723390071691767392429900790706817396901886788640018027936579985436456485) (3020781065468052590394727453724155490045832442446229675615189420238604022548299250734030727643181828290966007413521368914144172729435068744619169339557670218104832) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (3020781065468052590394727453724155490045832442446229675615189420238604022548299250734030727643181828290966007413521368914144172729435068744619169339557670218104832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1281203005081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3020781065468052590394727453724155490045832442446229675615189420238604022548299250734030727643181828290966007413521368914144172729435068744619169339557670218104832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((461978251940729643290835560443011033305595397524562050976741484110910004910974968025348815723390071691767392429900790706817396901886788640018027936579985436456485 : Int) * 1281203005081 + (1 : Int) * 3020781065468052590394727453724155490045832442446229675615189420238604022548299250734030727643181828290966007413521368914144172729435068744619169339557670218104832) * (3020781065468052590394727453724155490045832442446229675615189420238604022548299250734030727643181828290966007413521368914144172729435068744619169339557670218104832 : Int) = (461978251943087412554167153456301591751989004176997236533927232083365895173634535321066229607992161118641951301790204312111336145250751163675201301021468405675557 : Int) * 3020781065468052590394727453724155490045832442446229675615189420238604022548299250734030727643181828290966007413521368914144172729435068744619169339557670218104832 * 1281203005081 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G018082P05LogY * q11EdgeS002G018082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G018082P05LogY * q11EdgeS002G018082P05LogP6) / ((1 : Rat) - (q11EdgeS002G018082P05LogY ^ 2))))) + ((q11EdgeS002G018082P05LogUp - q11EdgeS002G018082P05LogDown) / q11EdgeS002G018082P05LogDown)) = N3.frac (461978251943087412554167153456301591751989004176997236533927232083365895173634535321066229607992161118641951301790204312111336145250751163675201301021468405675557) (3020781065468052590394727453724155490045832442446229675615189420238604022548299250734030727643181828290966007413521368914144172729435068744619169339557670218104832) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G018082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (3020781065468052590394727453724155490045832442446229675615189420238604022548299250734030727643181828290966007413521368914144172729435068744619169339557670218104832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1440420658811594290921558119642331833861271115515818441207499227637578974985265374533667911359396852632029536921272930581161581387250456211385330838946185216000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((461978251943087412554167153456301591751989004176997236533927232083365895173634535321066229607992161118641951301790204312111336145250751163675201301021468405675557 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 3020781065468052590394727453724155490045832442446229675615189420238604022548299250734030727643181828290966007413521368914144172729435068744619169339557670218104832) * (1440420658811594290921558119642331833861271115515818441207499227637578974985265374533667911359396852632029536921272930581161581387250456211385330838946185216000000000000000000000 : Int) = (1218711915283744637520557402418257020182670285561356880095409057821002106645502918032483783392494245070576855448127528285967987241590956465129507001506906301087219525673710679913 : Int) * 3020781065468052590394727453724155490045832442446229675615189420238604022548299250734030727643181828290966007413521368914144172729435068744619169339557670218104832 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G018082P05LogY * q11EdgeS002G018082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G018082P05LogY * q11EdgeS002G018082P05LogP6) / ((1 : Rat) - (q11EdgeS002G018082P05LogY ^ 2))))) + ((q11EdgeS002G018082P05LogUp - q11EdgeS002G018082P05LogDown) / q11EdgeS002G018082P05LogDown)) + ((q11EdgeS002G018082P05LogK : Rat) * L2.hi)) = N3.frac (1218711915283744637520557402418257020182670285561356880095409057821002106645502918032483783392494245070576855448127528285967987241590956465129507001506906301087219525673710679913) (1440420658811594290921558119642331833861271115515818441207499227637578974985265374533667911359396852632029536921272930581161581387250456211385330838946185216000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1440420658811594290921558119642331833861271115515818441207499227637578974985265374533667911359396852632029536921272930581161581387250456211385330838946185216000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (930275411953 : Int) * 1440420658811594290921558119642331833861271115515818441207499227637578974985265374533667911359396852632029536921272930581161581387250456211385330838946185216000000000000000000000 ≤ (1218711915282603097726909944149583165716283448228763126878738688480418643718323943757250662612056776657516395383648608839012301808975751662518177054348276029237615315135057463447 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 814004636499350451567126805778029512315719175308938793374378918683328239675797943077135186164622571782495093042655667794162743734822765192788247514173896584654240917908589903872 rfl
  have hInt114 : (1218711915282603097726909944149583165716283448228763126878738688480418643718323943757250662612056776657516395383648608839012301808975751662518177054348276029237615315135057463447 : Int) * 1099511627776 < ((930275411953 : Int)+1) * 1440420658811594290921558119642331833861271115515818441207499227637578974985265374533667911359396852632029536921272930581161581387250456211385330838946185216000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 626416022312243839354431313864302321545551940206879647833120308954250735309467431456532725194774280849534443878617262786998837652427691018597083324772288631345759082091410096127 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G018082P05LogY * q11EdgeS002G018082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G018082P05LogY * q11EdgeS002G018082P05LogP6) / ((1 : Rat) - (q11EdgeS002G018082P05LogY ^ 2))))) + ((q11EdgeS002G018082P05LogK : Rat) * L2.lo))) = N3.frac (930275411953) 1099511627776 := root129_rdn_cert (930275411953 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1440420658811594290921558119642331833861271115515818441207499227637578974985265374533667911359396852632029536921272930581161581387250456211385330838946185216000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((930275411955 : Int)-1) * 1440420658811594290921558119642331833861271115515818441207499227637578974985265374533667911359396852632029536921272930581161581387250456211385330838946185216000000000000000000000 < (1218711915283744637520557402418257020182670285561356880095409057821002106645502918032483783392494245070576855448127528285967987241590956465129507001506906301087219525673710679913 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 628720254372152145920189159324817071315131559183594164658926751695253021734131039710679667029915702549124194481210114965555755514368474642004552963135427159352252721218336063487 rfl
  have hInt118 : (1218711915283744637520557402418257020182670285561356880095409057821002106645502918032483783392494245070576855448127528285967987241590956465129507001506906301087219525673710679913 : Int) * 1099511627776 ≤ (930275411955 : Int) * 1440420658811594290921558119642331833861271115515818441207499227637578974985265374533667911359396852632029536921272930581161581387250456211385330838946185216000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 811700404439442145001368960317514762546139556332224276548572475942325953251134334822988244329481150082905342440062815615605825872881981569380777875810758056647747278781663936512 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G018082P05LogY * q11EdgeS002G018082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G018082P05LogY * q11EdgeS002G018082P05LogP6) / ((1 : Rat) - (q11EdgeS002G018082P05LogY ^ 2))))) + ((q11EdgeS002G018082P05LogUp - q11EdgeS002G018082P05LogDown) / q11EdgeS002G018082P05LogDown)) + ((q11EdgeS002G018082P05LogK : Rat) * L2.hi))) = N3.frac (930275411955) 1099511627776 := root129_rup_cert (930275411955 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G018082P05LogPositive.lo = N3.frac (930275411953) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G018082P05LogPositive.hi = N3.frac (930275411955) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (930275411953 : Int) * 1099511627776 = (930275411953 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G018082P05LogY * q11EdgeS002G018082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G018082P05LogY * q11EdgeS002G018082P05LogP6) / ((1 : Rat) - (q11EdgeS002G018082P05LogY ^ 2))))) + ((q11EdgeS002G018082P05LogK : Rat) * L2.lo))) = q11EdgeS002G018082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (930275411955 : Int) * 1099511627776 = (930275411955 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G018082P05LogY * q11EdgeS002G018082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G018082P05LogY * q11EdgeS002G018082P05LogP6) / ((1 : Rat) - (q11EdgeS002G018082P05LogY ^ 2))))) + ((q11EdgeS002G018082P05LogUp - q11EdgeS002G018082P05LogDown) / q11EdgeS002G018082P05LogDown)) + ((q11EdgeS002G018082P05LogK : Rat) * L2.hi))) = q11EdgeS002G018082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G018082P05LogValue : QI := ⟨((930275411953 : Rat) / 1099511627776), ((930275411955 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G018082P05LogValue_exact : logI q11EdgeS002G018082P05LogArgument = q11EdgeS002G018082P05LogValue := by
  refine q11LogI082_exact q11EdgeS002G018082P05LogArgument q11EdgeS002G018082P05LogK q11EdgeS002G018082P05LogPositive q11EdgeS002G018082P05LogValue q11EdgeS002G018082P05LogK_exact q11EdgeS002G018082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082P05LogArgument = N3.frac (3596917316829655157694779984062286626729) (1543413650419160601751053403569006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1543413650419160601751053403569006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1543413650419160601751053403569006249999 rfl
  have hInt7 : (0 : Int) * 1543413650419160601751053403569006250000 < (3596917316829655157694779984062286626729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3596917316829655157694779984062286626728 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G018082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G018082P05LogPositive.lo = N3.frac (930275411953) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G018082P05LogPositive.hi = N3.frac (930275411955) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G018082P05LogValue.lo = N3.frac (930275411953) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G018082P05LogValue.hi = N3.frac (930275411955) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (930275411953 : Int) * 1099511627776 = (930275411953 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G018082P05LogPositive.lo = q11EdgeS002G018082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (930275411955 : Int) * 1099511627776 = (930275411955 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G018082P05LogPositive.hi = q11EdgeS002G018082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G018082P05AtanMagnitude : Rat := ((59590869051005080973 : Rat) / 6770941040625000000)
def q11EdgeS002G018082P05AtanReduced : Rat := ((6770941040625000000 : Rat) / 59590869051005080973)
def q11EdgeS002G018082P05AtanRatio : Rat := ((6770941040625000000 : Rat) / 59590869051005080973)
def q11EdgeS002G018082P05AtanDown : Rat := ((124930690283 : Rat) / 1099511627776)
def q11EdgeS002G018082P05AtanUp : Rat := ((31232672571 : Rat) / 274877906944)
def q11EdgeS002G018082P05AtanIndex : Nat := 0
theorem q11EdgeS002G018082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G018082P05AtanArgument = q11EdgeS002G018082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS002G018082P05AtanArgument = N3.frac (59590869051005080973) (6770941040625000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (6770941040625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6770941040624999999 rfl
  have hInt5 : (0 : Int) * 6770941040625000000 ≤ (59590869051005080973 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59590869051005080973 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G018082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G018082P05AtanMagnitude = N3.frac (59590869051005080973) (6770941040625000000) := rfl
  have hInt8 : (6770941040625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6770941040625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (59590869051005080973 : Int) * 6770941040625000000 = (59590869051005080973 : Int) * 6770941040625000000 := rfl
  have hBridge11 : q11EdgeS002G018082P05AtanArgument = q11EdgeS002G018082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G018082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS002G018082P05AtanMagnitude = q11EdgeS002G018082P05AtanReduced := by
  have hBridge1 : q11EdgeS002G018082P05AtanMagnitude = N3.frac (59590869051005080973) (6770941040625000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (6770941040625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6770941040624999999 rfl
  have hInt5 : (1 : Int) * 6770941040625000000 < (59590869051005080973 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52819928010380080972 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G018082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (6770941040625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (59590869051005080973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (59590869051005080973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 6770941040625000000 * (59590869051005080973 : Int) = (6770941040625000000 : Int) * 1 * (59590869051005080973 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G018082P05AtanMagnitude) = N3.frac (6770941040625000000) (59590869051005080973) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G018082P05AtanReduced = N3.frac (6770941040625000000) (59590869051005080973) := rfl
  have hInt14 : (59590869051005080973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (59590869051005080973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (6770941040625000000 : Int) * 59590869051005080973 = (6770941040625000000 : Int) * 59590869051005080973 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G018082P05AtanMagnitude) = q11EdgeS002G018082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G018082P05AtanIndex_exact : atIdx q11EdgeS002G018082P05AtanReduced = q11EdgeS002G018082P05AtanIndex := by
  have hBridge1 : q11EdgeS002G018082P05AtanReduced = N3.frac (6770941040625000000) (59590869051005080973) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (59590869051005080973 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59590869051005080972 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (6770941040625000000 : Int) * 8 < (1 : Int) * 59590869051005080973 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5423340726005080972 rfl
  have hBridge13 : q11EdgeS002G018082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G018082P05AtanIndex]
theorem q11EdgeS002G018082P05AtanRatio_exact : (q11EdgeS002G018082P05AtanReduced - (q11EdgeS002G018082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS002G018082P05AtanReduced * ((q11EdgeS002G018082P05AtanIndex : Rat) / 4)) = q11EdgeS002G018082P05AtanRatio := by
  have hBridge1 : q11EdgeS002G018082P05AtanReduced = N3.frac (6770941040625000000) (59590869051005080973) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G018082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G018082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G018082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G018082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (59590869051005080973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (59590869051005080973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((6770941040625000000 : Int) * 1 - (0 : Int) * 59590869051005080973) * (59590869051005080973 : Int) = (6770941040625000000 : Int) * 59590869051005080973 * 1 := rfl
  have hBridge16 : (q11EdgeS002G018082P05AtanReduced - ((q11EdgeS002G018082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (6770941040625000000) (59590869051005080973) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (59590869051005080973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6770941040625000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 59590869051005080973 * 1 := rfl
  have hBridge22 : (q11EdgeS002G018082P05AtanReduced * ((q11EdgeS002G018082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G018082P05AtanReduced * ((q11EdgeS002G018082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (59590869051005080973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (59590869051005080973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (6770941040625000000 : Int) * 1 * (59590869051005080973 : Int) = (6770941040625000000 : Int) * 59590869051005080973 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G018082P05AtanReduced - ((q11EdgeS002G018082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G018082P05AtanReduced * ((q11EdgeS002G018082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (6770941040625000000) (59590869051005080973) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G018082P05AtanRatio = N3.frac (6770941040625000000) (59590869051005080973) := rfl
  have hInt35 : (59590869051005080973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (59590869051005080973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (6770941040625000000 : Int) * 59590869051005080973 = (6770941040625000000 : Int) * 59590869051005080973 := rfl
  have hBridge38 : ((q11EdgeS002G018082P05AtanReduced - ((q11EdgeS002G018082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G018082P05AtanReduced * ((q11EdgeS002G018082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G018082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G018082P05AtanDown_exact : rdn q11EdgeS002G018082P05AtanRatio = q11EdgeS002G018082P05AtanDown := by
  have hBridge1 : q11EdgeS002G018082P05AtanRatio = N3.frac (6770941040625000000) (59590869051005080973) := rfl
  have hInt2 : 0 < (59590869051005080973 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (124930690283 : Int) * 59590869051005080973 ≤ (6770941040625000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46991193502800714641 rfl
  have hInt4 : (6770941040625000000 : Int) * 1099511627776 < ((124930690283 : Int)+1) * 59590869051005080973 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12599675548204366331 rfl
  have hBridge5 : (rdn q11EdgeS002G018082P05AtanRatio) = N3.frac (124930690283) 1099511627776 := root129_rdn_cert (124930690283 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G018082P05AtanDown = N3.frac (124930690283) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (124930690283 : Int) * 1099511627776 = (124930690283 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G018082P05AtanRatio) = q11EdgeS002G018082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G018082P05AtanUp_exact : rup q11EdgeS002G018082P05AtanRatio = q11EdgeS002G018082P05AtanUp := by
  have hBridge1 : q11EdgeS002G018082P05AtanRatio = N3.frac (6770941040625000000) (59590869051005080973) := rfl
  have hInt2 : 0 < (59590869051005080973 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((124930690284 : Int)-1) * 59590869051005080973 < (6770941040625000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46991193502800714640 rfl
  have hInt4 : (6770941040625000000 : Int) * 1099511627776 ≤ (124930690284 : Int) * 59590869051005080973 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12599675548204366332 rfl
  have hBridge5 : (rup q11EdgeS002G018082P05AtanRatio) = N3.frac (124930690284) 1099511627776 := root129_rup_cert (124930690284 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G018082P05AtanUp = N3.frac (31232672571) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (124930690284 : Int) * 274877906944 = (31232672571 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G018082P05AtanRatio) = q11EdgeS002G018082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G018082P05AtanH0 : Rat := ((1272755174112860896581526611837817557184556581868431742900912962878380551135323466548179211371763695849978395108975550995099 : Rat) / (495 * 2 ^ 400))
def q11EdgeS002G018082P05AtanH1 : Rat := ((349732725065592289127792833613888606474014906348224899071994784824875682555774994481340546357022989 : Rat) / (495 * 2 ^ 320))
def q11EdgeS002G018082P05AtanH2 : Rat := ((173320846941806958090615065227495670340082868675893787770680806500587381259 : Rat) / (495 * 2 ^ 240))
def q11EdgeS002G018082P05AtanH3 : Rat := ((143251132509619036440980360169846946629312311269519 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G018082P05AtanH4 : Rat := ((13157714919389639086187135 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G018082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G018082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G018082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G018082P05AtanP1 : Rat := ((15607677374586870620089 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G018082P05AtanP2 : Rat := ((243599593029190910473601287457295647370367921 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G018082P05AtanP3 : Rat := ((3802023856580272539139755750052108138926185833326367958041343764969 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G018082P05AtanP4 : Rat := ((59340761723987436822189530992024254500584563284480582774924355202112539260652170905862241 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G018082P05AtanP5 : Rat := ((926171464150229300379452107717372813115964715700944728786265375372951024677699855170068479954702512220881159449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G018082P05AtanP6 : Rat := ((14455385406005528809918806379102276143442945536619334118870818608433936008663885789391384391993466526274415292653638233505811911570961 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G018082P05AtanH6_exact : hsum (-q11EdgeS002G018082P05AtanDown ^ 2) 6 0 = q11EdgeS002G018082P05AtanH6 := by
  have hBridge1 : q11EdgeS002G018082P05AtanDown = N3.frac (124930690283) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124930690283 : Int) * (124930690283 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15607677374586870620089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G018082P05AtanDown * q11EdgeS002G018082P05AtanDown) = N3.frac (15607677374586870620089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P05AtanDown ^ 2) = (q11EdgeS002G018082P05AtanDown * q11EdgeS002G018082P05AtanDown) := pow_two q11EdgeS002G018082P05AtanDown
  have hBridge8 : (q11EdgeS002G018082P05AtanDown ^ 2) = N3.frac (15607677374586870620089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082P05AtanDown ^ 2)) = N3.frac (-15607677374586870620089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15607677374586870620089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G018082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G018082P05AtanH5_exact : hsum (-q11EdgeS002G018082P05AtanDown ^ 2) 5 1 = q11EdgeS002G018082P05AtanH5 := by
  have hBridge1 : q11EdgeS002G018082P05AtanDown = N3.frac (124930690283) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124930690283 : Int) * (124930690283 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15607677374586870620089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G018082P05AtanDown * q11EdgeS002G018082P05AtanDown) = N3.frac (15607677374586870620089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P05AtanDown ^ 2) = (q11EdgeS002G018082P05AtanDown * q11EdgeS002G018082P05AtanDown) := pow_two q11EdgeS002G018082P05AtanDown
  have hBridge8 : (q11EdgeS002G018082P05AtanDown ^ 2) = N3.frac (15607677374586870620089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082P05AtanDown ^ 2)) = N3.frac (-15607677374586870620089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15607677374586870620089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-15607677374586870620089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G018082P05AtanDown ^ 2)) * q11EdgeS002G018082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G018082P05AtanDown ^ 2)) * q11EdgeS002G018082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G018082P05AtanDown ^ 2)) * q11EdgeS002G018082P05AtanH6)) = q11EdgeS002G018082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082P05AtanDown ^ 2) 5 0 q11EdgeS002G018082P05AtanH6 q11EdgeS002G018082P05AtanH5 q11EdgeS002G018082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_215a312db0cf8ec7 : q11EdgeS002G018082P05AtanH4 = N3.frac (13157714919389639086187135) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G018082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P05AtanH4_exact : hsum (-q11EdgeS002G018082P05AtanDown ^ 2) 4 2 = q11EdgeS002G018082P05AtanH4 := by
  have hBridge1 : q11EdgeS002G018082P05AtanDown = N3.frac (124930690283) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124930690283 : Int) * (124930690283 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15607677374586870620089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G018082P05AtanDown * q11EdgeS002G018082P05AtanDown) = N3.frac (15607677374586870620089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P05AtanDown ^ 2) = (q11EdgeS002G018082P05AtanDown * q11EdgeS002G018082P05AtanDown) := pow_two q11EdgeS002G018082P05AtanDown
  have hBridge8 : (q11EdgeS002G018082P05AtanDown ^ 2) = N3.frac (15607677374586870620089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082P05AtanDown ^ 2)) = N3.frac (-15607677374586870620089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15607677374586870620089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082P05AtanH4 = N3.frac (13157714919389639086187135) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_215a312db0cf8ec7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-15607677374586870620089 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-15607677374586870620089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G018082P05AtanDown ^ 2)) * q11EdgeS002G018082P05AtanH5) = N3.frac (-15607677374586870620089) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-15607677374586870620089 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13157714919389639086187135 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G018082P05AtanDown ^ 2)) * q11EdgeS002G018082P05AtanH5)) = N3.frac (13157714919389639086187135) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13157714919389639086187135 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13157714919389639086187135 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G018082P05AtanDown ^ 2)) * q11EdgeS002G018082P05AtanH5)) = q11EdgeS002G018082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082P05AtanDown ^ 2) 4 1 q11EdgeS002G018082P05AtanH5 q11EdgeS002G018082P05AtanH4 q11EdgeS002G018082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e5ecc358a7ef8f54 : q11EdgeS002G018082P05AtanH3 = N3.frac (143251132509619036440980360169846946629312311269519) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G018082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P05AtanH3_exact : hsum (-q11EdgeS002G018082P05AtanDown ^ 2) 3 3 = q11EdgeS002G018082P05AtanH3 := by
  have hBridge1 : q11EdgeS002G018082P05AtanDown = N3.frac (124930690283) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124930690283 : Int) * (124930690283 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15607677374586870620089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G018082P05AtanDown * q11EdgeS002G018082P05AtanDown) = N3.frac (15607677374586870620089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P05AtanDown ^ 2) = (q11EdgeS002G018082P05AtanDown * q11EdgeS002G018082P05AtanDown) := pow_two q11EdgeS002G018082P05AtanDown
  have hBridge8 : (q11EdgeS002G018082P05AtanDown ^ 2) = N3.frac (15607677374586870620089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082P05AtanDown ^ 2)) = N3.frac (-15607677374586870620089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15607677374586870620089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082P05AtanH3 = N3.frac (143251132509619036440980360169846946629312311269519) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e5ecc358a7ef8f54
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082P05AtanH4 = N3.frac (13157714919389639086187135) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_215a312db0cf8ec7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-15607677374586870620089 : Int) * (13157714919389639086187135 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-205361369448621780169205467009296045232144355015 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G018082P05AtanDown ^ 2)) * q11EdgeS002G018082P05AtanH4) = N3.frac (-205361369448621780169205467009296045232144355015) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-205361369448621780169205467009296045232144355015 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143251132509619036440980360169846946629312311269519 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G018082P05AtanDown ^ 2)) * q11EdgeS002G018082P05AtanH4)) = N3.frac (143251132509619036440980360169846946629312311269519) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143251132509619036440980360169846946629312311269519 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143251132509619036440980360169846946629312311269519 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G018082P05AtanDown ^ 2)) * q11EdgeS002G018082P05AtanH4)) = q11EdgeS002G018082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082P05AtanDown ^ 2) 3 2 q11EdgeS002G018082P05AtanH4 q11EdgeS002G018082P05AtanH3 q11EdgeS002G018082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ab87bf5837519cf2 : q11EdgeS002G018082P05AtanH2 = N3.frac (173320846941806958090615065227495670340082868675893787770680806500587381259) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G018082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P05AtanH2_exact : hsum (-q11EdgeS002G018082P05AtanDown ^ 2) 2 4 = q11EdgeS002G018082P05AtanH2 := by
  have hBridge1 : q11EdgeS002G018082P05AtanDown = N3.frac (124930690283) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124930690283 : Int) * (124930690283 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15607677374586870620089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G018082P05AtanDown * q11EdgeS002G018082P05AtanDown) = N3.frac (15607677374586870620089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P05AtanDown ^ 2) = (q11EdgeS002G018082P05AtanDown * q11EdgeS002G018082P05AtanDown) := pow_two q11EdgeS002G018082P05AtanDown
  have hBridge8 : (q11EdgeS002G018082P05AtanDown ^ 2) = N3.frac (15607677374586870620089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082P05AtanDown ^ 2)) = N3.frac (-15607677374586870620089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15607677374586870620089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082P05AtanH2 = N3.frac (173320846941806958090615065227495670340082868675893787770680806500587381259) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ab87bf5837519cf2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082P05AtanH3 = N3.frac (143251132509619036440980360169846946629312311269519) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e5ecc358a7ef8f54
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-15607677374586870620089 : Int) * (143251132509619036440980360169846946629312311269519 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-319402494250618107626277469210652545367607422958497816671641485476395313 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G018082P05AtanDown ^ 2)) * q11EdgeS002G018082P05AtanH3) = N3.frac (-319402494250618107626277469210652545367607422958497816671641485476395313) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-319402494250618107626277469210652545367607422958497816671641485476395313 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (173320846941806958090615065227495670340082868675893787770680806500587381259 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G018082P05AtanDown ^ 2)) * q11EdgeS002G018082P05AtanH3)) = N3.frac (173320846941806958090615065227495670340082868675893787770680806500587381259) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (173320846941806958090615065227495670340082868675893787770680806500587381259 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (173320846941806958090615065227495670340082868675893787770680806500587381259 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G018082P05AtanDown ^ 2)) * q11EdgeS002G018082P05AtanH3)) = q11EdgeS002G018082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082P05AtanDown ^ 2) 2 3 q11EdgeS002G018082P05AtanH3 q11EdgeS002G018082P05AtanH2 q11EdgeS002G018082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_cb705cd85742ecb6 : q11EdgeS002G018082P05AtanH1 = N3.frac (349732725065592289127792833613888606474014906348224899071994784824875682555774994481340546357022989) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G018082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P05AtanH1_exact : hsum (-q11EdgeS002G018082P05AtanDown ^ 2) 1 5 = q11EdgeS002G018082P05AtanH1 := by
  have hBridge1 : q11EdgeS002G018082P05AtanDown = N3.frac (124930690283) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124930690283 : Int) * (124930690283 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15607677374586870620089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G018082P05AtanDown * q11EdgeS002G018082P05AtanDown) = N3.frac (15607677374586870620089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P05AtanDown ^ 2) = (q11EdgeS002G018082P05AtanDown * q11EdgeS002G018082P05AtanDown) := pow_two q11EdgeS002G018082P05AtanDown
  have hBridge8 : (q11EdgeS002G018082P05AtanDown ^ 2) = N3.frac (15607677374586870620089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082P05AtanDown ^ 2)) = N3.frac (-15607677374586870620089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15607677374586870620089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082P05AtanH1 = N3.frac (349732725065592289127792833613888606474014906348224899071994784824875682555774994481340546357022989) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cb705cd85742ecb6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082P05AtanH2 = N3.frac (173320846941806958090615065227495670340082868675893787770680806500587381259) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ab87bf5837519cf2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-15607677374586870620089 : Int) * (173320846941806958090615065227495670340082868675893787770680806500587381259 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-2705135861357874467385747904087492435431339840622807969267080465790572198030696272448197987512051 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G018082P05AtanDown ^ 2)) * q11EdgeS002G018082P05AtanH2) = N3.frac (-2705135861357874467385747904087492435431339840622807969267080465790572198030696272448197987512051) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-2705135861357874467385747904087492435431339840622807969267080465790572198030696272448197987512051 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (349732725065592289127792833613888606474014906348224899071994784824875682555774994481340546357022989 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G018082P05AtanDown ^ 2)) * q11EdgeS002G018082P05AtanH2)) = N3.frac (349732725065592289127792833613888606474014906348224899071994784824875682555774994481340546357022989) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (349732725065592289127792833613888606474014906348224899071994784824875682555774994481340546357022989 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (349732725065592289127792833613888606474014906348224899071994784824875682555774994481340546357022989 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G018082P05AtanDown ^ 2)) * q11EdgeS002G018082P05AtanH2)) = q11EdgeS002G018082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082P05AtanDown ^ 2) 1 4 q11EdgeS002G018082P05AtanH2 q11EdgeS002G018082P05AtanH1 q11EdgeS002G018082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_86ebac44655003d7 : q11EdgeS002G018082P05AtanH0 = N3.frac (1272755174112860896581526611837817557184556581868431742900912962878380551135323466548179211371763695849978395108975550995099) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G018082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P05AtanH0_exact : hsum (-q11EdgeS002G018082P05AtanDown ^ 2) 0 6 = q11EdgeS002G018082P05AtanH0 := by
  have hBridge1 : q11EdgeS002G018082P05AtanDown = N3.frac (124930690283) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124930690283 : Int) * (124930690283 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15607677374586870620089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G018082P05AtanDown * q11EdgeS002G018082P05AtanDown) = N3.frac (15607677374586870620089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P05AtanDown ^ 2) = (q11EdgeS002G018082P05AtanDown * q11EdgeS002G018082P05AtanDown) := pow_two q11EdgeS002G018082P05AtanDown
  have hBridge8 : (q11EdgeS002G018082P05AtanDown ^ 2) = N3.frac (15607677374586870620089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082P05AtanDown ^ 2)) = N3.frac (-15607677374586870620089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15607677374586870620089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082P05AtanH0 = N3.frac (1272755174112860896581526611837817557184556581868431742900912962878380551135323466548179211371763695849978395108975550995099) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_86ebac44655003d7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082P05AtanH1 = N3.frac (349732725065592289127792833613888606474014906348224899071994784824875682555774994481340546357022989) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cb705cd85742ecb6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-15607677374586870620089 : Int) * (349732725065592289127792833613888606474014906348224899071994784824875682555774994481340546357022989 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-5458515540158855298153378303673320608647785582033895950263418609240021763012924793495238501904530710793675017534458226021 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G018082P05AtanDown ^ 2)) * q11EdgeS002G018082P05AtanH1) = N3.frac (-5458515540158855298153378303673320608647785582033895950263418609240021763012924793495238501904530710793675017534458226021) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-5458515540158855298153378303673320608647785582033895950263418609240021763012924793495238501904530710793675017534458226021 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1272755174112860896581526611837817557184556581868431742900912962878380551135323466548179211371763695849978395108975550995099 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G018082P05AtanDown ^ 2)) * q11EdgeS002G018082P05AtanH1)) = N3.frac (1272755174112860896581526611837817557184556581868431742900912962878380551135323466548179211371763695849978395108975550995099) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1272755174112860896581526611837817557184556581868431742900912962878380551135323466548179211371763695849978395108975550995099 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1272755174112860896581526611837817557184556581868431742900912962878380551135323466548179211371763695849978395108975550995099 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G018082P05AtanDown ^ 2)) * q11EdgeS002G018082P05AtanH1)) = q11EdgeS002G018082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082P05AtanDown ^ 2) 0 5 q11EdgeS002G018082P05AtanH1 q11EdgeS002G018082P05AtanH0 q11EdgeS002G018082P05AtanH1_exact hBridge33
theorem q11EdgeS002G018082P05AtanP0_exact : (q11EdgeS002G018082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G018082P05AtanP0 := by
  have hBridge1 : q11EdgeS002G018082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G018082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_10529046716cbe40 : q11EdgeS002G018082P05AtanP1 = N3.frac (15607677374586870620089) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G018082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P05AtanP1_exact : (q11EdgeS002G018082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G018082P05AtanP1 := by
  have hBridge1 : q11EdgeS002G018082P05AtanP1 = N3.frac (15607677374586870620089) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_10529046716cbe40
  have hBridge2 : q11EdgeS002G018082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G018082P05AtanDown = N3.frac (124930690283) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124930690283 : Int) * (124930690283 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15607677374586870620089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G018082P05AtanDown * q11EdgeS002G018082P05AtanDown) = N3.frac (15607677374586870620089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P05AtanDown ^ 2) = (q11EdgeS002G018082P05AtanDown * q11EdgeS002G018082P05AtanDown) := pow_two q11EdgeS002G018082P05AtanDown
  have hBridge10 : (q11EdgeS002G018082P05AtanDown ^ 2) = N3.frac (15607677374586870620089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (15607677374586870620089 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15607677374586870620089 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082P05AtanP0 * (q11EdgeS002G018082P05AtanDown ^ 2)) = N3.frac (15607677374586870620089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15607677374586870620089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (15607677374586870620089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082P05AtanP0 * (q11EdgeS002G018082P05AtanDown ^ 2)) = q11EdgeS002G018082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P05AtanDown ^ 2) 0 q11EdgeS002G018082P05AtanP0 q11EdgeS002G018082P05AtanP1 q11EdgeS002G018082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e7625955efdd21a0 : q11EdgeS002G018082P05AtanP2 = N3.frac (243599593029190910473601287457295647370367921) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G018082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P05AtanP2_exact : (q11EdgeS002G018082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G018082P05AtanP2 := by
  have hBridge1 : q11EdgeS002G018082P05AtanP2 = N3.frac (243599593029190910473601287457295647370367921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e7625955efdd21a0
  have hBridge2 : q11EdgeS002G018082P05AtanP1 = N3.frac (15607677374586870620089) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_10529046716cbe40
  have hBridge3 : q11EdgeS002G018082P05AtanDown = N3.frac (124930690283) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124930690283 : Int) * (124930690283 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15607677374586870620089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G018082P05AtanDown * q11EdgeS002G018082P05AtanDown) = N3.frac (15607677374586870620089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P05AtanDown ^ 2) = (q11EdgeS002G018082P05AtanDown * q11EdgeS002G018082P05AtanDown) := pow_two q11EdgeS002G018082P05AtanDown
  have hBridge10 : (q11EdgeS002G018082P05AtanDown ^ 2) = N3.frac (15607677374586870620089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15607677374586870620089 : Int) * (15607677374586870620089 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (243599593029190910473601287457295647370367921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082P05AtanP1 * (q11EdgeS002G018082P05AtanDown ^ 2)) = N3.frac (243599593029190910473601287457295647370367921) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (243599593029190910473601287457295647370367921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (243599593029190910473601287457295647370367921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082P05AtanP1 * (q11EdgeS002G018082P05AtanDown ^ 2)) = q11EdgeS002G018082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P05AtanDown ^ 2) 1 q11EdgeS002G018082P05AtanP1 q11EdgeS002G018082P05AtanP2 q11EdgeS002G018082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_dbbde2ac93a3d408 : q11EdgeS002G018082P05AtanP3 = N3.frac (3802023856580272539139755750052108138926185833326367958041343764969) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G018082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P05AtanP3_exact : (q11EdgeS002G018082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G018082P05AtanP3 := by
  have hBridge1 : q11EdgeS002G018082P05AtanP3 = N3.frac (3802023856580272539139755750052108138926185833326367958041343764969) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_dbbde2ac93a3d408
  have hBridge2 : q11EdgeS002G018082P05AtanP2 = N3.frac (243599593029190910473601287457295647370367921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e7625955efdd21a0
  have hBridge3 : q11EdgeS002G018082P05AtanDown = N3.frac (124930690283) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124930690283 : Int) * (124930690283 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15607677374586870620089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G018082P05AtanDown * q11EdgeS002G018082P05AtanDown) = N3.frac (15607677374586870620089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P05AtanDown ^ 2) = (q11EdgeS002G018082P05AtanDown * q11EdgeS002G018082P05AtanDown) := pow_two q11EdgeS002G018082P05AtanDown
  have hBridge10 : (q11EdgeS002G018082P05AtanDown ^ 2) = N3.frac (15607677374586870620089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (243599593029190910473601287457295647370367921 : Int) * (15607677374586870620089 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3802023856580272539139755750052108138926185833326367958041343764969 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082P05AtanP2 * (q11EdgeS002G018082P05AtanDown ^ 2)) = N3.frac (3802023856580272539139755750052108138926185833326367958041343764969) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3802023856580272539139755750052108138926185833326367958041343764969 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3802023856580272539139755750052108138926185833326367958041343764969 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082P05AtanP2 * (q11EdgeS002G018082P05AtanDown ^ 2)) = q11EdgeS002G018082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P05AtanDown ^ 2) 2 q11EdgeS002G018082P05AtanP2 q11EdgeS002G018082P05AtanP3 q11EdgeS002G018082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_78f27453489a32e6 : q11EdgeS002G018082P05AtanP4 = N3.frac (59340761723987436822189530992024254500584563284480582774924355202112539260652170905862241) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G018082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P05AtanP4_exact : (q11EdgeS002G018082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G018082P05AtanP4 := by
  have hBridge1 : q11EdgeS002G018082P05AtanP4 = N3.frac (59340761723987436822189530992024254500584563284480582774924355202112539260652170905862241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_78f27453489a32e6
  have hBridge2 : q11EdgeS002G018082P05AtanP3 = N3.frac (3802023856580272539139755750052108138926185833326367958041343764969) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_dbbde2ac93a3d408
  have hBridge3 : q11EdgeS002G018082P05AtanDown = N3.frac (124930690283) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124930690283 : Int) * (124930690283 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15607677374586870620089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G018082P05AtanDown * q11EdgeS002G018082P05AtanDown) = N3.frac (15607677374586870620089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P05AtanDown ^ 2) = (q11EdgeS002G018082P05AtanDown * q11EdgeS002G018082P05AtanDown) := pow_two q11EdgeS002G018082P05AtanDown
  have hBridge10 : (q11EdgeS002G018082P05AtanDown ^ 2) = N3.frac (15607677374586870620089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3802023856580272539139755750052108138926185833326367958041343764969 : Int) * (15607677374586870620089 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (59340761723987436822189530992024254500584563284480582774924355202112539260652170905862241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082P05AtanP3 * (q11EdgeS002G018082P05AtanDown ^ 2)) = N3.frac (59340761723987436822189530992024254500584563284480582774924355202112539260652170905862241) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (59340761723987436822189530992024254500584563284480582774924355202112539260652170905862241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (59340761723987436822189530992024254500584563284480582774924355202112539260652170905862241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082P05AtanP3 * (q11EdgeS002G018082P05AtanDown ^ 2)) = q11EdgeS002G018082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P05AtanDown ^ 2) 3 q11EdgeS002G018082P05AtanP3 q11EdgeS002G018082P05AtanP4 q11EdgeS002G018082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b4598478a0077c69 : q11EdgeS002G018082P05AtanP5 = N3.frac (926171464150229300379452107717372813115964715700944728786265375372951024677699855170068479954702512220881159449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G018082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P05AtanP5_exact : (q11EdgeS002G018082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G018082P05AtanP5 := by
  have hBridge1 : q11EdgeS002G018082P05AtanP5 = N3.frac (926171464150229300379452107717372813115964715700944728786265375372951024677699855170068479954702512220881159449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b4598478a0077c69
  have hBridge2 : q11EdgeS002G018082P05AtanP4 = N3.frac (59340761723987436822189530992024254500584563284480582774924355202112539260652170905862241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_78f27453489a32e6
  have hBridge3 : q11EdgeS002G018082P05AtanDown = N3.frac (124930690283) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124930690283 : Int) * (124930690283 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15607677374586870620089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G018082P05AtanDown * q11EdgeS002G018082P05AtanDown) = N3.frac (15607677374586870620089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P05AtanDown ^ 2) = (q11EdgeS002G018082P05AtanDown * q11EdgeS002G018082P05AtanDown) := pow_two q11EdgeS002G018082P05AtanDown
  have hBridge10 : (q11EdgeS002G018082P05AtanDown ^ 2) = N3.frac (15607677374586870620089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (59340761723987436822189530992024254500584563284480582774924355202112539260652170905862241 : Int) * (15607677374586870620089 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (926171464150229300379452107717372813115964715700944728786265375372951024677699855170068479954702512220881159449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082P05AtanP4 * (q11EdgeS002G018082P05AtanDown ^ 2)) = N3.frac (926171464150229300379452107717372813115964715700944728786265375372951024677699855170068479954702512220881159449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (926171464150229300379452107717372813115964715700944728786265375372951024677699855170068479954702512220881159449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (926171464150229300379452107717372813115964715700944728786265375372951024677699855170068479954702512220881159449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082P05AtanP4 * (q11EdgeS002G018082P05AtanDown ^ 2)) = q11EdgeS002G018082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P05AtanDown ^ 2) 4 q11EdgeS002G018082P05AtanP4 q11EdgeS002G018082P05AtanP5 q11EdgeS002G018082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_73fac9102c0d6d35 : q11EdgeS002G018082P05AtanP6 = N3.frac (14455385406005528809918806379102276143442945536619334118870818608433936008663885789391384391993466526274415292653638233505811911570961) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G018082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P05AtanP6_exact : (q11EdgeS002G018082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G018082P05AtanP6 := by
  have hBridge1 : q11EdgeS002G018082P05AtanP6 = N3.frac (14455385406005528809918806379102276143442945536619334118870818608433936008663885789391384391993466526274415292653638233505811911570961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_73fac9102c0d6d35
  have hBridge2 : q11EdgeS002G018082P05AtanP5 = N3.frac (926171464150229300379452107717372813115964715700944728786265375372951024677699855170068479954702512220881159449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b4598478a0077c69
  have hBridge3 : q11EdgeS002G018082P05AtanDown = N3.frac (124930690283) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124930690283 : Int) * (124930690283 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15607677374586870620089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G018082P05AtanDown * q11EdgeS002G018082P05AtanDown) = N3.frac (15607677374586870620089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P05AtanDown ^ 2) = (q11EdgeS002G018082P05AtanDown * q11EdgeS002G018082P05AtanDown) := pow_two q11EdgeS002G018082P05AtanDown
  have hBridge10 : (q11EdgeS002G018082P05AtanDown ^ 2) = N3.frac (15607677374586870620089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (926171464150229300379452107717372813115964715700944728786265375372951024677699855170068479954702512220881159449 : Int) * (15607677374586870620089 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (14455385406005528809918806379102276143442945536619334118870818608433936008663885789391384391993466526274415292653638233505811911570961 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082P05AtanP5 * (q11EdgeS002G018082P05AtanDown ^ 2)) = N3.frac (14455385406005528809918806379102276143442945536619334118870818608433936008663885789391384391993466526274415292653638233505811911570961) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14455385406005528809918806379102276143442945536619334118870818608433936008663885789391384391993466526274415292653638233505811911570961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (14455385406005528809918806379102276143442945536619334118870818608433936008663885789391384391993466526274415292653638233505811911570961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082P05AtanP5 * (q11EdgeS002G018082P05AtanDown ^ 2)) = q11EdgeS002G018082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P05AtanDown ^ 2) 5 q11EdgeS002G018082P05AtanP5 q11EdgeS002G018082P05AtanP6 q11EdgeS002G018082P05AtanP5_exact hBridge19
def q11EdgeS002G018082P05AtanSeries : QI := ⟨((2498946832954310264198744253647453026463774035543096025630329653797782717110045743643851801563819896024747058048274933878098884955240993031566673063854790267211 : Rat) / (6435 * 2 ^ 520)), ((2498946832976186578184335947835051828615836485153600496885394204146578993641039374563210372158293788408399917553926401870070632752083010158055767853341762793141 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS002G018082P05AtanShifted : QI := ⟨((2498946832954310264198744253647453026463774035543096025630329653797782717110045743643851801563819896024747058048274933878098884955240993031566673063854790267211 : Rat) / (6435 * 2 ^ 520)), ((2498946832976186578184335947835051828615836485153600496885394204146578993641039374563210372158293788408399917553926401870070632752083010158055767853341762793141 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS002G018082P05AtanPositive : QI := ⟨((614089885416817349682243902709090417380800285412760148035974864907141029072288789964171118864455943178084610454280753136096710938138851017623907015906985411371507459178781151 : Rat) / (122737884521484375 * 2 ^ 520)), ((614089885417234607260064282472597306455923762942585861854293929824511857744786101781702818933070591694208850141719577182139515698239262727030975168743449607257447718733325857 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS002G018082P05AtanValue : QI := ⟨((801355821511 : Rat) / 549755813888), ((100169477689 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_e21c4197b332d401 : q11EdgeS002G018082P05AtanSeries.lo = N3.frac (2498946832954310264198744253647453026463774035543096025630329653797782717110045743643851801563819896024747058048274933878098884955240993031566673063854790267211) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G018082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_958de5c130b52952 : q11EdgeS002G018082P05AtanSeries.hi = N3.frac (2498946832976186578184335947835051828615836485153600496885394204146578993641039374563210372158293788408399917553926401870070632752083010158055767853341762793141) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G018082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P05AtanSeries_exact : atser q11EdgeS002G018082P05AtanRatio = q11EdgeS002G018082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G018082P05AtanRatio q11EdgeS002G018082P05AtanDown q11EdgeS002G018082P05AtanUp q11EdgeS002G018082P05AtanH0 q11EdgeS002G018082P05AtanP6 q11EdgeS002G018082P05AtanSeries
    q11EdgeS002G018082P05AtanDown_exact q11EdgeS002G018082P05AtanUp_exact q11EdgeS002G018082P05AtanH0_exact q11EdgeS002G018082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082P05AtanDown = N3.frac (124930690283) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G018082P05AtanUp = N3.frac (31232672571) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G018082P05AtanH0 = N3.frac (1272755174112860896581526611837817557184556581868431742900912962878380551135323466548179211371763695849978395108975550995099) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_86ebac44655003d7
  have hBridge7 : q11EdgeS002G018082P05AtanP6 = N3.frac (14455385406005528809918806379102276143442945536619334118870818608433936008663885789391384391993466526274415292653638233505811911570961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_73fac9102c0d6d35
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (124930690283 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 124930690283 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G018082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (124930690283 : Int) * (1272755174112860896581526611837817557184556581868431742900912962878380551135323466548179211371763695849978395108975550995099 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (159006182463179563957888394602832746663283479800094179527279841323298836830497940020352488153465001857697063311600826594787985619923017 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G018082P05AtanDown * q11EdgeS002G018082P05AtanH0) = N3.frac (159006182463179563957888394602832746663283479800094179527279841323298836830497940020352488153465001857697063311600826594787985619923017) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (124930690283 : Int) * (14455385406005528809918806379102276143442945536619334118870818608433936008663885789391384391993466526274415292653638233505811911570961 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1805921277079074927937599978124671144456810310116627265674344945256933111165029120201740010544736031553516858793430483343241821204923912667671963 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G018082P05AtanDown * q11EdgeS002G018082P05AtanP6) = N3.frac (1805921277079074927937599978124671144456810310116627265674344945256933111165029120201740010544736031553516858793430483343241821204923912667671963) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1805921277079074927937599978124671144456810310116627265674344945256933111165029120201740010544736031553516858793430483343241821204923912667671963 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1805921277079074927937599978124671144456810310116627265674344945256933111165029120201740010544736031553516858793430483343241821204923912667671963 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G018082P05AtanDown * q11EdgeS002G018082P05AtanP6) / (13 : Rat)) = N3.frac (1805921277079074927937599978124671144456810310116627265674344945256933111165029120201740010544736031553516858793430483343241821204923912667671963) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((159006182463179563957888394602832746663283479800094179527279841323298836830497940020352488153465001857697063311600826594787985619923017 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1805921277079074927937599978124671144456810310116627265674344945256933111165029120201740010544736031553516858793430483343241821204923912667671963 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2498946832954310264198744253647453026463774035543096025630329653797782717110045743643851801563819896024747058048274933878098884955240993031566673063854790267211 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G018082P05AtanDown * q11EdgeS002G018082P05AtanH0) - ((q11EdgeS002G018082P05AtanDown * q11EdgeS002G018082P05AtanP6) / (13 : Rat))) = N3.frac (2498946832954310264198744253647453026463774035543096025630329653797782717110045743643851801563819896024747058048274933878098884955240993031566673063854790267211) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((159006182463179563957888394602832746663283479800094179527279841323298836830497940020352488153465001857697063311600826594787985619923017 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1805921277079074927937599978124671144456810310116627265674344945256933111165029120201740010544736031553516858793430483343241821204923912667671963 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2498946832956098126263052537826111250442117459976108267837345114790800318605850107423905180392819618635186346719512915568304381133750802434559547737395785510581 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G018082P05AtanDown * q11EdgeS002G018082P05AtanH0) + ((q11EdgeS002G018082P05AtanDown * q11EdgeS002G018082P05AtanP6) / (13 : Rat))) = N3.frac (2498946832956098126263052537826111250442117459976108267837345114790800318605850107423905180392819618635186346719512915568304381133750802434559547737395785510581) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((31232672571 : Int) * 1099511627776 - (124930690283 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G018082P05AtanUp - q11EdgeS002G018082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((2498946832956098126263052537826111250442117459976108267837345114790800318605850107423905180392819618635186346719512915568304381133750802434559547737395785510581 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2498946832976186578184335947835051828615836485153600496885394204146578993641039374563210372158293788408399917553926401870070632752083010158055767853341762793141 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G018082P05AtanDown * q11EdgeS002G018082P05AtanH0) + ((q11EdgeS002G018082P05AtanDown * q11EdgeS002G018082P05AtanP6) / (13 : Rat))) + (q11EdgeS002G018082P05AtanUp - q11EdgeS002G018082P05AtanDown)) = N3.frac (2498946832976186578184335947835051828615836485153600496885394204146578993641039374563210372158293788408399917553926401870070632752083010158055767853341762793141) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G018082P05AtanSeries.lo = N3.frac (2498946832954310264198744253647453026463774035543096025630329653797782717110045743643851801563819896024747058048274933878098884955240993031566673063854790267211) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e21c4197b332d401
  have hBridge52 : q11EdgeS002G018082P05AtanSeries.hi = N3.frac (2498946832976186578184335947835051828615836485153600496885394204146578993641039374563210372158293788408399917553926401870070632752083010158055767853341762793141) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_958de5c130b52952
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (2498946832954310264198744253647453026463774035543096025630329653797782717110045743643851801563819896024747058048274933878098884955240993031566673063854790267211 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2498946832954310264198744253647453026463774035543096025630329653797782717110045743643851801563819896024747058048274933878098884955240993031566673063854790267211 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G018082P05AtanDown * q11EdgeS002G018082P05AtanH0) - ((q11EdgeS002G018082P05AtanDown * q11EdgeS002G018082P05AtanP6) / (13 : Rat))) = q11EdgeS002G018082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (2498946832976186578184335947835051828615836485153600496885394204146578993641039374563210372158293788408399917553926401870070632752083010158055767853341762793141 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2498946832976186578184335947835051828615836485153600496885394204146578993641039374563210372158293788408399917553926401870070632752083010158055767853341762793141 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G018082P05AtanDown * q11EdgeS002G018082P05AtanH0) + ((q11EdgeS002G018082P05AtanDown * q11EdgeS002G018082P05AtanP6) / (13 : Rat))) + (q11EdgeS002G018082P05AtanUp - q11EdgeS002G018082P05AtanDown)) = q11EdgeS002G018082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a3663d5f8889e15f : q11EdgeS002G018082P05AtanShifted.lo = N3.frac (2498946832954310264198744253647453026463774035543096025630329653797782717110045743643851801563819896024747058048274933878098884955240993031566673063854790267211) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G018082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_343e590d5cee0dc9 : q11EdgeS002G018082P05AtanShifted.hi = N3.frac (2498946832976186578184335947835051828615836485153600496885394204146578993641039374563210372158293788408399917553926401870070632752083010158055767853341762793141) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G018082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P05AtanShifted_exact : atanS q11EdgeS002G018082P05AtanReduced = q11EdgeS002G018082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G018082P05AtanReduced q11EdgeS002G018082P05AtanRatio q11EdgeS002G018082P05AtanIndex q11EdgeS002G018082P05AtanSeries q11EdgeS002G018082P05AtanShifted
    q11EdgeS002G018082P05AtanIndex_exact q11EdgeS002G018082P05AtanRatio_exact q11EdgeS002G018082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082P05AtanSeries.lo = N3.frac (2498946832954310264198744253647453026463774035543096025630329653797782717110045743643851801563819896024747058048274933878098884955240993031566673063854790267211) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e21c4197b332d401
  have hBridge5 : q11EdgeS002G018082P05AtanSeries.hi = N3.frac (2498946832976186578184335947835051828615836485153600496885394204146578993641039374563210372158293788408399917553926401870070632752083010158055767853341762793141) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_958de5c130b52952
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (2498946832954310264198744253647453026463774035543096025630329653797782717110045743643851801563819896024747058048274933878098884955240993031566673063854790267211 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2498946832954310264198744253647453026463774035543096025630329653797782717110045743643851801563819896024747058048274933878098884955240993031566673063854790267211 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G018082P05AtanSeries.lo) = N3.frac (2498946832954310264198744253647453026463774035543096025630329653797782717110045743643851801563819896024747058048274933878098884955240993031566673063854790267211) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (2498946832976186578184335947835051828615836485153600496885394204146578993641039374563210372158293788408399917553926401870070632752083010158055767853341762793141 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2498946832976186578184335947835051828615836485153600496885394204146578993641039374563210372158293788408399917553926401870070632752083010158055767853341762793141 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G018082P05AtanSeries.hi) = N3.frac (2498946832976186578184335947835051828615836485153600496885394204146578993641039374563210372158293788408399917553926401870070632752083010158055767853341762793141) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G018082P05AtanShifted.lo = N3.frac (2498946832954310264198744253647453026463774035543096025630329653797782717110045743643851801563819896024747058048274933878098884955240993031566673063854790267211) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a3663d5f8889e15f
  have hBridge17 : q11EdgeS002G018082P05AtanShifted.hi = N3.frac (2498946832976186578184335947835051828615836485153600496885394204146578993641039374563210372158293788408399917553926401870070632752083010158055767853341762793141) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_343e590d5cee0dc9
  have hInt18 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (2498946832954310264198744253647453026463774035543096025630329653797782717110045743643851801563819896024747058048274933878098884955240993031566673063854790267211 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2498946832954310264198744253647453026463774035543096025630329653797782717110045743643851801563819896024747058048274933878098884955240993031566673063854790267211 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G018082P05AtanSeries.lo) = q11EdgeS002G018082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (2498946832976186578184335947835051828615836485153600496885394204146578993641039374563210372158293788408399917553926401870070632752083010158055767853341762793141 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2498946832976186578184335947835051828615836485153600496885394204146578993641039374563210372158293788408399917553926401870070632752083010158055767853341762793141 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G018082P05AtanSeries.hi) = q11EdgeS002G018082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G018082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d4382a0e330fe4e5 : q11EdgeS002G018082P05AtanPositive.lo = N3.frac (614089885416817349682243902709090417380800285412760148035974864907141029072288789964171118864455943178084610454280753136096710938138851017623907015906985411371507459178781151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G018082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2df18d5029369865 : q11EdgeS002G018082P05AtanPositive.hi = N3.frac (614089885417234607260064282472597306455923762942585861854293929824511857744786101781702818933070591694208850141719577182139515698239262727030975168743449607257447718733325857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G018082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P05AtanPositive_exact : atanP q11EdgeS002G018082P05AtanMagnitude = q11EdgeS002G018082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G018082P05AtanMagnitude q11EdgeS002G018082P05AtanReduced q11EdgeS002G018082P05AtanShifted q11EdgeS002G018082P05AtanPositive
    q11EdgeS002G018082P05AtanReduced_exact q11EdgeS002G018082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082P05AtanMagnitude = N3.frac (59590869051005080973) (6770941040625000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6770941040625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6770941040624999999 rfl
  have hInt7 : (1 : Int) * 6770941040625000000 < (59590869051005080973 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52819928010380080972 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G018082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G018082P05AtanShifted.lo = N3.frac (2498946832954310264198744253647453026463774035543096025630329653797782717110045743643851801563819896024747058048274933878098884955240993031566673063854790267211) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a3663d5f8889e15f
  have hBridge24 : q11EdgeS002G018082P05AtanShifted.hi = N3.frac (2498946832976186578184335947835051828615836485153600496885394204146578993641039374563210372158293788408399917553926401870070632752083010158055767853341762793141) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_343e590d5cee0dc9
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (2498946832976186578184335947835051828615836485153600496885394204146578993641039374563210372158293788408399917553926401870070632752083010158055767853341762793141 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (614089885416817349682243902709090417380800285412760148035974864907141029072288789964171118864455943178084610454280753136096710938138851017623907015906985411371507459178781151 : Int) * 100000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G018082P05AtanShifted.hi) = N3.frac (614089885416817349682243902709090417380800285412760148035974864907141029072288789964171118864455943178084610454280753136096710938138851017623907015906985411371507459178781151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (2498946832954310264198744253647453026463774035543096025630329653797782717110045743643851801563819896024747058048274933878098884955240993031566673063854790267211 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (614089885417234607260064282472597306455923762942585861854293929824511857744786101781702818933070591694208850141719577182139515698239262727030975168743449607257447718733325857 : Int) * 200000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G018082P05AtanShifted.lo) = N3.frac (614089885417234607260064282472597306455923762942585861854293929824511857744786101781702818933070591694208850141719577182139515698239262727030975168743449607257447718733325857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G018082P05AtanPositive.lo = N3.frac (614089885416817349682243902709090417380800285412760148035974864907141029072288789964171118864455943178084610454280753136096710938138851017623907015906985411371507459178781151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d4382a0e330fe4e5
  have hBridge46 : q11EdgeS002G018082P05AtanPositive.hi = N3.frac (614089885417234607260064282472597306455923762942585861854293929824511857744786101781702818933070591694208850141719577182139515698239262727030975168743449607257447718733325857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2df18d5029369865
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (614089885416817349682243902709090417380800285412760148035974864907141029072288789964171118864455943178084610454280753136096710938138851017623907015906985411371507459178781151 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (614089885416817349682243902709090417380800285412760148035974864907141029072288789964171118864455943178084610454280753136096710938138851017623907015906985411371507459178781151 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G018082P05AtanShifted.hi) = q11EdgeS002G018082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (614089885417234607260064282472597306455923762942585861854293929824511857744786101781702818933070591694208850141719577182139515698239262727030975168743449607257447718733325857 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (614089885417234607260064282472597306455923762942585861854293929824511857744786101781702818933070591694208850141719577182139515698239262727030975168743449607257447718733325857 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G018082P05AtanShifted.lo) = q11EdgeS002G018082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G018082P05AtanValue_exact : atanI q11EdgeS002G018082P05AtanArgument = q11EdgeS002G018082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G018082P05AtanArgument q11EdgeS002G018082P05AtanMagnitude q11EdgeS002G018082P05AtanPositive q11EdgeS002G018082P05AtanValue
    q11EdgeS002G018082P05AtanMagnitude_exact q11EdgeS002G018082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082P05AtanArgument = N3.frac (59590869051005080973) (6770941040625000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6770941040625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6770941040624999999 rfl
  have hInt7 : (0 : Int) * 6770941040625000000 ≤ (59590869051005080973 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59590869051005080973 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G018082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G018082P05AtanPositive.lo = N3.frac (614089885416817349682243902709090417380800285412760148035974864907141029072288789964171118864455943178084610454280753136096710938138851017623907015906985411371507459178781151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d4382a0e330fe4e5
  have hBridge10 : q11EdgeS002G018082P05AtanPositive.hi = N3.frac (614089885417234607260064282472597306455923762942585861854293929824511857744786101781702818933070591694208850141719577182139515698239262727030975168743449607257447718733325857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2df18d5029369865
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1602711643022 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (614089885416817349682243902709090417380800285412760148035974864907141029072288789964171118864455943178084610454280753136096710938138851017623907015906985411371507459178781151 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 265222549518845151522506772331813407033566465623845165441725632595977543837668639344878247262170259998955131933727496355582595531133762034410411825970340708587535535676850176 rfl
  have hInt13 : (614089885416817349682243902709090417380800285412760148035974864907141029072288789964171118864455943178084610454280753136096710938138851017623907015906985411371507459178781151 : Int) * 1099511627776 < ((1602711643022 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 156062821717388307148190741649898603856715365701897272964773966477994875759612975868598613620173605026363984313489484783303665386321688051552969674782350491412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS002G018082P05AtanPositive.lo) = N3.frac (1602711643022) 1099511627776 := root129_rdn_cert (1602711643022 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1602711643024 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (614089885417234607260064282472597306455923762942585861854293929824511857744786101781702818933070591694208850141719577182139515698239262727030975168743449607257447718733325857 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 302716736873768440771758787528987323155714824259234122467840805437537643718907661054504465621692156359878902970285148367261190431614508473437329872110746723696921888300204031 rfl
  have hInt17 : (614089885417234607260064282472597306455923762942585861854293929824511857744786101781702818933070591694208850141719577182139515698239262727030975168743449607257447718733325857 : Int) * 1099511627776 ≤ (1602711643024 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 118568634362465017898938726452724687734567007066508315938658793636434775878373954158972395260651708665440213276931832771625070485840941612526051628641944476303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS002G018082P05AtanPositive.hi) = N3.frac (1602711643024) 1099511627776 := root129_rup_cert (1602711643024 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G018082P05AtanValue.lo = N3.frac (801355821511) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G018082P05AtanValue.hi = N3.frac (100169477689) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1602711643022 : Int) * 549755813888 = (801355821511 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G018082P05AtanPositive.lo) = q11EdgeS002G018082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1602711643024 : Int) * 68719476736 = (100169477689 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G018082P05AtanPositive.hi) = q11EdgeS002G018082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G018082P05 : EV := ⟨⟨((-686015857813 : Rat) / 1099511627776), ((-686015857811 : Rat) / 1099511627776)⟩, ⟨((930275411953 : Rat) / 2199023255552), ((930275411955 : Rat) / 2199023255552)⟩, ⟨((801355821511 : Rat) / 549755813888), ((100169477689 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS002G018082P05AtU_exact : edge q11EdgeS002G018082P05U q11EdgeS002G018082Y = q11EdgeS002G018082P05 := by
  refine q11Edge082_exact q11EdgeS002G018082P05U q11EdgeS002G018082Y q11EdgeS002G018082P05LogArgument q11EdgeS002G018082P05AtanArgument q11EdgeS002G018082P05LogValue q11EdgeS002G018082P05AtanValue q11EdgeS002G018082P05
    q11EdgeS002G018082P05LogArgument_exact q11EdgeS002G018082P05AtanArgument_exact q11EdgeS002G018082P05LogValue_exact q11EdgeS002G018082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082P05U = N3.frac (59590869051005080973) (39286303598317322500) := rfl
  have hBridge5 : q11EdgeS002G018082Y = N3.frac (2708376416250000) (15714521439326929) := rfl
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
  have hInt17 : 0 < (39286303598317322500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39286303598317322499 rfl
  have hInt18 : (0 : Int) * 39286303598317322500 ≤ (59590869051005080973 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59590869051005080973 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G018082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15714521439326929 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15714521439326928 rfl
  have hInt22 : (0 : Int) * 15714521439326929 ≤ (2708376416250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2708376416250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G018082P05LogValue.lo = N3.frac (930275411953) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G018082P05LogValue.hi = N3.frac (930275411955) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (930275411953 : Int) * (2199023255552 : Int) = (930275411953 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P05LogValue.lo) = N3.frac (930275411953) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (930275411955 : Int) * (2199023255552 : Int) = (930275411955 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P05LogValue.hi) = N3.frac (930275411955) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G018082P05AtanValue.lo = N3.frac (801355821511) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G018082P05AtanValue.hi = N3.frac (100169477689) (68719476736) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((930275411953 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1268747843599 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1268747843599) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (39286303598317322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (86391495237376010633105899520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (59590869051005080973 : Int) * (-1268747843599 : Int) * (86391495237376010633105899520000 : Int) = (-75605786606653084028086134741827 : Int) * 39286303598317322500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G018082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P05LogValue.lo) - (1 : Rat))) = N3.frac (-75605786606653084028086134741827) (86391495237376010633105899520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15714521439326929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (539946845233600066456911872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2708376416250000 : Int) * (801355821511 : Int) * (539946845233600066456911872 : Int) = (135648325500314802497109375 : Int) * 15714521439326929 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G018082Y * q11EdgeS002G018082P05AtanValue.lo) = N3.frac (135648325500314802497109375) (539946845233600066456911872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (86391495237376010633105899520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (539946845233600066456911872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (86391495237376010633105899520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-75605786606653084028086134741827 : Int) * 539946845233600066456911872 + (135648325500314802497109375 : Int) * 86391495237376010633105899520000) * (86391495237376010633105899520000 : Int) = (-53902054526602715628548634741827 : Int) * 86391495237376010633105899520000 * 539946845233600066456911872 := rfl
  have hBridge57 : ((q11EdgeS002G018082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082P05AtanValue.lo)) = N3.frac (-53902054526602715628548634741827) (86391495237376010633105899520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((930275411955 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1268747843597 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1268747843597) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (39286303598317322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (86391495237376010633105899520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (59590869051005080973 : Int) * (-1268747843597 : Int) * (86391495237376010633105899520000 : Int) = (-75605786606533902289984124579881 : Int) * 39286303598317322500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G018082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P05LogValue.hi) - (1 : Rat))) = N3.frac (-75605786606533902289984124579881) (86391495237376010633105899520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15714521439326929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (67493355654200008307113984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2708376416250000 : Int) * (100169477689 : Int) * (67493355654200008307113984 : Int) = (16956040687560509502890625 : Int) * 15714521439326929 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS002G018082Y * q11EdgeS002G018082P05AtanValue.hi) = N3.frac (16956040687560509502890625) (67493355654200008307113984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (86391495237376010633105899520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (67493355654200008307113984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (86391495237376010633105899520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-75605786606533902289984124579881 : Int) * 67493355654200008307113984 + (16956040687560509502890625 : Int) * 86391495237376010633105899520000) * (86391495237376010633105899520000 : Int) = (-53902054526456450126284124579881 : Int) * 86391495237376010633105899520000 * 67493355654200008307113984 := rfl
  have hBridge77 : ((q11EdgeS002G018082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082P05AtanValue.hi)) = N3.frac (-53902054526456450126284124579881) (86391495237376010633105899520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (86391495237376010633105899520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-686015857813 : Int) * 86391495237376010633105899520000 ≤ (-53902054526602715628548634741827 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 547037690408514315114667573248 rfl
  have hInt80 : (-53902054526602715628548634741827 : Int) * 1099511627776 < ((-686015857813 : Int)+1) * 86391495237376010633105899520000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85844457546967496317991231946751 rfl
  have hBridge81 : (rdn ((q11EdgeS002G018082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082P05AtanValue.lo))) = N3.frac (-686015857813) 1099511627776 := root129_rdn_cert (-686015857813 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (86391495237376010633105899520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-686015857811 : Int)-1) * 86391495237376010633105899520000 < (-53902054526456450126284124579881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74976162935358285958548599865343 rfl
  have hInt84 : (-53902054526456450126284124579881 : Int) * 1099511627776 ≤ (-686015857811 : Int) * 86391495237376010633105899520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11415332302017724674557299654656 rfl
  have hBridge85 : (rup ((q11EdgeS002G018082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082P05AtanValue.hi))) = N3.frac (-686015857811) 1099511627776 := root129_rup_cert (-686015857811 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G018082P05.g.lo = N3.frac (-686015857813) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-686015857813 : Int) * 1099511627776 = (-686015857813 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G018082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082P05AtanValue.lo))) = q11EdgeS002G018082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G018082P05.g.hi = N3.frac (-686015857811) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-686015857811 : Int) * 1099511627776 = (-686015857811 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G018082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082P05AtanValue.hi))) = q11EdgeS002G018082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G018082P05.l.lo = N3.frac (930275411953) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (930275411953 : Int) * 2199023255552 = (930275411953 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P05LogValue.lo) = q11EdgeS002G018082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G018082P05.l.hi = N3.frac (930275411955) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (930275411955 : Int) * 2199023255552 = (930275411955 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P05LogValue.hi) = q11EdgeS002G018082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G018082P05.a.lo = N3.frac (801355821511) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (801355821511 : Int) * 549755813888 = (801355821511 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G018082P05AtanValue.lo = q11EdgeS002G018082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G018082P05.a.hi = N3.frac (100169477689) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (100169477689 : Int) * 68719476736 = (100169477689 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS002G018082P05AtanValue.hi = q11EdgeS002G018082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G018082P05_exact : edge (q11EdgeS002G018082X - pinnedEdge 5) q11EdgeS002G018082Y = q11EdgeS002G018082P05 := by
  rw [q11EdgeS002G018082P05U_exact]
  exact q11EdgeS002G018082P05AtU_exact

end Li2Lean.P0.Q11Data
end
