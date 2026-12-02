/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G034.Coordinates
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
def q11EdgeS004G034082P05U : Rat := ((119288356794263072957 : Rat) / 133019550532322402500)
def q11EdgeS004G034082P05LogArgument : Rat := ((31545494561330600134976006447096704723849 : Rat) / 17694200823821073154304890203372006250000)
def q11EdgeS004G034082P05AtanArgument : Rat := ((6278334568119109103 : Rat) / 6925760355000000000)
theorem q11EdgeS004G034082P05U_exact : q11EdgeS004G034082X - pinnedEdge 5 = q11EdgeS004G034082P05U := by
  have hBridge1 : q11EdgeS004G034082X = N3.frac (471360927020090350289) (266039101064644805000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (133019550532322402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((471360927020090350289 : Int) * 32 - (28 : Int) * 266039101064644805000) * (133019550532322402500 : Int) = (119288356794263072957 : Int) * 266039101064644805000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G034082X - pinnedEdge 5) = N3.frac (119288356794263072957) (133019550532322402500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G034082P05U = N3.frac (119288356794263072957) (133019550532322402500) := rfl
  have hInt9 : (133019550532322402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (133019550532322402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (119288356794263072957 : Int) * 133019550532322402500 = (119288356794263072957 : Int) * 133019550532322402500 := rfl
  have hBridge12 : (q11EdgeS004G034082X - pinnedEdge 5) = q11EdgeS004G034082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G034082P05LogArgument_exact : q11EdgeS004G034082P05U ^ 2 + q11EdgeS004G034082Y ^ 2 = q11EdgeS004G034082P05LogArgument := by
  have hBridge1 : q11EdgeS004G034082P05U = N3.frac (119288356794263072957) (133019550532322402500) := rfl
  have hInt2 : (133019550532322402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (133019550532322402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17694200823821073154304890203372006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (119288356794263072957 : Int) * (119288356794263072957 : Int) * (17694200823821073154304890203372006250000 : Int) = (14229712066675409039951006447096704723849 : Int) * 133019550532322402500 * 133019550532322402500 := rfl
  have hBridge6 : (q11EdgeS004G034082P05U * q11EdgeS004G034082P05U) = N3.frac (14229712066675409039951006447096704723849) (17694200823821073154304890203372006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P05U ^ 2) = (q11EdgeS004G034082P05U * q11EdgeS004G034082P05U) := pow_two q11EdgeS004G034082P05U
  have hBridge8 : (q11EdgeS004G034082P05U ^ 2) = N3.frac (14229712066675409039951006447096704723849) (17694200823821073154304890203372006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082Y = N3.frac (52635778698000000) (53207820212928961) := rfl
  have hInt10 : (53207820212928961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (53207820212928961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2831072131811371704688782432539521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (52635778698000000 : Int) * (52635778698000000 : Int) * (2831072131811371704688782432539521 : Int) = (2770525199144830575204000000000000 : Int) * 53207820212928961 * 53207820212928961 := rfl
  have hBridge14 : (q11EdgeS004G034082Y * q11EdgeS004G034082Y) = N3.frac (2770525199144830575204000000000000) (2831072131811371704688782432539521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G034082Y ^ 2) = (q11EdgeS004G034082Y * q11EdgeS004G034082Y) := pow_two q11EdgeS004G034082Y
  have hBridge16 : (q11EdgeS004G034082Y ^ 2) = N3.frac (2770525199144830575204000000000000) (2831072131811371704688782432539521) := hBridge15.trans hBridge14
  have hInt17 : (17694200823821073154304890203372006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2831072131811371704688782432539521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (17694200823821073154304890203372006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((14229712066675409039951006447096704723849 : Int) * 2831072131811371704688782432539521 + (2770525199144830575204000000000000 : Int) * 17694200823821073154304890203372006250000) * (17694200823821073154304890203372006250000 : Int) = (31545494561330600134976006447096704723849 : Int) * 17694200823821073154304890203372006250000 * 2831072131811371704688782432539521 := rfl
  have hBridge21 : ((q11EdgeS004G034082P05U ^ 2) + (q11EdgeS004G034082Y ^ 2)) = N3.frac (31545494561330600134976006447096704723849) (17694200823821073154304890203372006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G034082P05LogArgument = N3.frac (31545494561330600134976006447096704723849) (17694200823821073154304890203372006250000) := rfl
  have hInt23 : (17694200823821073154304890203372006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (17694200823821073154304890203372006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (31545494561330600134976006447096704723849 : Int) * 17694200823821073154304890203372006250000 = (31545494561330600134976006447096704723849 : Int) * 17694200823821073154304890203372006250000 := rfl
  have hBridge26 : ((q11EdgeS004G034082P05U ^ 2) + (q11EdgeS004G034082Y ^ 2)) = q11EdgeS004G034082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G034082P05AtanArgument_exact : q11EdgeS004G034082P05U / q11EdgeS004G034082Y = q11EdgeS004G034082P05AtanArgument := by
  have hBridge1 : q11EdgeS004G034082P05U = N3.frac (119288356794263072957) (133019550532322402500) := rfl
  have hBridge2 : q11EdgeS004G034082Y = N3.frac (52635778698000000) (53207820212928961) := rfl
  have hInt3 : (133019550532322402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (53207820212928961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6925760355000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52635778698000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (119288356794263072957 : Int) * 53207820212928961 * (6925760355000000000 : Int) = (6278334568119109103 : Int) * 133019550532322402500 * (52635778698000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G034082P05U / q11EdgeS004G034082Y) = N3.frac (6278334568119109103) (6925760355000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G034082P05AtanArgument = N3.frac (6278334568119109103) (6925760355000000000) := rfl
  have hInt10 : (6925760355000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6925760355000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6278334568119109103 : Int) * 6925760355000000000 = (6278334568119109103 : Int) * 6925760355000000000 := rfl
  have hBridge13 : (q11EdgeS004G034082P05U / q11EdgeS004G034082Y) = q11EdgeS004G034082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G034082P05LogK : Int := 1
def q11EdgeS004G034082P05LogDown : Rat := ((980113157397 : Rat) / 1099511627776)
def q11EdgeS004G034082P05LogUp : Rat := ((490056578699 : Rat) / 549755813888)
def q11EdgeS004G034082P05LogY : Rat := ((-119398470379 : Rat) / 2079624785173)
theorem q11EdgeS004G034082P05LogK_exact : logRed q11EdgeS004G034082P05LogArgument = q11EdgeS004G034082P05LogK := by
  have hBridge1 : q11EdgeS004G034082P05LogArgument = N3.frac (31545494561330600134976006447096704723849) (17694200823821073154304890203372006250000) := rfl
  have hInt2 : (17694200823821073154304890203372006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2323578841167080411435317541597526078649 : Int) * 31545494561330600134976006447096704723849 + (-4142512251707910204068740947430623878304 : Int) * 17694200823821073154304890203372006250000 = 1 := rfl
  have hBridge4 : q11EdgeS004G034082P05LogArgument.num = (31545494561330600134976006447096704723849 : Int) ∧ q11EdgeS004G034082P05LogArgument.den = (17694200823821073154304890203372006250000 : Nat) := N3.canonical hInt2 (2323578841167080411435317541597526078649) (-4142512251707910204068740947430623878304) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 31545494561330600134976006447096704723849 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (31545494561330600134976006447096704723849 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 31545494561330600134976006447096704723849 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 133 ≤ 17694200823821073154304890203372006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (17694200823821073154304890203372006250000 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 17694200823821073154304890203372006250000 = 133 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (17694200823821073154304890203372006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (35388401647642146308609780406744012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (31545494561330600134976006447096704723849 : Int) * 1 * (35388401647642146308609780406744012500000 : Int) = (31545494561330600134976006447096704723849 : Int) * 17694200823821073154304890203372006250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G034082P05LogArgument / pow2z (1 : Int)) = N3.frac (31545494561330600134976006447096704723849) (35388401647642146308609780406744012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (35388401647642146308609780406744012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35388401647642146308609780406744012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (31545494561330600134976006447096704723849 : Int) * 3 ≤ (4 : Int) * 35388401647642146308609780406744012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46917122906576784829511102285685935828453 rfl
  have hBridge42 : (q11EdgeS004G034082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (35388401647642146308609780406744012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35388401647642146308609780406744012499999 rfl
  have hInt45 : (2 : Int) * 35388401647642146308609780406744012500000 ≤ (31545494561330600134976006447096704723849 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23859680388707507787708458527802089171547 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G034082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (134 : Int) - 133 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G034082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G034082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 31545494561330600134976006447096704723849 : Int) - (Nat.log2 17694200823821073154304890203372006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G034082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G034082P05LogDown_exact : rdn (q11EdgeS004G034082P05LogArgument / pow2z q11EdgeS004G034082P05LogK) = q11EdgeS004G034082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G034082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G034082P05LogK]
  have hBridge8 : pow2z q11EdgeS004G034082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082P05LogArgument = N3.frac (31545494561330600134976006447096704723849) (17694200823821073154304890203372006250000) := rfl
  have hInt10 : (17694200823821073154304890203372006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (35388401647642146308609780406744012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31545494561330600134976006447096704723849 : Int) * 1 * (35388401647642146308609780406744012500000 : Int) = (31545494561330600134976006447096704723849 : Int) * 17694200823821073154304890203372006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082P05LogArgument / pow2z q11EdgeS004G034082P05LogK) = N3.frac (31545494561330600134976006447096704723849) (35388401647642146308609780406744012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (35388401647642146308609780406744012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (980113157397 : Int) * 35388401647642146308609780406744012500000 ≤ (31545494561330600134976006447096704723849 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23822139985073919302467236505007095529824 rfl
  have hInt18 : (31545494561330600134976006447096704723849 : Int) * 1099511627776 < ((980113157397 : Int)+1) * 35388401647642146308609780406744012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11566261662568227006142543901736916970175 rfl
  have hBridge19 : (rdn (q11EdgeS004G034082P05LogArgument / pow2z q11EdgeS004G034082P05LogK)) = N3.frac (980113157397) 1099511627776 := root129_rdn_cert (980113157397 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G034082P05LogDown = N3.frac (980113157397) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (980113157397 : Int) * 1099511627776 = (980113157397 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G034082P05LogArgument / pow2z q11EdgeS004G034082P05LogK)) = q11EdgeS004G034082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G034082P05LogUp_exact : rup (q11EdgeS004G034082P05LogArgument / pow2z q11EdgeS004G034082P05LogK) = q11EdgeS004G034082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G034082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G034082P05LogK]
  have hBridge8 : pow2z q11EdgeS004G034082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082P05LogArgument = N3.frac (31545494561330600134976006447096704723849) (17694200823821073154304890203372006250000) := rfl
  have hInt10 : (17694200823821073154304890203372006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (35388401647642146308609780406744012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31545494561330600134976006447096704723849 : Int) * 1 * (35388401647642146308609780406744012500000 : Int) = (31545494561330600134976006447096704723849 : Int) * 17694200823821073154304890203372006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082P05LogArgument / pow2z q11EdgeS004G034082P05LogK) = N3.frac (31545494561330600134976006447096704723849) (35388401647642146308609780406744012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (35388401647642146308609780406744012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((980113157398 : Int)-1) * 35388401647642146308609780406744012500000 < (31545494561330600134976006447096704723849 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23822139985073919302467236505007095529823 rfl
  have hInt18 : (31545494561330600134976006447096704723849 : Int) * 1099511627776 ≤ (980113157398 : Int) * 35388401647642146308609780406744012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11566261662568227006142543901736916970176 rfl
  have hBridge19 : (rup (q11EdgeS004G034082P05LogArgument / pow2z q11EdgeS004G034082P05LogK)) = N3.frac (980113157398) 1099511627776 := root129_rup_cert (980113157398 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G034082P05LogUp = N3.frac (490056578699) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (980113157398 : Int) * 549755813888 = (490056578699 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G034082P05LogArgument / pow2z q11EdgeS004G034082P05LogK)) = q11EdgeS004G034082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G034082P05LogY_exact : logCoordinate q11EdgeS004G034082P05LogDown = q11EdgeS004G034082P05LogY := by
  have hBridge1 : q11EdgeS004G034082P05LogDown = N3.frac (980113157397) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((980113157397 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-119398470379 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G034082P05LogDown - (1 : Rat)) = N3.frac (-119398470379) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((980113157397 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2079624785173 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G034082P05LogDown + (1 : Rat)) = N3.frac (2079624785173) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2079624785173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2079624785173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-119398470379 : Int) * 1099511627776 * (2079624785173 : Int) = (-119398470379 : Int) * 1099511627776 * (2079624785173 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G034082P05LogDown - (1 : Rat)) / (q11EdgeS004G034082P05LogDown + (1 : Rat))) = N3.frac (-119398470379) (2079624785173) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G034082P05LogDown = ((q11EdgeS004G034082P05LogDown - (1 : Rat)) / (q11EdgeS004G034082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G034082P05LogDown = N3.frac (-119398470379) (2079624785173) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G034082P05LogY = N3.frac (-119398470379) (2079624785173) := rfl
  have hInt23 : (2079624785173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2079624785173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-119398470379 : Int) * 2079624785173 = (-119398470379 : Int) * 2079624785173 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G034082P05LogDown = q11EdgeS004G034082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G034082P05LogH0 : Rat := ((5248448725298407299422497264610021465816475888917504361073593547688845894620484367260434816382540758304425953488533090429831052 : Rat) / 5242676815914619559353099240852422777285959785908801862124792387694850488540159948348755081375750798338713035787490707273298785)
def q11EdgeS004G034082P05LogH1 : Rat := ((404875948228931192845271232934338487200823641780299745680970620448573802100941598696260920682445795587 : Rat) / 1212224666945247489239224451135722605922767601281534153171486852904086484167085722531816660474317074665)
def q11EdgeS004G034082P05LogH2 : Rat := ((56191045410616097482292327657331861637715523011550969653657187225569985926752 : Rat) / 280293578022919616480952477619615948315179365490793960553100220896751524638385)
def q11EdgeS004G034082P05LogH3 : Rat := ((1856479446704956913289082975591319517890825626737215 : Rat) / 12962034517721795590595537682474140573018951423653413)
def q11EdgeS004G034082P05LogH4 : Rat := ((47701535670723914870671988 : Rat) / 428159085463478793663352971)
def q11EdgeS004G034082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G034082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G034082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G034082P05LogP1 : Rat := ((14255994728844940403641 : Rat) / 4324839247105846400639929)
def q11EdgeS004G034082P05LogP2 : Rat := ((203233385708854725864274500295001016006056881 : Rat) / 18704234513307064344293705169515354362220709125041)
def q11EdgeS004G034082P05LogP3 : Rat := ((2897294075390743613793149272729959427797872243642786170732945503721 : Rat) / 80892807510222111538514423555444718128478893359536496552121275872078362089)
def q11EdgeS004G034082P05LogP4 : Rat := ((41303809066684116323762136908388862331921380867906178734504665040274828097618877807448161 : Rat) / 349848388728787154181594358192127736197046926776777533382824488572607931938552878075560363773251681)
def q11EdgeS004G034082P05LogP5 : Rat := ((588826884335866619857606637624048817376835780941072980507330958068014119284088306150631165114901914231523154201 : Rat) / 1513038042111001315830620271530280743805471799685079902489117572206306057298747459840910557395599075999628581756851574970649)
def q11EdgeS004G034082P05LogP6 : Rat := ((8394312959294303939326639898662270844877070307380771608327478562554301494613089122249032559098141483120801599254293788564830424845841 : Rat) / 6543646306885846851961643765593940036284932280090988319016747271366686448614189890589201726915568107410981037926475310408260401501356573832992443921)
theorem q11EdgeS004G034082P05LogH6_exact : hsum (q11EdgeS004G034082P05LogY ^ 2) 6 0 = q11EdgeS004G034082P05LogH6 := by
  have hBridge1 : q11EdgeS004G034082P05LogY = N3.frac (-119398470379) (2079624785173) := rfl
  have hInt2 : (2079624785173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2079624785173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4324839247105846400639929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-119398470379 : Int) * (-119398470379 : Int) * (4324839247105846400639929 : Int) = (14255994728844940403641 : Int) * 2079624785173 * 2079624785173 := rfl
  have hBridge6 : (q11EdgeS004G034082P05LogY * q11EdgeS004G034082P05LogY) = N3.frac (14255994728844940403641) (4324839247105846400639929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P05LogY ^ 2) = (q11EdgeS004G034082P05LogY * q11EdgeS004G034082P05LogY) := pow_two q11EdgeS004G034082P05LogY
  have hBridge8 : (q11EdgeS004G034082P05LogY ^ 2) = N3.frac (14255994728844940403641) (4324839247105846400639929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G034082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G034082P05LogH5_exact : hsum (q11EdgeS004G034082P05LogY ^ 2) 5 1 = q11EdgeS004G034082P05LogH5 := by
  have hBridge1 : q11EdgeS004G034082P05LogY = N3.frac (-119398470379) (2079624785173) := rfl
  have hInt2 : (2079624785173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2079624785173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4324839247105846400639929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-119398470379 : Int) * (-119398470379 : Int) * (4324839247105846400639929 : Int) = (14255994728844940403641 : Int) * 2079624785173 * 2079624785173 := rfl
  have hBridge6 : (q11EdgeS004G034082P05LogY * q11EdgeS004G034082P05LogY) = N3.frac (14255994728844940403641) (4324839247105846400639929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P05LogY ^ 2) = (q11EdgeS004G034082P05LogY * q11EdgeS004G034082P05LogY) := pow_two q11EdgeS004G034082P05LogY
  have hBridge8 : (q11EdgeS004G034082P05LogY ^ 2) = N3.frac (14255994728844940403641) (4324839247105846400639929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4324839247105846400639929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14255994728844940403641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4324839247105846400639929 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G034082P05LogY ^ 2) * q11EdgeS004G034082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G034082P05LogY ^ 2) * q11EdgeS004G034082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G034082P05LogY ^ 2) * q11EdgeS004G034082P05LogH6)) = q11EdgeS004G034082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082P05LogY ^ 2) 5 0 q11EdgeS004G034082P05LogH6 q11EdgeS004G034082P05LogH5 q11EdgeS004G034082P05LogH6_exact hBridge32
theorem q11EdgeS004G034082P05LogH4_exact : hsum (q11EdgeS004G034082P05LogY ^ 2) 4 2 = q11EdgeS004G034082P05LogH4 := by
  have hBridge1 : q11EdgeS004G034082P05LogY = N3.frac (-119398470379) (2079624785173) := rfl
  have hInt2 : (2079624785173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2079624785173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4324839247105846400639929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-119398470379 : Int) * (-119398470379 : Int) * (4324839247105846400639929 : Int) = (14255994728844940403641 : Int) * 2079624785173 * 2079624785173 := rfl
  have hBridge6 : (q11EdgeS004G034082P05LogY * q11EdgeS004G034082P05LogY) = N3.frac (14255994728844940403641) (4324839247105846400639929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P05LogY ^ 2) = (q11EdgeS004G034082P05LogY * q11EdgeS004G034082P05LogY) := pow_two q11EdgeS004G034082P05LogY
  have hBridge8 : (q11EdgeS004G034082P05LogY ^ 2) = N3.frac (14255994728844940403641) (4324839247105846400639929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082P05LogH4 = N3.frac (47701535670723914870671988) (428159085463478793663352971) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4324839247105846400639929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (47573231718164310407039219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14255994728844940403641 : Int) * (1 : Int) * (47573231718164310407039219 : Int) = (14255994728844940403641 : Int) * 4324839247105846400639929 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G034082P05LogY ^ 2) * q11EdgeS004G034082P05LogH5) = N3.frac (14255994728844940403641) (47573231718164310407039219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47573231718164310407039219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (428159085463478793663352971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 47573231718164310407039219 + (14255994728844940403641 : Int) * 9) * (428159085463478793663352971 : Int) = (47701535670723914870671988 : Int) * 9 * 47573231718164310407039219 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G034082P05LogY ^ 2) * q11EdgeS004G034082P05LogH5)) = N3.frac (47701535670723914870671988) (428159085463478793663352971) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (428159085463478793663352971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (428159085463478793663352971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (47701535670723914870671988 : Int) * 428159085463478793663352971 = (47701535670723914870671988 : Int) * 428159085463478793663352971 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G034082P05LogY ^ 2) * q11EdgeS004G034082P05LogH5)) = q11EdgeS004G034082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082P05LogY ^ 2) 4 1 q11EdgeS004G034082P05LogH5 q11EdgeS004G034082P05LogH4 q11EdgeS004G034082P05LogH5_exact hBridge32
theorem q11EdgeS004G034082P05LogH3_exact : hsum (q11EdgeS004G034082P05LogY ^ 2) 3 3 = q11EdgeS004G034082P05LogH3 := by
  have hBridge1 : q11EdgeS004G034082P05LogY = N3.frac (-119398470379) (2079624785173) := rfl
  have hInt2 : (2079624785173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2079624785173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4324839247105846400639929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-119398470379 : Int) * (-119398470379 : Int) * (4324839247105846400639929 : Int) = (14255994728844940403641 : Int) * 2079624785173 * 2079624785173 := rfl
  have hBridge6 : (q11EdgeS004G034082P05LogY * q11EdgeS004G034082P05LogY) = N3.frac (14255994728844940403641) (4324839247105846400639929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P05LogY ^ 2) = (q11EdgeS004G034082P05LogY * q11EdgeS004G034082P05LogY) := pow_two q11EdgeS004G034082P05LogY
  have hBridge8 : (q11EdgeS004G034082P05LogY ^ 2) = N3.frac (14255994728844940403641) (4324839247105846400639929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082P05LogH3 = N3.frac (1856479446704956913289082975591319517890825626737215) (12962034517721795590595537682474140573018951423653413) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082P05LogH4 = N3.frac (47701535670723914870671988) (428159085463478793663352971) := rfl
  have hInt19 : (4324839247105846400639929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (428159085463478793663352971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1851719216817399370085076811782020081859850203379059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14255994728844940403641 : Int) * (47701535670723914870671988 : Int) * (1851719216817399370085076811782020081859850203379059 : Int) = (680032841079649029143737687042776575853631908308 : Int) * 4324839247105846400639929 * 428159085463478793663352971 := rfl
  have hBridge23 : ((q11EdgeS004G034082P05LogY ^ 2) * q11EdgeS004G034082P05LogH4) = N3.frac (680032841079649029143737687042776575853631908308) (1851719216817399370085076811782020081859850203379059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1851719216817399370085076811782020081859850203379059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12962034517721795590595537682474140573018951423653413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1851719216817399370085076811782020081859850203379059 + (680032841079649029143737687042776575853631908308 : Int) * 7) * (12962034517721795590595537682474140573018951423653413 : Int) = (1856479446704956913289082975591319517890825626737215 : Int) * 7 * 1851719216817399370085076811782020081859850203379059 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G034082P05LogY ^ 2) * q11EdgeS004G034082P05LogH4)) = N3.frac (1856479446704956913289082975591319517890825626737215) (12962034517721795590595537682474140573018951423653413) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12962034517721795590595537682474140573018951423653413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12962034517721795590595537682474140573018951423653413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1856479446704956913289082975591319517890825626737215 : Int) * 12962034517721795590595537682474140573018951423653413 = (1856479446704956913289082975591319517890825626737215 : Int) * 12962034517721795590595537682474140573018951423653413 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G034082P05LogY ^ 2) * q11EdgeS004G034082P05LogH4)) = q11EdgeS004G034082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082P05LogY ^ 2) 3 2 q11EdgeS004G034082P05LogH4 q11EdgeS004G034082P05LogH3 q11EdgeS004G034082P05LogH4_exact hBridge32
theorem q11EdgeS004G034082P05LogH2_exact : hsum (q11EdgeS004G034082P05LogY ^ 2) 2 4 = q11EdgeS004G034082P05LogH2 := by
  have hBridge1 : q11EdgeS004G034082P05LogY = N3.frac (-119398470379) (2079624785173) := rfl
  have hInt2 : (2079624785173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2079624785173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4324839247105846400639929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-119398470379 : Int) * (-119398470379 : Int) * (4324839247105846400639929 : Int) = (14255994728844940403641 : Int) * 2079624785173 * 2079624785173 := rfl
  have hBridge6 : (q11EdgeS004G034082P05LogY * q11EdgeS004G034082P05LogY) = N3.frac (14255994728844940403641) (4324839247105846400639929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P05LogY ^ 2) = (q11EdgeS004G034082P05LogY * q11EdgeS004G034082P05LogY) := pow_two q11EdgeS004G034082P05LogY
  have hBridge8 : (q11EdgeS004G034082P05LogY ^ 2) = N3.frac (14255994728844940403641) (4324839247105846400639929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082P05LogH2 = N3.frac (56191045410616097482292327657331861637715523011550969653657187225569985926752) (280293578022919616480952477619615948315179365490793960553100220896751524638385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082P05LogH3 = N3.frac (1856479446704956913289082975591319517890825626737215) (12962034517721795590595537682474140573018951423653413) := rfl
  have hInt19 : (4324839247105846400639929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12962034517721795590595537682474140573018951423653413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56058715604583923296190495523923189663035873098158792110620044179350304927677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14255994728844940403641 : Int) * (1856479446704956913289082975591319517890825626737215 : Int) * (56058715604583923296190495523923189663035873098158792110620044179350304927677 : Int) = (26465961206434837220366426681734394935929982678435508607428609243936199815 : Int) * 4324839247105846400639929 * 12962034517721795590595537682474140573018951423653413 := rfl
  have hBridge23 : ((q11EdgeS004G034082P05LogY ^ 2) * q11EdgeS004G034082P05LogH3) = N3.frac (26465961206434837220366426681734394935929982678435508607428609243936199815) (56058715604583923296190495523923189663035873098158792110620044179350304927677) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56058715604583923296190495523923189663035873098158792110620044179350304927677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (280293578022919616480952477619615948315179365490793960553100220896751524638385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 56058715604583923296190495523923189663035873098158792110620044179350304927677 + (26465961206434837220366426681734394935929982678435508607428609243936199815 : Int) * 5) * (280293578022919616480952477619615948315179365490793960553100220896751524638385 : Int) = (56191045410616097482292327657331861637715523011550969653657187225569985926752 : Int) * 5 * 56058715604583923296190495523923189663035873098158792110620044179350304927677 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G034082P05LogY ^ 2) * q11EdgeS004G034082P05LogH3)) = N3.frac (56191045410616097482292327657331861637715523011550969653657187225569985926752) (280293578022919616480952477619615948315179365490793960553100220896751524638385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (280293578022919616480952477619615948315179365490793960553100220896751524638385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (280293578022919616480952477619615948315179365490793960553100220896751524638385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (56191045410616097482292327657331861637715523011550969653657187225569985926752 : Int) * 280293578022919616480952477619615948315179365490793960553100220896751524638385 = (56191045410616097482292327657331861637715523011550969653657187225569985926752 : Int) * 280293578022919616480952477619615948315179365490793960553100220896751524638385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G034082P05LogY ^ 2) * q11EdgeS004G034082P05LogH3)) = q11EdgeS004G034082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082P05LogY ^ 2) 2 3 q11EdgeS004G034082P05LogH3 q11EdgeS004G034082P05LogH2 q11EdgeS004G034082P05LogH3_exact hBridge32
theorem q11EdgeS004G034082P05LogH1_exact : hsum (q11EdgeS004G034082P05LogY ^ 2) 1 5 = q11EdgeS004G034082P05LogH1 := by
  have hBridge1 : q11EdgeS004G034082P05LogY = N3.frac (-119398470379) (2079624785173) := rfl
  have hInt2 : (2079624785173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2079624785173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4324839247105846400639929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-119398470379 : Int) * (-119398470379 : Int) * (4324839247105846400639929 : Int) = (14255994728844940403641 : Int) * 2079624785173 * 2079624785173 := rfl
  have hBridge6 : (q11EdgeS004G034082P05LogY * q11EdgeS004G034082P05LogY) = N3.frac (14255994728844940403641) (4324839247105846400639929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P05LogY ^ 2) = (q11EdgeS004G034082P05LogY * q11EdgeS004G034082P05LogY) := pow_two q11EdgeS004G034082P05LogY
  have hBridge8 : (q11EdgeS004G034082P05LogY ^ 2) = N3.frac (14255994728844940403641) (4324839247105846400639929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082P05LogH1 = N3.frac (404875948228931192845271232934338487200823641780299745680970620448573802100941598696260920682445795587) (1212224666945247489239224451135722605922767601281534153171486852904086484167085722531816660474317074665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082P05LogH2 = N3.frac (56191045410616097482292327657331861637715523011550969653657187225569985926752) (280293578022919616480952477619615948315179365490793960553100220896751524638385) := rfl
  have hInt19 : (4324839247105846400639929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (280293578022919616480952477619615948315179365490793960553100220896751524638385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1212224666945247489239224451135722605922767601281534153171486852904086484167085722531816660474317074665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14255994728844940403641 : Int) * (56191045410616097482292327657331861637715523011550969653657187225569985926752 : Int) * (1212224666945247489239224451135722605922767601281534153171486852904086484167085722531816660474317074665 : Int) = (801059247182029765529749222430951893234441353121694623808336147211640711913024518988700524340104032 : Int) * 4324839247105846400639929 * 280293578022919616480952477619615948315179365490793960553100220896751524638385 := rfl
  have hBridge23 : ((q11EdgeS004G034082P05LogY ^ 2) * q11EdgeS004G034082P05LogH2) = N3.frac (801059247182029765529749222430951893234441353121694623808336147211640711913024518988700524340104032) (1212224666945247489239224451135722605922767601281534153171486852904086484167085722531816660474317074665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1212224666945247489239224451135722605922767601281534153171486852904086484167085722531816660474317074665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1212224666945247489239224451135722605922767601281534153171486852904086484167085722531816660474317074665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1212224666945247489239224451135722605922767601281534153171486852904086484167085722531816660474317074665 + (801059247182029765529749222430951893234441353121694623808336147211640711913024518988700524340104032 : Int) * 3) * (1212224666945247489239224451135722605922767601281534153171486852904086484167085722531816660474317074665 : Int) = (404875948228931192845271232934338487200823641780299745680970620448573802100941598696260920682445795587 : Int) * 3 * 1212224666945247489239224451135722605922767601281534153171486852904086484167085722531816660474317074665 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G034082P05LogY ^ 2) * q11EdgeS004G034082P05LogH2)) = N3.frac (404875948228931192845271232934338487200823641780299745680970620448573802100941598696260920682445795587) (1212224666945247489239224451135722605922767601281534153171486852904086484167085722531816660474317074665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1212224666945247489239224451135722605922767601281534153171486852904086484167085722531816660474317074665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1212224666945247489239224451135722605922767601281534153171486852904086484167085722531816660474317074665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (404875948228931192845271232934338487200823641780299745680970620448573802100941598696260920682445795587 : Int) * 1212224666945247489239224451135722605922767601281534153171486852904086484167085722531816660474317074665 = (404875948228931192845271232934338487200823641780299745680970620448573802100941598696260920682445795587 : Int) * 1212224666945247489239224451135722605922767601281534153171486852904086484167085722531816660474317074665 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G034082P05LogY ^ 2) * q11EdgeS004G034082P05LogH2)) = q11EdgeS004G034082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082P05LogY ^ 2) 1 4 q11EdgeS004G034082P05LogH2 q11EdgeS004G034082P05LogH1 q11EdgeS004G034082P05LogH2_exact hBridge32
theorem q11EdgeS004G034082P05LogH0_exact : hsum (q11EdgeS004G034082P05LogY ^ 2) 0 6 = q11EdgeS004G034082P05LogH0 := by
  have hBridge1 : q11EdgeS004G034082P05LogY = N3.frac (-119398470379) (2079624785173) := rfl
  have hInt2 : (2079624785173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2079624785173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4324839247105846400639929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-119398470379 : Int) * (-119398470379 : Int) * (4324839247105846400639929 : Int) = (14255994728844940403641 : Int) * 2079624785173 * 2079624785173 := rfl
  have hBridge6 : (q11EdgeS004G034082P05LogY * q11EdgeS004G034082P05LogY) = N3.frac (14255994728844940403641) (4324839247105846400639929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P05LogY ^ 2) = (q11EdgeS004G034082P05LogY * q11EdgeS004G034082P05LogY) := pow_two q11EdgeS004G034082P05LogY
  have hBridge8 : (q11EdgeS004G034082P05LogY ^ 2) = N3.frac (14255994728844940403641) (4324839247105846400639929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082P05LogH0 = N3.frac (5248448725298407299422497264610021465816475888917504361073593547688845894620484367260434816382540758304425953488533090429831052) (5242676815914619559353099240852422777285959785908801862124792387694850488540159948348755081375750798338713035787490707273298785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082P05LogH1 = N3.frac (404875948228931192845271232934338487200823641780299745680970620448573802100941598696260920682445795587) (1212224666945247489239224451135722605922767601281534153171486852904086484167085722531816660474317074665) := rfl
  have hInt19 : (4324839247105846400639929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1212224666945247489239224451135722605922767601281534153171486852904086484167085722531816660474317074665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5242676815914619559353099240852422777285959785908801862124792387694850488540159948348755081375750798338713035787490707273298785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14255994728844940403641 : Int) * (404875948228931192845271232934338487200823641780299745680970620448573802100941598696260920682445795587 : Int) * (5242676815914619559353099240852422777285959785908801862124792387694850488540159948348755081375750798338713035787490707273298785 : Int) = (5771909383787740069398023757598688530516103008702498948801159993995406080324418911679735006789959965712917701042383156532267 : Int) * 4324839247105846400639929 * 1212224666945247489239224451135722605922767601281534153171486852904086484167085722531816660474317074665 := rfl
  have hBridge23 : ((q11EdgeS004G034082P05LogY ^ 2) * q11EdgeS004G034082P05LogH1) = N3.frac (5771909383787740069398023757598688530516103008702498948801159993995406080324418911679735006789959965712917701042383156532267) (5242676815914619559353099240852422777285959785908801862124792387694850488540159948348755081375750798338713035787490707273298785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5242676815914619559353099240852422777285959785908801862124792387694850488540159948348755081375750798338713035787490707273298785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5242676815914619559353099240852422777285959785908801862124792387694850488540159948348755081375750798338713035787490707273298785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5242676815914619559353099240852422777285959785908801862124792387694850488540159948348755081375750798338713035787490707273298785 + (5771909383787740069398023757598688530516103008702498948801159993995406080324418911679735006789959965712917701042383156532267 : Int) * 1) * (5242676815914619559353099240852422777285959785908801862124792387694850488540159948348755081375750798338713035787490707273298785 : Int) = (5248448725298407299422497264610021465816475888917504361073593547688845894620484367260434816382540758304425953488533090429831052 : Int) * 1 * 5242676815914619559353099240852422777285959785908801862124792387694850488540159948348755081375750798338713035787490707273298785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G034082P05LogY ^ 2) * q11EdgeS004G034082P05LogH1)) = N3.frac (5248448725298407299422497264610021465816475888917504361073593547688845894620484367260434816382540758304425953488533090429831052) (5242676815914619559353099240852422777285959785908801862124792387694850488540159948348755081375750798338713035787490707273298785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5242676815914619559353099240852422777285959785908801862124792387694850488540159948348755081375750798338713035787490707273298785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5242676815914619559353099240852422777285959785908801862124792387694850488540159948348755081375750798338713035787490707273298785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5248448725298407299422497264610021465816475888917504361073593547688845894620484367260434816382540758304425953488533090429831052 : Int) * 5242676815914619559353099240852422777285959785908801862124792387694850488540159948348755081375750798338713035787490707273298785 = (5248448725298407299422497264610021465816475888917504361073593547688845894620484367260434816382540758304425953488533090429831052 : Int) * 5242676815914619559353099240852422777285959785908801862124792387694850488540159948348755081375750798338713035787490707273298785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G034082P05LogY ^ 2) * q11EdgeS004G034082P05LogH1)) = q11EdgeS004G034082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082P05LogY ^ 2) 0 5 q11EdgeS004G034082P05LogH1 q11EdgeS004G034082P05LogH0 q11EdgeS004G034082P05LogH1_exact hBridge32
theorem q11EdgeS004G034082P05LogP0_exact : (q11EdgeS004G034082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G034082P05LogP0 := by
  have hBridge1 : q11EdgeS004G034082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G034082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G034082P05LogP1_exact : (q11EdgeS004G034082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G034082P05LogP1 := by
  have hBridge1 : q11EdgeS004G034082P05LogP1 = N3.frac (14255994728844940403641) (4324839247105846400639929) := rfl
  have hBridge2 : q11EdgeS004G034082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G034082P05LogY = N3.frac (-119398470379) (2079624785173) := rfl
  have hInt4 : (2079624785173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2079624785173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4324839247105846400639929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-119398470379 : Int) * (-119398470379 : Int) * (4324839247105846400639929 : Int) = (14255994728844940403641 : Int) * 2079624785173 * 2079624785173 := rfl
  have hBridge8 : (q11EdgeS004G034082P05LogY * q11EdgeS004G034082P05LogY) = N3.frac (14255994728844940403641) (4324839247105846400639929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P05LogY ^ 2) = (q11EdgeS004G034082P05LogY * q11EdgeS004G034082P05LogY) := pow_two q11EdgeS004G034082P05LogY
  have hBridge10 : (q11EdgeS004G034082P05LogY ^ 2) = N3.frac (14255994728844940403641) (4324839247105846400639929) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4324839247105846400639929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4324839247105846400639929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (14255994728844940403641 : Int) * (4324839247105846400639929 : Int) = (14255994728844940403641 : Int) * 1 * 4324839247105846400639929 := rfl
  have hBridge15 : (q11EdgeS004G034082P05LogP0 * (q11EdgeS004G034082P05LogY ^ 2)) = N3.frac (14255994728844940403641) (4324839247105846400639929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4324839247105846400639929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4324839247105846400639929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14255994728844940403641 : Int) * 4324839247105846400639929 = (14255994728844940403641 : Int) * 4324839247105846400639929 := rfl
  have hBridge19 : (q11EdgeS004G034082P05LogP0 * (q11EdgeS004G034082P05LogY ^ 2)) = q11EdgeS004G034082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P05LogY ^ 2) 0 q11EdgeS004G034082P05LogP0 q11EdgeS004G034082P05LogP1 q11EdgeS004G034082P05LogP0_exact hBridge19
theorem q11EdgeS004G034082P05LogP2_exact : (q11EdgeS004G034082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G034082P05LogP2 := by
  have hBridge1 : q11EdgeS004G034082P05LogP2 = N3.frac (203233385708854725864274500295001016006056881) (18704234513307064344293705169515354362220709125041) := rfl
  have hBridge2 : q11EdgeS004G034082P05LogP1 = N3.frac (14255994728844940403641) (4324839247105846400639929) := rfl
  have hBridge3 : q11EdgeS004G034082P05LogY = N3.frac (-119398470379) (2079624785173) := rfl
  have hInt4 : (2079624785173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2079624785173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4324839247105846400639929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-119398470379 : Int) * (-119398470379 : Int) * (4324839247105846400639929 : Int) = (14255994728844940403641 : Int) * 2079624785173 * 2079624785173 := rfl
  have hBridge8 : (q11EdgeS004G034082P05LogY * q11EdgeS004G034082P05LogY) = N3.frac (14255994728844940403641) (4324839247105846400639929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P05LogY ^ 2) = (q11EdgeS004G034082P05LogY * q11EdgeS004G034082P05LogY) := pow_two q11EdgeS004G034082P05LogY
  have hBridge10 : (q11EdgeS004G034082P05LogY ^ 2) = N3.frac (14255994728844940403641) (4324839247105846400639929) := hBridge9.trans hBridge8
  have hInt11 : (4324839247105846400639929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4324839247105846400639929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (18704234513307064344293705169515354362220709125041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14255994728844940403641 : Int) * (14255994728844940403641 : Int) * (18704234513307064344293705169515354362220709125041 : Int) = (203233385708854725864274500295001016006056881 : Int) * 4324839247105846400639929 * 4324839247105846400639929 := rfl
  have hBridge15 : (q11EdgeS004G034082P05LogP1 * (q11EdgeS004G034082P05LogY ^ 2)) = N3.frac (203233385708854725864274500295001016006056881) (18704234513307064344293705169515354362220709125041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18704234513307064344293705169515354362220709125041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (18704234513307064344293705169515354362220709125041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (203233385708854725864274500295001016006056881 : Int) * 18704234513307064344293705169515354362220709125041 = (203233385708854725864274500295001016006056881 : Int) * 18704234513307064344293705169515354362220709125041 := rfl
  have hBridge19 : (q11EdgeS004G034082P05LogP1 * (q11EdgeS004G034082P05LogY ^ 2)) = q11EdgeS004G034082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P05LogY ^ 2) 1 q11EdgeS004G034082P05LogP1 q11EdgeS004G034082P05LogP2 q11EdgeS004G034082P05LogP1_exact hBridge19
theorem q11EdgeS004G034082P05LogP3_exact : (q11EdgeS004G034082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G034082P05LogP3 := by
  have hBridge1 : q11EdgeS004G034082P05LogP3 = N3.frac (2897294075390743613793149272729959427797872243642786170732945503721) (80892807510222111538514423555444718128478893359536496552121275872078362089) := rfl
  have hBridge2 : q11EdgeS004G034082P05LogP2 = N3.frac (203233385708854725864274500295001016006056881) (18704234513307064344293705169515354362220709125041) := rfl
  have hBridge3 : q11EdgeS004G034082P05LogY = N3.frac (-119398470379) (2079624785173) := rfl
  have hInt4 : (2079624785173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2079624785173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4324839247105846400639929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-119398470379 : Int) * (-119398470379 : Int) * (4324839247105846400639929 : Int) = (14255994728844940403641 : Int) * 2079624785173 * 2079624785173 := rfl
  have hBridge8 : (q11EdgeS004G034082P05LogY * q11EdgeS004G034082P05LogY) = N3.frac (14255994728844940403641) (4324839247105846400639929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P05LogY ^ 2) = (q11EdgeS004G034082P05LogY * q11EdgeS004G034082P05LogY) := pow_two q11EdgeS004G034082P05LogY
  have hBridge10 : (q11EdgeS004G034082P05LogY ^ 2) = N3.frac (14255994728844940403641) (4324839247105846400639929) := hBridge9.trans hBridge8
  have hInt11 : (18704234513307064344293705169515354362220709125041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4324839247105846400639929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (80892807510222111538514423555444718128478893359536496552121275872078362089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (203233385708854725864274500295001016006056881 : Int) * (14255994728844940403641 : Int) * (80892807510222111538514423555444718128478893359536496552121275872078362089 : Int) = (2897294075390743613793149272729959427797872243642786170732945503721 : Int) * 18704234513307064344293705169515354362220709125041 * 4324839247105846400639929 := rfl
  have hBridge15 : (q11EdgeS004G034082P05LogP2 * (q11EdgeS004G034082P05LogY ^ 2)) = N3.frac (2897294075390743613793149272729959427797872243642786170732945503721) (80892807510222111538514423555444718128478893359536496552121275872078362089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (80892807510222111538514423555444718128478893359536496552121275872078362089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (80892807510222111538514423555444718128478893359536496552121275872078362089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2897294075390743613793149272729959427797872243642786170732945503721 : Int) * 80892807510222111538514423555444718128478893359536496552121275872078362089 = (2897294075390743613793149272729959427797872243642786170732945503721 : Int) * 80892807510222111538514423555444718128478893359536496552121275872078362089 := rfl
  have hBridge19 : (q11EdgeS004G034082P05LogP2 * (q11EdgeS004G034082P05LogY ^ 2)) = q11EdgeS004G034082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P05LogY ^ 2) 2 q11EdgeS004G034082P05LogP2 q11EdgeS004G034082P05LogP3 q11EdgeS004G034082P05LogP2_exact hBridge19
theorem q11EdgeS004G034082P05LogP4_exact : (q11EdgeS004G034082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G034082P05LogP4 := by
  have hBridge1 : q11EdgeS004G034082P05LogP4 = N3.frac (41303809066684116323762136908388862331921380867906178734504665040274828097618877807448161) (349848388728787154181594358192127736197046926776777533382824488572607931938552878075560363773251681) := rfl
  have hBridge2 : q11EdgeS004G034082P05LogP3 = N3.frac (2897294075390743613793149272729959427797872243642786170732945503721) (80892807510222111538514423555444718128478893359536496552121275872078362089) := rfl
  have hBridge3 : q11EdgeS004G034082P05LogY = N3.frac (-119398470379) (2079624785173) := rfl
  have hInt4 : (2079624785173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2079624785173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4324839247105846400639929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-119398470379 : Int) * (-119398470379 : Int) * (4324839247105846400639929 : Int) = (14255994728844940403641 : Int) * 2079624785173 * 2079624785173 := rfl
  have hBridge8 : (q11EdgeS004G034082P05LogY * q11EdgeS004G034082P05LogY) = N3.frac (14255994728844940403641) (4324839247105846400639929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P05LogY ^ 2) = (q11EdgeS004G034082P05LogY * q11EdgeS004G034082P05LogY) := pow_two q11EdgeS004G034082P05LogY
  have hBridge10 : (q11EdgeS004G034082P05LogY ^ 2) = N3.frac (14255994728844940403641) (4324839247105846400639929) := hBridge9.trans hBridge8
  have hInt11 : (80892807510222111538514423555444718128478893359536496552121275872078362089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4324839247105846400639929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (349848388728787154181594358192127736197046926776777533382824488572607931938552878075560363773251681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2897294075390743613793149272729959427797872243642786170732945503721 : Int) * (14255994728844940403641 : Int) * (349848388728787154181594358192127736197046926776777533382824488572607931938552878075560363773251681 : Int) = (41303809066684116323762136908388862331921380867906178734504665040274828097618877807448161 : Int) * 80892807510222111538514423555444718128478893359536496552121275872078362089 * 4324839247105846400639929 := rfl
  have hBridge15 : (q11EdgeS004G034082P05LogP3 * (q11EdgeS004G034082P05LogY ^ 2)) = N3.frac (41303809066684116323762136908388862331921380867906178734504665040274828097618877807448161) (349848388728787154181594358192127736197046926776777533382824488572607931938552878075560363773251681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (349848388728787154181594358192127736197046926776777533382824488572607931938552878075560363773251681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (349848388728787154181594358192127736197046926776777533382824488572607931938552878075560363773251681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41303809066684116323762136908388862331921380867906178734504665040274828097618877807448161 : Int) * 349848388728787154181594358192127736197046926776777533382824488572607931938552878075560363773251681 = (41303809066684116323762136908388862331921380867906178734504665040274828097618877807448161 : Int) * 349848388728787154181594358192127736197046926776777533382824488572607931938552878075560363773251681 := rfl
  have hBridge19 : (q11EdgeS004G034082P05LogP3 * (q11EdgeS004G034082P05LogY ^ 2)) = q11EdgeS004G034082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P05LogY ^ 2) 3 q11EdgeS004G034082P05LogP3 q11EdgeS004G034082P05LogP4 q11EdgeS004G034082P05LogP3_exact hBridge19
theorem q11EdgeS004G034082P05LogP5_exact : (q11EdgeS004G034082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G034082P05LogP5 := by
  have hBridge1 : q11EdgeS004G034082P05LogP5 = N3.frac (588826884335866619857606637624048817376835780941072980507330958068014119284088306150631165114901914231523154201) (1513038042111001315830620271530280743805471799685079902489117572206306057298747459840910557395599075999628581756851574970649) := rfl
  have hBridge2 : q11EdgeS004G034082P05LogP4 = N3.frac (41303809066684116323762136908388862331921380867906178734504665040274828097618877807448161) (349848388728787154181594358192127736197046926776777533382824488572607931938552878075560363773251681) := rfl
  have hBridge3 : q11EdgeS004G034082P05LogY = N3.frac (-119398470379) (2079624785173) := rfl
  have hInt4 : (2079624785173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2079624785173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4324839247105846400639929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-119398470379 : Int) * (-119398470379 : Int) * (4324839247105846400639929 : Int) = (14255994728844940403641 : Int) * 2079624785173 * 2079624785173 := rfl
  have hBridge8 : (q11EdgeS004G034082P05LogY * q11EdgeS004G034082P05LogY) = N3.frac (14255994728844940403641) (4324839247105846400639929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P05LogY ^ 2) = (q11EdgeS004G034082P05LogY * q11EdgeS004G034082P05LogY) := pow_two q11EdgeS004G034082P05LogY
  have hBridge10 : (q11EdgeS004G034082P05LogY ^ 2) = N3.frac (14255994728844940403641) (4324839247105846400639929) := hBridge9.trans hBridge8
  have hInt11 : (349848388728787154181594358192127736197046926776777533382824488572607931938552878075560363773251681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4324839247105846400639929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1513038042111001315830620271530280743805471799685079902489117572206306057298747459840910557395599075999628581756851574970649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41303809066684116323762136908388862331921380867906178734504665040274828097618877807448161 : Int) * (14255994728844940403641 : Int) * (1513038042111001315830620271530280743805471799685079902489117572206306057298747459840910557395599075999628581756851574970649 : Int) = (588826884335866619857606637624048817376835780941072980507330958068014119284088306150631165114901914231523154201 : Int) * 349848388728787154181594358192127736197046926776777533382824488572607931938552878075560363773251681 * 4324839247105846400639929 := rfl
  have hBridge15 : (q11EdgeS004G034082P05LogP4 * (q11EdgeS004G034082P05LogY ^ 2)) = N3.frac (588826884335866619857606637624048817376835780941072980507330958068014119284088306150631165114901914231523154201) (1513038042111001315830620271530280743805471799685079902489117572206306057298747459840910557395599075999628581756851574970649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1513038042111001315830620271530280743805471799685079902489117572206306057298747459840910557395599075999628581756851574970649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1513038042111001315830620271530280743805471799685079902489117572206306057298747459840910557395599075999628581756851574970649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (588826884335866619857606637624048817376835780941072980507330958068014119284088306150631165114901914231523154201 : Int) * 1513038042111001315830620271530280743805471799685079902489117572206306057298747459840910557395599075999628581756851574970649 = (588826884335866619857606637624048817376835780941072980507330958068014119284088306150631165114901914231523154201 : Int) * 1513038042111001315830620271530280743805471799685079902489117572206306057298747459840910557395599075999628581756851574970649 := rfl
  have hBridge19 : (q11EdgeS004G034082P05LogP4 * (q11EdgeS004G034082P05LogY ^ 2)) = q11EdgeS004G034082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P05LogY ^ 2) 4 q11EdgeS004G034082P05LogP4 q11EdgeS004G034082P05LogP5 q11EdgeS004G034082P05LogP4_exact hBridge19
theorem q11EdgeS004G034082P05LogP6_exact : (q11EdgeS004G034082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G034082P05LogP6 := by
  have hBridge1 : q11EdgeS004G034082P05LogP6 = N3.frac (8394312959294303939326639898662270844877070307380771608327478562554301494613089122249032559098141483120801599254293788564830424845841) (6543646306885846851961643765593940036284932280090988319016747271366686448614189890589201726915568107410981037926475310408260401501356573832992443921) := rfl
  have hBridge2 : q11EdgeS004G034082P05LogP5 = N3.frac (588826884335866619857606637624048817376835780941072980507330958068014119284088306150631165114901914231523154201) (1513038042111001315830620271530280743805471799685079902489117572206306057298747459840910557395599075999628581756851574970649) := rfl
  have hBridge3 : q11EdgeS004G034082P05LogY = N3.frac (-119398470379) (2079624785173) := rfl
  have hInt4 : (2079624785173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2079624785173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4324839247105846400639929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-119398470379 : Int) * (-119398470379 : Int) * (4324839247105846400639929 : Int) = (14255994728844940403641 : Int) * 2079624785173 * 2079624785173 := rfl
  have hBridge8 : (q11EdgeS004G034082P05LogY * q11EdgeS004G034082P05LogY) = N3.frac (14255994728844940403641) (4324839247105846400639929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P05LogY ^ 2) = (q11EdgeS004G034082P05LogY * q11EdgeS004G034082P05LogY) := pow_two q11EdgeS004G034082P05LogY
  have hBridge10 : (q11EdgeS004G034082P05LogY ^ 2) = N3.frac (14255994728844940403641) (4324839247105846400639929) := hBridge9.trans hBridge8
  have hInt11 : (1513038042111001315830620271530280743805471799685079902489117572206306057298747459840910557395599075999628581756851574970649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4324839247105846400639929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6543646306885846851961643765593940036284932280090988319016747271366686448614189890589201726915568107410981037926475310408260401501356573832992443921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (588826884335866619857606637624048817376835780941072980507330958068014119284088306150631165114901914231523154201 : Int) * (14255994728844940403641 : Int) * (6543646306885846851961643765593940036284932280090988319016747271366686448614189890589201726915568107410981037926475310408260401501356573832992443921 : Int) = (8394312959294303939326639898662270844877070307380771608327478562554301494613089122249032559098141483120801599254293788564830424845841 : Int) * 1513038042111001315830620271530280743805471799685079902489117572206306057298747459840910557395599075999628581756851574970649 * 4324839247105846400639929 := rfl
  have hBridge15 : (q11EdgeS004G034082P05LogP5 * (q11EdgeS004G034082P05LogY ^ 2)) = N3.frac (8394312959294303939326639898662270844877070307380771608327478562554301494613089122249032559098141483120801599254293788564830424845841) (6543646306885846851961643765593940036284932280090988319016747271366686448614189890589201726915568107410981037926475310408260401501356573832992443921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6543646306885846851961643765593940036284932280090988319016747271366686448614189890589201726915568107410981037926475310408260401501356573832992443921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6543646306885846851961643765593940036284932280090988319016747271366686448614189890589201726915568107410981037926475310408260401501356573832992443921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8394312959294303939326639898662270844877070307380771608327478562554301494613089122249032559098141483120801599254293788564830424845841 : Int) * 6543646306885846851961643765593940036284932280090988319016747271366686448614189890589201726915568107410981037926475310408260401501356573832992443921 = (8394312959294303939326639898662270844877070307380771608327478562554301494613089122249032559098141483120801599254293788564830424845841 : Int) * 6543646306885846851961643765593940036284932280090988319016747271366686448614189890589201726915568107410981037926475310408260401501356573832992443921 := rfl
  have hBridge19 : (q11EdgeS004G034082P05LogP5 * (q11EdgeS004G034082P05LogY ^ 2)) = q11EdgeS004G034082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P05LogY ^ 2) 5 q11EdgeS004G034082P05LogP5 q11EdgeS004G034082P05LogP6 q11EdgeS004G034082P05LogP5_exact hBridge19
def q11EdgeS004G034082P05LogPositive : QI := ⟨((635730835717 : Rat) / 1099511627776), ((635730835719 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G034082P05LogPositive_exact : logPos q11EdgeS004G034082P05LogArgument q11EdgeS004G034082P05LogK = q11EdgeS004G034082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G034082P05LogArgument q11EdgeS004G034082P05LogK q11EdgeS004G034082P05LogDown q11EdgeS004G034082P05LogUp q11EdgeS004G034082P05LogY q11EdgeS004G034082P05LogH0 q11EdgeS004G034082P05LogP6 q11EdgeS004G034082P05LogPositive
    q11EdgeS004G034082P05LogDown_exact q11EdgeS004G034082P05LogUp_exact q11EdgeS004G034082P05LogY_exact q11EdgeS004G034082P05LogH0_exact q11EdgeS004G034082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082P05LogDown = N3.frac (980113157397) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G034082P05LogUp = N3.frac (490056578699) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G034082P05LogY = N3.frac (-119398470379) (2079624785173) := rfl
  have hBridge7 : q11EdgeS004G034082P05LogH0 = N3.frac (5248448725298407299422497264610021465816475888917504361073593547688845894620484367260434816382540758304425953488533090429831052) (5242676815914619559353099240852422777285959785908801862124792387694850488540159948348755081375750798338713035787490707273298785) := rfl
  have hBridge8 : q11EdgeS004G034082P05LogP6 = N3.frac (8394312959294303939326639898662270844877070307380771608327478562554301494613089122249032559098141483120801599254293788564830424845841) (6543646306885846851961643765593940036284932280090988319016747271366686448614189890589201726915568107410981037926475310408260401501356573832992443921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (980113157397 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 980113157396 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G034082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2079624785173 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2079624785172 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-119398470379 : Int) * 1 < (0 : Int) * 2079624785173 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 119398470378 rfl
  have hBridge16 : q11EdgeS004G034082P05LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G034082P05LogY) = N3.frac (119398470379) (2079624785173) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-119398470379) (2079624785173))
  have hInt18 : (2079624785173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5242676815914619559353099240852422777285959785908801862124792387694850488540159948348755081375750798338713035787490707273298785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10902800647027908368629712931609469103609886143759709145091093734577129175908684230967838562188037887286729342338855022993967814354666914805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-119398470379 : Int) * (5248448725298407299422497264610021465816475888917504361073593547688845894620484367260434816382540758304425953488533090429831052 : Int) * (10902800647027908368629712931609469103609886143759709145091093734577129175908684230967838562188037887286729342338855022993967814354666914805 : Int) = (-626656749663242191875974423454748172972842657473084338830248779842812190457539658170977583802511096663171200472199449913847511240196408708 : Int) * 2079624785173 * 5242676815914619559353099240852422777285959785908801862124792387694850488540159948348755081375750798338713035787490707273298785 := rfl
  have hBridge22 : (q11EdgeS004G034082P05LogY * q11EdgeS004G034082P05LogH0) = N3.frac (-626656749663242191875974423454748172972842657473084338830248779842812190457539658170977583802511096663171200472199449913847511240196408708) (10902800647027908368629712931609469103609886143759709145091093734577129175908684230967838562188037887286729342338855022993967814354666914805) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (10902800647027908368629712931609469103609886143759709145091093734577129175908684230967838562188037887286729342338855022993967814354666914805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10902800647027908368629712931609469103609886143759709145091093734577129175908684230967838562188037887286729342338855022993967814354666914805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-626656749663242191875974423454748172972842657473084338830248779842812190457539658170977583802511096663171200472199449913847511240196408708 : Int) * (10902800647027908368629712931609469103609886143759709145091093734577129175908684230967838562188037887286729342338855022993967814354666914805 : Int) = (-1253313499326484383751948846909496345945685314946168677660497559685624380915079316341955167605022193326342400944398899827695022480392817416 : Int) * 1 * 10902800647027908368629712931609469103609886143759709145091093734577129175908684230967838562188037887286729342338855022993967814354666914805 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G034082P05LogY * q11EdgeS004G034082P05LogH0)) = N3.frac (-1253313499326484383751948846909496345945685314946168677660497559685624380915079316341955167605022193326342400944398899827695022480392817416) (10902800647027908368629712931609469103609886143759709145091093734577129175908684230967838562188037887286729342338855022993967814354666914805) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2079624785173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6543646306885846851961643765593940036284932280090988319016747271366686448614189890589201726915568107410981037926475310408260401501356573832992443921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13608329045205574090144911749659252316709696118001074647828455434805179239808134954775997015730348937283811630219022782776867028396901391525508224368941874783333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (119398470379 : Int) * (8394312959294303939326639898662270844877070307380771608327478562554301494613089122249032559098141483120801599254293788564830424845841 : Int) * (13608329045205574090144911749659252316709696118001074647828455434805179239808134954775997015730348937283811630219022782776867028396901391525508224368941874783333 : Int) = (1002268127222356781643114827146026707196930182992103483951052638882897265583596349628538223868886012826350158227299625402521594402114132279843739 : Int) * 2079624785173 * 6543646306885846851961643765593940036284932280090988319016747271366686448614189890589201726915568107410981037926475310408260401501356573832992443921 := rfl
  have hBridge32 : ((-q11EdgeS004G034082P05LogY) * q11EdgeS004G034082P05LogP6) = N3.frac (1002268127222356781643114827146026707196930182992103483951052638882897265583596349628538223868886012826350158227299625402521594402114132279843739) (13608329045205574090144911749659252316709696118001074647828455434805179239808134954775997015730348937283811630219022782776867028396901391525508224368941874783333) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2079624785173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2079624785173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4324839247105846400639929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-119398470379 : Int) * (-119398470379 : Int) * (4324839247105846400639929 : Int) = (14255994728844940403641 : Int) * 2079624785173 * 2079624785173 := rfl
  have hBridge37 : (q11EdgeS004G034082P05LogY * q11EdgeS004G034082P05LogY) = N3.frac (14255994728844940403641) (4324839247105846400639929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G034082P05LogY ^ 2) = (q11EdgeS004G034082P05LogY * q11EdgeS004G034082P05LogY) := pow_two q11EdgeS004G034082P05LogY
  have hBridge39 : (q11EdgeS004G034082P05LogY ^ 2) = N3.frac (14255994728844940403641) (4324839247105846400639929) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4324839247105846400639929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4324839247105846400639929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4324839247105846400639929 - (14255994728844940403641 : Int) * 1) * (4324839247105846400639929 : Int) = (4310583252377001460236288 : Int) * 1 * 4324839247105846400639929 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G034082P05LogY ^ 2)) = N3.frac (4310583252377001460236288) (4324839247105846400639929) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (13608329045205574090144911749659252316709696118001074647828455434805179239808134954775997015730348937283811630219022782776867028396901391525508224368941874783333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4324839247105846400639929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (13563471824843762526695685375921543812362671158437928754806885910719103796052020394126521251739821103098343128764081520338143555216131371969656824667652568907776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4310583252377001460236288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1002268127222356781643114827146026707196930182992103483951052638882897265583596349628538223868886012826350158227299625402521594402114132279843739 : Int) * 4324839247105846400639929 * (13563471824843762526695685375921543812362671158437928754806885910719103796052020394126521251739821103098343128764081520338143555216131371969656824667652568907776 : Int) = (1002268127222356781643114827146026707196930182992103483951052638882897265583596349628538223868886012826350158227299625402521594402114132279843739 : Int) * 13608329045205574090144911749659252316709696118001074647828455434805179239808134954775997015730348937283811630219022782776867028396901391525508224368941874783333 * (4310583252377001460236288 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G034082P05LogY) * q11EdgeS004G034082P05LogP6) / ((1 : Rat) - (q11EdgeS004G034082P05LogY ^ 2))) = N3.frac (1002268127222356781643114827146026707196930182992103483951052638882897265583596349628538223868886012826350158227299625402521594402114132279843739) (13563471824843762526695685375921543812362671158437928754806885910719103796052020394126521251739821103098343128764081520338143555216131371969656824667652568907776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (13563471824843762526695685375921543812362671158437928754806885910719103796052020394126521251739821103098343128764081520338143555216131371969656824667652568907776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (6781735912421881263347842687960771906181335579218964377403442955359551898026010197063260625869910551549171564382040760169071777608065685984828412333826284453888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1002268127222356781643114827146026707196930182992103483951052638882897265583596349628538223868886012826350158227299625402521594402114132279843739 : Int) * (6781735912421881263347842687960771906181335579218964377403442955359551898026010197063260625869910551549171564382040760169071777608065685984828412333826284453888 : Int) = (1002268127222356781643114827146026707196930182992103483951052638882897265583596349628538223868886012826350158227299625402521594402114132279843739 : Int) * 1 * 13563471824843762526695685375921543812362671158437928754806885910719103796052020394126521251739821103098343128764081520338143555216131371969656824667652568907776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G034082P05LogY) * q11EdgeS004G034082P05LogP6) / ((1 : Rat) - (q11EdgeS004G034082P05LogY ^ 2)))) = N3.frac (1002268127222356781643114827146026707196930182992103483951052638882897265583596349628538223868886012826350158227299625402521594402114132279843739) (6781735912421881263347842687960771906181335579218964377403442955359551898026010197063260625869910551549171564382040760169071777608065685984828412333826284453888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G034082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G034082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G034082P05LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G034082P05LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((490056578699 : Int) * 1099511627776 - (980113157397 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G034082P05LogUp - q11EdgeS004G034082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (980113157397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (980113157397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (980113157397 : Int) = (1 : Int) * 1099511627776 * (980113157397 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G034082P05LogUp - q11EdgeS004G034082P05LogDown) / q11EdgeS004G034082P05LogDown) = N3.frac (1) (980113157397) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (10902800647027908368629712931609469103609886143759709145091093734577129175908684230967838562188037887286729342338855022993967814354666914805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (6781735912421881263347842687960771906181335579218964377403442955359551898026010197063260625869910551549171564382040760169071777608065685984828412333826284453888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (237360756934765844217174494078627016716346745272663753209120503437584316430910356897214121905446869304221004753371426605917512216282299009468994431683919955886080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1253313499326484383751948846909496345945685314946168677660497559685624380915079316341955167605022193326342400944398899827695022480392817416 : Int) * 6781735912421881263347842687960771906181335579218964377403442955359551898026010197063260625869910551549171564382040760169071777608065685984828412333826284453888 - (1002268127222356781643114827146026707196930182992103483951052638882897265583596349628538223868886012826350158227299625402521594402114132279843739 : Int) * 10902800647027908368629712931609469103609886143759709145091093734577129175908684230967838562188037887286729342338855022993967814354666914805) * (237360756934765844217174494078627016716346745272663753209120503437584316430910356897214121905446869304221004753371426605917512216282299009468994431683919955886080 : Int) = (-27285415051387701160296716375009217326124234553833941289103913952662342884672515018953889882475483648243308627110871682039004657302695534148889083303682751104561 : Int) * 10902800647027908368629712931609469103609886143759709145091093734577129175908684230967838562188037887286729342338855022993967814354666914805 * 6781735912421881263347842687960771906181335579218964377403442955359551898026010197063260625869910551549171564382040760169071777608065685984828412333826284453888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G034082P05LogY * q11EdgeS004G034082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS004G034082P05LogY) * q11EdgeS004G034082P05LogP6) / ((1 : Rat) - (q11EdgeS004G034082P05LogY ^ 2))))) = N3.frac (-27285415051387701160296716375009217326124234553833941289103913952662342884672515018953889882475483648243308627110871682039004657302695534148889083303682751104561) (237360756934765844217174494078627016716346745272663753209120503437584316430910356897214121905446869304221004753371426605917512216282299009468994431683919955886080) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G034082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (237360756934765844217174494078627016716346745272663753209120503437584316430910356897214121905446869304221004753371426605917512216282299009468994431683919955886080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (22636485761143288060872506530630780860552477385774970360672045081861907618609462442132389250321089678213215327584402714339972707393865490862750476044075008000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-27285415051387701160296716375009217326124234553833941289103913952662342884672515018953889882475483648243308627110871682039004657302695534148889083303682751104561 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 237360756934765844217174494078627016716346745272663753209120503437584316430910356897214121905446869304221004753371426605917512216282299009468994431683919955886080) * (22636485761143288060872506530630780860552477385774970360672045081861907618609462442132389250321089678213215327584402714339972707393865490862750476044075008000000000000000000000 : Int) = (13088276328422520657009876335920981389518891433321159357030534802223304659408342924888245150400324059052796150652038400002182149201022873812332825539680263288564909104966359711 : Int) * 237360756934765844217174494078627016716346745272663753209120503437584316430910356897214121905446869304221004753371426605917512216282299009468994431683919955886080 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G034082P05LogY * q11EdgeS004G034082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS004G034082P05LogY) * q11EdgeS004G034082P05LogP6) / ((1 : Rat) - (q11EdgeS004G034082P05LogY ^ 2))))) + ((q11EdgeS004G034082P05LogK : Rat) * L2.lo)) = N3.frac (13088276328422520657009876335920981389518891433321159357030534802223304659408342924888245150400324059052796150652038400002182149201022873812332825539680263288564909104966359711) (22636485761143288060872506530630780860552477385774970360672045081861907618609462442132389250321089678213215327584402714339972707393865490862750476044075008000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (10902800647027908368629712931609469103609886143759709145091093734577129175908684230967838562188037887286729342338855022993967814354666914805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (6781735912421881263347842687960771906181335579218964377403442955359551898026010197063260625869910551549171564382040760169071777608065685984828412333826284453888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (237360756934765844217174494078627016716346745272663753209120503437584316430910356897214121905446869304221004753371426605917512216282299009468994431683919955886080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1253313499326484383751948846909496345945685314946168677660497559685624380915079316341955167605022193326342400944398899827695022480392817416 : Int) * 6781735912421881263347842687960771906181335579218964377403442955359551898026010197063260625869910551549171564382040760169071777608065685984828412333826284453888 + (1002268127222356781643114827146026707196930182992103483951052638882897265583596349628538223868886012826350158227299625402521594402114132279843739 : Int) * 10902800647027908368629712931609469103609886143759709145091093734577129175908684230967838562188037887286729342338855022993967814354666914805) * (237360756934765844217174494078627016716346745272663753209120503437584316430910356897214121905446869304221004753371426605917512216282299009468994431683919955886080 : Int) = (-27285415051387631001527810810034502308086334331964437503991104505418466310987793216145299030731009650567637805089973837527928746328917357637280935314423162042831 : Int) * 10902800647027908368629712931609469103609886143759709145091093734577129175908684230967838562188037887286729342338855022993967814354666914805 * 6781735912421881263347842687960771906181335579218964377403442955359551898026010197063260625869910551549171564382040760169071777608065685984828412333826284453888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G034082P05LogY * q11EdgeS004G034082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS004G034082P05LogY) * q11EdgeS004G034082P05LogP6) / ((1 : Rat) - (q11EdgeS004G034082P05LogY ^ 2))))) = N3.frac (-27285415051387631001527810810034502308086334331964437503991104505418466310987793216145299030731009650567637805089973837527928746328917357637280935314423162042831) (237360756934765844217174494078627016716346745272663753209120503437584316430910356897214121905446869304221004753371426605917512216282299009468994431683919955886080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (237360756934765844217174494078627016716346745272663753209120503437584316430910356897214121905446869304221004753371426605917512216282299009468994431683919955886080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (980113157397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2397583403381473173910853475541687037538856012855189426354752559975599155867781382800142645509564336406272775286580066726439517336184838479484792239231514705920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-27285415051387631001527810810034502308086334331964437503991104505418466310987793216145299030731009650567637805089973837527928746328917357637280935314423162042831 : Int) * 980113157397 + (1 : Int) * 237360756934765844217174494078627016716346745272663753209120503437584316430910356897214121905446869304221004753371426605917512216282299009468994431683919955886080) * (2397583403381473173910853475541687037538856012855189426354752559975599155867781382800142645509564336406272775286580066726439517336184838479484792239231514705920 : Int) = (-275610253041873273847341241414103711035657591081439520648086604973266128060808217529633287047945953836890586350435162363512771452296140749404214569857036844709 : Int) * 237360756934765844217174494078627016716346745272663753209120503437584316430910356897214121905446869304221004753371426605917512216282299009468994431683919955886080 * 980113157397 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G034082P05LogY * q11EdgeS004G034082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS004G034082P05LogY) * q11EdgeS004G034082P05LogP6) / ((1 : Rat) - (q11EdgeS004G034082P05LogY ^ 2))))) + ((q11EdgeS004G034082P05LogUp - q11EdgeS004G034082P05LogDown) / q11EdgeS004G034082P05LogDown)) = N3.frac (-275610253041873273847341241414103711035657591081439520648086604973266128060808217529633287047945953836890586350435162363512771452296140749404214569857036844709) (2397583403381473173910853475541687037538856012855189426354752559975599155867781382800142645509564336406272775286580066726439517336184838479484792239231514705920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G034082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2397583403381473173910853475541687037538856012855189426354752559975599155867781382800142645509564336406272775286580066726439517336184838479484792239231514705920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (228651371324679677382550571016472533944974519048232023845172172544059672915247095375074638892132218971850659874589926407474471791857227180431822990344192000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-275610253041873273847341241414103711035657591081439520648086604973266128060808217529633287047945953836890586350435162363512771452296140749404214569857036844709 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 2397583403381473173910853475541687037538856012855189426354752559975599155867781382800142645509564336406272775286580066726439517336184838479484792239231514705920) * (228651371324679677382550571016472533944974519048232023845172172544059672915247095375074638892132218971850659874589926407474471791857227180431822990344192000000000000000000000 : Int) = (132204811398440637736941997566699505423317455105552033415935195974236978690117776172362379834552193247421151426088309673889567424393535032050967362755550153393737114538497131 : Int) * 2397583403381473173910853475541687037538856012855189426354752559975599155867781382800142645509564336406272775286580066726439517336184838479484792239231514705920 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G034082P05LogY * q11EdgeS004G034082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS004G034082P05LogY) * q11EdgeS004G034082P05LogP6) / ((1 : Rat) - (q11EdgeS004G034082P05LogY ^ 2))))) + ((q11EdgeS004G034082P05LogUp - q11EdgeS004G034082P05LogDown) / q11EdgeS004G034082P05LogDown)) + ((q11EdgeS004G034082P05LogK : Rat) * L2.hi)) = N3.frac (132204811398440637736941997566699505423317455105552033415935195974236978690117776172362379834552193247421151426088309673889567424393535032050967362755550153393737114538497131) (228651371324679677382550571016472533944974519048232023845172172544059672915247095375074638892132218971850659874589926407474471791857227180431822990344192000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (22636485761143288060872506530630780860552477385774970360672045081861907618609462442132389250321089678213215327584402714339972707393865490862750476044075008000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (635730835717 : Int) * 22636485761143288060872506530630780860552477385774970360672045081861907618609462442132389250321089678213215327584402714339972707393865490862750476044075008000000000000000000000 ≤ (13088276328422520657009876335920981389518891433321159357030534802223304659408342924888245150400324059052796150652038400002182149201022873812332825539680263288564909104966359711 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18341097562167170110494252058003738560504375341192740476793721141589542637739758544224792486445456808823404517223827489593544244344720272271879004916797281035045411562754932736 rfl
  have hInt115 : (13088276328422520657009876335920981389518891433321159357030534802223304659408342924888245150400324059052796150652038400002182149201022873812332825539680263288564909104966359711 : Int) * 1099511627776 < ((635730835717 : Int)+1) * 22636485761143288060872506530630780860552477385774970360672045081861907618609462442132389250321089678213215327584402714339972707393865490862750476044075008000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4295388198976117950378254472627042300048102044582229883878323940272364980869703897907596763875632869389810810360575224746428463049145218590871471127277726964954588437245067263 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G034082P05LogY * q11EdgeS004G034082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS004G034082P05LogY) * q11EdgeS004G034082P05LogP6) / ((1 : Rat) - (q11EdgeS004G034082P05LogY ^ 2))))) + ((q11EdgeS004G034082P05LogK : Rat) * L2.lo))) = N3.frac (635730835717) 1099511627776 := root129_rdn_cert (635730835717 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (228651371324679677382550571016472533944974519048232023845172172544059672915247095375074638892132218971850659874589926407474471791857227180431822990344192000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((635730835719 : Int)-1) * 228651371324679677382550571016472533944974519048232023845172172544059672915247095375074638892132218971850659874589926407474471791857227180431822990344192000000000000000000000 < (132204811398440637736941997566699505423317455105552033415935195974236978690117776172362379834552193247421151426088309673889567424393535032050967362755550153393737114538497131 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 213192485193131330358611590614140588351663686759843891930112560271855037159134145711398343574550999547718134294822650071427529947131851045045801308904529450048335522515910655 rfl
  have hInt119 : (132204811398440637736941997566699505423317455105552033415935195974236978690117776172362379834552193247421151426088309673889567424393535032050967362755550153393737114538497131 : Int) * 1099511627776 ≤ (635730835719 : Int) * 228651371324679677382550571016472533944974519048232023845172172544059672915247095375074638892132218971850659874589926407474471791857227180431822990344192000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15458886131548347023938980402331945593310832288388131915059612272204635756112949663676295317581219424132525579767276336046941844725376135386021681439662549951664477484089344 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G034082P05LogY * q11EdgeS004G034082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS004G034082P05LogY) * q11EdgeS004G034082P05LogP6) / ((1 : Rat) - (q11EdgeS004G034082P05LogY ^ 2))))) + ((q11EdgeS004G034082P05LogUp - q11EdgeS004G034082P05LogDown) / q11EdgeS004G034082P05LogDown)) + ((q11EdgeS004G034082P05LogK : Rat) * L2.hi))) = N3.frac (635730835719) 1099511627776 := root129_rup_cert (635730835719 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G034082P05LogPositive.lo = N3.frac (635730835717) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G034082P05LogPositive.hi = N3.frac (635730835719) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (635730835717 : Int) * 1099511627776 = (635730835717 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G034082P05LogY * q11EdgeS004G034082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS004G034082P05LogY) * q11EdgeS004G034082P05LogP6) / ((1 : Rat) - (q11EdgeS004G034082P05LogY ^ 2))))) + ((q11EdgeS004G034082P05LogK : Rat) * L2.lo))) = q11EdgeS004G034082P05LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (635730835719 : Int) * 1099511627776 = (635730835719 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G034082P05LogY * q11EdgeS004G034082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS004G034082P05LogY) * q11EdgeS004G034082P05LogP6) / ((1 : Rat) - (q11EdgeS004G034082P05LogY ^ 2))))) + ((q11EdgeS004G034082P05LogUp - q11EdgeS004G034082P05LogDown) / q11EdgeS004G034082P05LogDown)) + ((q11EdgeS004G034082P05LogK : Rat) * L2.hi))) = q11EdgeS004G034082P05LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G034082P05LogValue : QI := ⟨((635730835717 : Rat) / 1099511627776), ((635730835719 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G034082P05LogValue_exact : logI q11EdgeS004G034082P05LogArgument = q11EdgeS004G034082P05LogValue := by
  refine q11LogI082_exact q11EdgeS004G034082P05LogArgument q11EdgeS004G034082P05LogK q11EdgeS004G034082P05LogPositive q11EdgeS004G034082P05LogValue q11EdgeS004G034082P05LogK_exact q11EdgeS004G034082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082P05LogArgument = N3.frac (31545494561330600134976006447096704723849) (17694200823821073154304890203372006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (17694200823821073154304890203372006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17694200823821073154304890203372006249999 rfl
  have hInt7 : (0 : Int) * 17694200823821073154304890203372006250000 < (31545494561330600134976006447096704723849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31545494561330600134976006447096704723848 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G034082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G034082P05LogPositive.lo = N3.frac (635730835717) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G034082P05LogPositive.hi = N3.frac (635730835719) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G034082P05LogValue.lo = N3.frac (635730835717) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G034082P05LogValue.hi = N3.frac (635730835719) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (635730835717 : Int) * 1099511627776 = (635730835717 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G034082P05LogPositive.lo = q11EdgeS004G034082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (635730835719 : Int) * 1099511627776 = (635730835719 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G034082P05LogPositive.hi = q11EdgeS004G034082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G034082P05AtanMagnitude : Rat := ((6278334568119109103 : Rat) / 6925760355000000000)
def q11EdgeS004G034082P05AtanReduced : Rat := ((6278334568119109103 : Rat) / 6925760355000000000)
def q11EdgeS004G034082P05AtanRatio : Rat := ((4336057207476436412 : Rat) / 46538045124357327309)
def q11EdgeS004G034082P05AtanDown : Rat := ((102444039185 : Rat) / 1099511627776)
def q11EdgeS004G034082P05AtanUp : Rat := ((51222019593 : Rat) / 549755813888)
def q11EdgeS004G034082P05AtanIndex : Nat := 3
theorem q11EdgeS004G034082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G034082P05AtanArgument = q11EdgeS004G034082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS004G034082P05AtanArgument = N3.frac (6278334568119109103) (6925760355000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (6925760355000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6925760354999999999 rfl
  have hInt5 : (0 : Int) * 6925760355000000000 ≤ (6278334568119109103 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6278334568119109103 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G034082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G034082P05AtanMagnitude = N3.frac (6278334568119109103) (6925760355000000000) := rfl
  have hInt8 : (6925760355000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6925760355000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6278334568119109103 : Int) * 6925760355000000000 = (6278334568119109103 : Int) * 6925760355000000000 := rfl
  have hBridge11 : q11EdgeS004G034082P05AtanArgument = q11EdgeS004G034082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G034082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS004G034082P05AtanMagnitude = q11EdgeS004G034082P05AtanReduced := by
  have hBridge1 : q11EdgeS004G034082P05AtanMagnitude = N3.frac (6278334568119109103) (6925760355000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (6925760355000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6925760354999999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (6278334568119109103 : Int) * 1 ≤ (1 : Int) * 6925760355000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 647425786880890897 rfl
  have hBridge6 : q11EdgeS004G034082P05AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G034082P05AtanReduced = N3.frac (6278334568119109103) (6925760355000000000) := rfl
  have hInt8 : (6925760355000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6925760355000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6278334568119109103 : Int) * 6925760355000000000 = (6278334568119109103 : Int) * 6925760355000000000 := rfl
  have hBridge11 : q11EdgeS004G034082P05AtanMagnitude = q11EdgeS004G034082P05AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G034082P05AtanIndex_exact : atIdx q11EdgeS004G034082P05AtanReduced = q11EdgeS004G034082P05AtanIndex := by
  have hBridge1 : q11EdgeS004G034082P05AtanReduced = N3.frac (6278334568119109103) (6925760355000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (6925760355000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6925760354999999999 rfl
  have hInt12 : (1 : Int) * 6925760355000000000 ≤ (6278334568119109103 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43300916189952872824 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G034082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (6925760355000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6925760354999999999 rfl
  have hInt24 : (3 : Int) * 6925760355000000000 ≤ (6278334568119109103 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29449395479952872824 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G034082P05AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (6925760355000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6925760354999999999 rfl
  have hInt36 : (5 : Int) * 6925760355000000000 ≤ (6278334568119109103 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15597874769952872824 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G034082P05AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G034082P05AtanIndex]
theorem q11EdgeS004G034082P05AtanRatio_exact : (q11EdgeS004G034082P05AtanReduced - (q11EdgeS004G034082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS004G034082P05AtanReduced * ((q11EdgeS004G034082P05AtanIndex : Rat) / 4)) = q11EdgeS004G034082P05AtanRatio := by
  have hBridge1 : q11EdgeS004G034082P05AtanReduced = N3.frac (6278334568119109103) (6925760355000000000) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G034082P05AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G034082P05AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G034082P05AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G034082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (6925760355000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6925760355000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((6278334568119109103 : Int) * 4 - (3 : Int) * 6925760355000000000) * (6925760355000000000 : Int) = (1084014301869109103 : Int) * 6925760355000000000 * 4 := rfl
  have hBridge16 : (q11EdgeS004G034082P05AtanReduced - ((q11EdgeS004G034082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (1084014301869109103) (6925760355000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (6925760355000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9234347140000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6278334568119109103 : Int) * (3 : Int) * (9234347140000000000 : Int) = (6278334568119109103 : Int) * 6925760355000000000 * 4 := rfl
  have hBridge22 : (q11EdgeS004G034082P05AtanReduced * ((q11EdgeS004G034082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (6278334568119109103) (9234347140000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9234347140000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9234347140000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 9234347140000000000 + (6278334568119109103 : Int) * 1) * (9234347140000000000 : Int) = (15512681708119109103 : Int) * 1 * 9234347140000000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G034082P05AtanReduced * ((q11EdgeS004G034082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (15512681708119109103) (9234347140000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (6925760355000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9234347140000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (46538045124357327309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15512681708119109103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1084014301869109103 : Int) * 9234347140000000000 * (46538045124357327309 : Int) = (4336057207476436412 : Int) * 6925760355000000000 * (15512681708119109103 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G034082P05AtanReduced - ((q11EdgeS004G034082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G034082P05AtanReduced * ((q11EdgeS004G034082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (4336057207476436412) (46538045124357327309) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G034082P05AtanRatio = N3.frac (4336057207476436412) (46538045124357327309) := rfl
  have hInt35 : (46538045124357327309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (46538045124357327309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (4336057207476436412 : Int) * 46538045124357327309 = (4336057207476436412 : Int) * 46538045124357327309 := rfl
  have hBridge38 : ((q11EdgeS004G034082P05AtanReduced - ((q11EdgeS004G034082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G034082P05AtanReduced * ((q11EdgeS004G034082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G034082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G034082P05AtanDown_exact : rdn q11EdgeS004G034082P05AtanRatio = q11EdgeS004G034082P05AtanDown := by
  have hBridge1 : q11EdgeS004G034082P05AtanRatio = N3.frac (4336057207476436412) (46538045124357327309) := rfl
  have hInt2 : 0 < (46538045124357327309 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (102444039185 : Int) * 46538045124357327309 ≤ (4336057207476436412 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9313319736810376547 rfl
  have hInt4 : (4336057207476436412 : Int) * 1099511627776 < ((102444039185 : Int)+1) * 46538045124357327309 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37224725387546950761 rfl
  have hBridge5 : (rdn q11EdgeS004G034082P05AtanRatio) = N3.frac (102444039185) 1099511627776 := root129_rdn_cert (102444039185 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G034082P05AtanDown = N3.frac (102444039185) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (102444039185 : Int) * 1099511627776 = (102444039185 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G034082P05AtanRatio) = q11EdgeS004G034082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G034082P05AtanUp_exact : rup q11EdgeS004G034082P05AtanRatio = q11EdgeS004G034082P05AtanUp := by
  have hBridge1 : q11EdgeS004G034082P05AtanRatio = N3.frac (4336057207476436412) (46538045124357327309) := rfl
  have hInt2 : 0 < (46538045124357327309 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((102444039186 : Int)-1) * 46538045124357327309 < (4336057207476436412 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9313319736810376546 rfl
  have hInt4 : (4336057207476436412 : Int) * 1099511627776 ≤ (102444039186 : Int) * 46538045124357327309 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37224725387546950762 rfl
  have hBridge5 : (rup q11EdgeS004G034082P05AtanRatio) = N3.frac (102444039186) 1099511627776 := root129_rup_cert (102444039186 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G034082P05AtanUp = N3.frac (51222019593) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (102444039186 : Int) * 549755813888 = (51222019593 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G034082P05AtanRatio) = q11EdgeS004G034082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G034082P05AtanH0 : Rat := ((1784347709615484058467098085002219282628071737126144674258684220433505734086391929233919363492643615144145844778687901834593 : Rat) / (693 * 2 ^ 400))
def q11EdgeS004G034082P05AtanH1 : Rat := ((490858820015277709729522178421429780356992565252148061870416723163775707245084324630999386181313471 : Rat) / (693 * 2 ^ 320))
def q11EdgeS004G034082P05AtanH2 : Rat := ((1216883535925069598226629373088479357654598143410825524579287450628080425893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G034082P05AtanH3 : Rat := ((143718670225037796850461378266556167107876456716799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G034082P05AtanH4 : Rat := ((13203730985280080582589911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G034082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G034082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G034082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G034082P05AtanP1 : Rat := ((10494781164537815464225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G034082P05AtanP2 : Rat := ((110140431691537706103602137189359552254850625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G034082P05AtanP3 : Rat := ((1155899727970413803611977795337234929584877611210008134392406390625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G034082P05AtanP4 : Rat := ((12130914693198283484228539048146383986619926937454684756120926761728754418788841062890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G034082P05AtanP5 : Rat := ((127311295030792377944610270955768681971662424379774733876598609707228655088083272901486211260675763904775390625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G034082P05AtanP6 : Rat := ((1336104181122076631285936445361409664908088961283740274714037295744779559203151863784409031225234870340744617633645462903340087890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G034082P05AtanH6_exact : hsum (-q11EdgeS004G034082P05AtanDown ^ 2) 6 0 = q11EdgeS004G034082P05AtanH6 := by
  have hBridge1 : q11EdgeS004G034082P05AtanDown = N3.frac (102444039185) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (102444039185 : Int) * (102444039185 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10494781164537815464225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G034082P05AtanDown * q11EdgeS004G034082P05AtanDown) = N3.frac (10494781164537815464225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P05AtanDown ^ 2) = (q11EdgeS004G034082P05AtanDown * q11EdgeS004G034082P05AtanDown) := pow_two q11EdgeS004G034082P05AtanDown
  have hBridge8 : (q11EdgeS004G034082P05AtanDown ^ 2) = N3.frac (10494781164537815464225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082P05AtanDown ^ 2)) = N3.frac (-10494781164537815464225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10494781164537815464225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G034082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G034082P05AtanH5_exact : hsum (-q11EdgeS004G034082P05AtanDown ^ 2) 5 1 = q11EdgeS004G034082P05AtanH5 := by
  have hBridge1 : q11EdgeS004G034082P05AtanDown = N3.frac (102444039185) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (102444039185 : Int) * (102444039185 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10494781164537815464225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G034082P05AtanDown * q11EdgeS004G034082P05AtanDown) = N3.frac (10494781164537815464225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P05AtanDown ^ 2) = (q11EdgeS004G034082P05AtanDown * q11EdgeS004G034082P05AtanDown) := pow_two q11EdgeS004G034082P05AtanDown
  have hBridge8 : (q11EdgeS004G034082P05AtanDown ^ 2) = N3.frac (10494781164537815464225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082P05AtanDown ^ 2)) = N3.frac (-10494781164537815464225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10494781164537815464225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-10494781164537815464225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G034082P05AtanDown ^ 2)) * q11EdgeS004G034082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G034082P05AtanDown ^ 2)) * q11EdgeS004G034082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G034082P05AtanDown ^ 2)) * q11EdgeS004G034082P05AtanH6)) = q11EdgeS004G034082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082P05AtanDown ^ 2) 5 0 q11EdgeS004G034082P05AtanH6 q11EdgeS004G034082P05AtanH5 q11EdgeS004G034082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9af519b09ec7fd8e : q11EdgeS004G034082P05AtanH4 = N3.frac (13203730985280080582589911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G034082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P05AtanH4_exact : hsum (-q11EdgeS004G034082P05AtanDown ^ 2) 4 2 = q11EdgeS004G034082P05AtanH4 := by
  have hBridge1 : q11EdgeS004G034082P05AtanDown = N3.frac (102444039185) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (102444039185 : Int) * (102444039185 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10494781164537815464225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G034082P05AtanDown * q11EdgeS004G034082P05AtanDown) = N3.frac (10494781164537815464225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P05AtanDown ^ 2) = (q11EdgeS004G034082P05AtanDown * q11EdgeS004G034082P05AtanDown) := pow_two q11EdgeS004G034082P05AtanDown
  have hBridge8 : (q11EdgeS004G034082P05AtanDown ^ 2) = N3.frac (10494781164537815464225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082P05AtanDown ^ 2)) = N3.frac (-10494781164537815464225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10494781164537815464225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082P05AtanH4 = N3.frac (13203730985280080582589911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9af519b09ec7fd8e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10494781164537815464225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-10494781164537815464225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G034082P05AtanDown ^ 2)) * q11EdgeS004G034082P05AtanH5) = N3.frac (-10494781164537815464225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-10494781164537815464225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13203730985280080582589911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G034082P05AtanDown ^ 2)) * q11EdgeS004G034082P05AtanH5)) = N3.frac (13203730985280080582589911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13203730985280080582589911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13203730985280080582589911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G034082P05AtanDown ^ 2)) * q11EdgeS004G034082P05AtanH5)) = q11EdgeS004G034082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082P05AtanDown ^ 2) 4 1 q11EdgeS004G034082P05AtanH5 q11EdgeS004G034082P05AtanH4 q11EdgeS004G034082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8a404d77fcd49f89 : q11EdgeS004G034082P05AtanH3 = N3.frac (143718670225037796850461378266556167107876456716799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G034082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P05AtanH3_exact : hsum (-q11EdgeS004G034082P05AtanDown ^ 2) 3 3 = q11EdgeS004G034082P05AtanH3 := by
  have hBridge1 : q11EdgeS004G034082P05AtanDown = N3.frac (102444039185) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (102444039185 : Int) * (102444039185 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10494781164537815464225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G034082P05AtanDown * q11EdgeS004G034082P05AtanDown) = N3.frac (10494781164537815464225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P05AtanDown ^ 2) = (q11EdgeS004G034082P05AtanDown * q11EdgeS004G034082P05AtanDown) := pow_two q11EdgeS004G034082P05AtanDown
  have hBridge8 : (q11EdgeS004G034082P05AtanDown ^ 2) = N3.frac (10494781164537815464225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082P05AtanDown ^ 2)) = N3.frac (-10494781164537815464225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10494781164537815464225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082P05AtanH3 = N3.frac (143718670225037796850461378266556167107876456716799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8a404d77fcd49f89
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082P05AtanH4 = N3.frac (13203730985280080582589911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9af519b09ec7fd8e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-10494781164537815464225 : Int) * (13203730985280080582589911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-138570267245941721671917167479407405437266433975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G034082P05AtanDown ^ 2)) * q11EdgeS004G034082P05AtanH4) = N3.frac (-138570267245941721671917167479407405437266433975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-138570267245941721671917167479407405437266433975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143718670225037796850461378266556167107876456716799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G034082P05AtanDown ^ 2)) * q11EdgeS004G034082P05AtanH4)) = N3.frac (143718670225037796850461378266556167107876456716799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143718670225037796850461378266556167107876456716799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143718670225037796850461378266556167107876456716799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G034082P05AtanDown ^ 2)) * q11EdgeS004G034082P05AtanH4)) = q11EdgeS004G034082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082P05AtanDown ^ 2) 3 2 q11EdgeS004G034082P05AtanH4 q11EdgeS004G034082P05AtanH3 q11EdgeS004G034082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_38f5b2ec7a639985 : q11EdgeS004G034082P05AtanH2 = N3.frac (1216883535925069598226629373088479357654598143410825524579287450628080425893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G034082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P05AtanH2_exact : hsum (-q11EdgeS004G034082P05AtanDown ^ 2) 2 4 = q11EdgeS004G034082P05AtanH2 := by
  have hBridge1 : q11EdgeS004G034082P05AtanDown = N3.frac (102444039185) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (102444039185 : Int) * (102444039185 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10494781164537815464225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G034082P05AtanDown * q11EdgeS004G034082P05AtanDown) = N3.frac (10494781164537815464225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P05AtanDown ^ 2) = (q11EdgeS004G034082P05AtanDown * q11EdgeS004G034082P05AtanDown) := pow_two q11EdgeS004G034082P05AtanDown
  have hBridge8 : (q11EdgeS004G034082P05AtanDown ^ 2) = N3.frac (10494781164537815464225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082P05AtanDown ^ 2)) = N3.frac (-10494781164537815464225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10494781164537815464225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082P05AtanH2 = N3.frac (1216883535925069598226629373088479357654598143410825524579287450628080425893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_38f5b2ec7a639985
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082P05AtanH3 = N3.frac (143718670225037796850461378266556167107876456716799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8a404d77fcd49f89
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-10494781164537815464225 : Int) * (143718670225037796850461378266556167107876456716799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1508295993270148434919158985272634762769639424795682679797129373541015775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G034082P05AtanDown ^ 2)) * q11EdgeS004G034082P05AtanH3) = N3.frac (-1508295993270148434919158985272634762769639424795682679797129373541015775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1508295993270148434919158985272634762769639424795682679797129373541015775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1216883535925069598226629373088479357654598143410825524579287450628080425893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G034082P05AtanDown ^ 2)) * q11EdgeS004G034082P05AtanH3)) = N3.frac (1216883535925069598226629373088479357654598143410825524579287450628080425893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1216883535925069598226629373088479357654598143410825524579287450628080425893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1216883535925069598226629373088479357654598143410825524579287450628080425893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G034082P05AtanDown ^ 2)) * q11EdgeS004G034082P05AtanH3)) = q11EdgeS004G034082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082P05AtanDown ^ 2) 2 3 q11EdgeS004G034082P05AtanH3 q11EdgeS004G034082P05AtanH2 q11EdgeS004G034082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_293b0824b5fc9175 : q11EdgeS004G034082P05AtanH1 = N3.frac (490858820015277709729522178421429780356992565252148061870416723163775707245084324630999386181313471) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G034082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P05AtanH1_exact : hsum (-q11EdgeS004G034082P05AtanDown ^ 2) 1 5 = q11EdgeS004G034082P05AtanH1 := by
  have hBridge1 : q11EdgeS004G034082P05AtanDown = N3.frac (102444039185) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (102444039185 : Int) * (102444039185 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10494781164537815464225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G034082P05AtanDown * q11EdgeS004G034082P05AtanDown) = N3.frac (10494781164537815464225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P05AtanDown ^ 2) = (q11EdgeS004G034082P05AtanDown * q11EdgeS004G034082P05AtanDown) := pow_two q11EdgeS004G034082P05AtanDown
  have hBridge8 : (q11EdgeS004G034082P05AtanDown ^ 2) = N3.frac (10494781164537815464225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082P05AtanDown ^ 2)) = N3.frac (-10494781164537815464225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10494781164537815464225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082P05AtanH1 = N3.frac (490858820015277709729522178421429780356992565252148061870416723163775707245084324630999386181313471) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_293b0824b5fc9175
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082P05AtanH2 = N3.frac (1216883535925069598226629373088479357654598143410825524579287450628080425893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_38f5b2ec7a639985
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-10494781164537815464225 : Int) * (1216883535925069598226629373088479357654598143410825524579287450628080425893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-2554185282452519303727835703736758116232179412238727987349888243157049410243642424304855901035585 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G034082P05AtanDown ^ 2)) * q11EdgeS004G034082P05AtanH2) = N3.frac (-2554185282452519303727835703736758116232179412238727987349888243157049410243642424304855901035585) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-2554185282452519303727835703736758116232179412238727987349888243157049410243642424304855901035585 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (490858820015277709729522178421429780356992565252148061870416723163775707245084324630999386181313471 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G034082P05AtanDown ^ 2)) * q11EdgeS004G034082P05AtanH2)) = N3.frac (490858820015277709729522178421429780356992565252148061870416723163775707245084324630999386181313471) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (490858820015277709729522178421429780356992565252148061870416723163775707245084324630999386181313471 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (490858820015277709729522178421429780356992565252148061870416723163775707245084324630999386181313471 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G034082P05AtanDown ^ 2)) * q11EdgeS004G034082P05AtanH2)) = q11EdgeS004G034082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082P05AtanDown ^ 2) 1 4 q11EdgeS004G034082P05AtanH2 q11EdgeS004G034082P05AtanH1 q11EdgeS004G034082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ca070f141276d44f : q11EdgeS004G034082P05AtanH0 = N3.frac (1784347709615484058467098085002219282628071737126144674258684220433505734086391929233919363492643615144145844778687901834593) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G034082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P05AtanH0_exact : hsum (-q11EdgeS004G034082P05AtanDown ^ 2) 0 6 = q11EdgeS004G034082P05AtanH0 := by
  have hBridge1 : q11EdgeS004G034082P05AtanDown = N3.frac (102444039185) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (102444039185 : Int) * (102444039185 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10494781164537815464225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G034082P05AtanDown * q11EdgeS004G034082P05AtanDown) = N3.frac (10494781164537815464225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082P05AtanDown ^ 2) = (q11EdgeS004G034082P05AtanDown * q11EdgeS004G034082P05AtanDown) := pow_two q11EdgeS004G034082P05AtanDown
  have hBridge8 : (q11EdgeS004G034082P05AtanDown ^ 2) = N3.frac (10494781164537815464225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082P05AtanDown ^ 2)) = N3.frac (-10494781164537815464225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10494781164537815464225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082P05AtanH0 = N3.frac (1784347709615484058467098085002219282628071737126144674258684220433505734086391929233919363492643615144145844778687901834593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ca070f141276d44f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082P05AtanH1 = N3.frac (490858820015277709729522178421429780356992565252148061870416723163775707245084324630999386181313471) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_293b0824b5fc9175
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-10494781164537815464225 : Int) * (490858820015277709729522178421429780356992565252148061870416723163775707245084324630999386181313471 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-5151455898743594164453901195867946282414377304507220132962713649163067971279018644424866330491902040935053398426111074975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G034082P05AtanDown ^ 2)) * q11EdgeS004G034082P05AtanH1) = N3.frac (-5151455898743594164453901195867946282414377304507220132962713649163067971279018644424866330491902040935053398426111074975) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-5151455898743594164453901195867946282414377304507220132962713649163067971279018644424866330491902040935053398426111074975 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1784347709615484058467098085002219282628071737126144674258684220433505734086391929233919363492643615144145844778687901834593 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G034082P05AtanDown ^ 2)) * q11EdgeS004G034082P05AtanH1)) = N3.frac (1784347709615484058467098085002219282628071737126144674258684220433505734086391929233919363492643615144145844778687901834593) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1784347709615484058467098085002219282628071737126144674258684220433505734086391929233919363492643615144145844778687901834593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1784347709615484058467098085002219282628071737126144674258684220433505734086391929233919363492643615144145844778687901834593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G034082P05AtanDown ^ 2)) * q11EdgeS004G034082P05AtanH1)) = q11EdgeS004G034082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082P05AtanDown ^ 2) 0 5 q11EdgeS004G034082P05AtanH1 q11EdgeS004G034082P05AtanH0 q11EdgeS004G034082P05AtanH1_exact hBridge33
theorem q11EdgeS004G034082P05AtanP0_exact : (q11EdgeS004G034082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G034082P05AtanP0 := by
  have hBridge1 : q11EdgeS004G034082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G034082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_81781d35af802b4c : q11EdgeS004G034082P05AtanP1 = N3.frac (10494781164537815464225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G034082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P05AtanP1_exact : (q11EdgeS004G034082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G034082P05AtanP1 := by
  have hBridge1 : q11EdgeS004G034082P05AtanP1 = N3.frac (10494781164537815464225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_81781d35af802b4c
  have hBridge2 : q11EdgeS004G034082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G034082P05AtanDown = N3.frac (102444039185) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (102444039185 : Int) * (102444039185 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10494781164537815464225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G034082P05AtanDown * q11EdgeS004G034082P05AtanDown) = N3.frac (10494781164537815464225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P05AtanDown ^ 2) = (q11EdgeS004G034082P05AtanDown * q11EdgeS004G034082P05AtanDown) := pow_two q11EdgeS004G034082P05AtanDown
  have hBridge10 : (q11EdgeS004G034082P05AtanDown ^ 2) = N3.frac (10494781164537815464225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (10494781164537815464225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10494781164537815464225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082P05AtanP0 * (q11EdgeS004G034082P05AtanDown ^ 2)) = N3.frac (10494781164537815464225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10494781164537815464225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (10494781164537815464225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082P05AtanP0 * (q11EdgeS004G034082P05AtanDown ^ 2)) = q11EdgeS004G034082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P05AtanDown ^ 2) 0 q11EdgeS004G034082P05AtanP0 q11EdgeS004G034082P05AtanP1 q11EdgeS004G034082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a8558bbb546c0a86 : q11EdgeS004G034082P05AtanP2 = N3.frac (110140431691537706103602137189359552254850625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G034082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P05AtanP2_exact : (q11EdgeS004G034082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G034082P05AtanP2 := by
  have hBridge1 : q11EdgeS004G034082P05AtanP2 = N3.frac (110140431691537706103602137189359552254850625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a8558bbb546c0a86
  have hBridge2 : q11EdgeS004G034082P05AtanP1 = N3.frac (10494781164537815464225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_81781d35af802b4c
  have hBridge3 : q11EdgeS004G034082P05AtanDown = N3.frac (102444039185) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (102444039185 : Int) * (102444039185 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10494781164537815464225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G034082P05AtanDown * q11EdgeS004G034082P05AtanDown) = N3.frac (10494781164537815464225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P05AtanDown ^ 2) = (q11EdgeS004G034082P05AtanDown * q11EdgeS004G034082P05AtanDown) := pow_two q11EdgeS004G034082P05AtanDown
  have hBridge10 : (q11EdgeS004G034082P05AtanDown ^ 2) = N3.frac (10494781164537815464225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10494781164537815464225 : Int) * (10494781164537815464225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (110140431691537706103602137189359552254850625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082P05AtanP1 * (q11EdgeS004G034082P05AtanDown ^ 2)) = N3.frac (110140431691537706103602137189359552254850625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (110140431691537706103602137189359552254850625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (110140431691537706103602137189359552254850625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082P05AtanP1 * (q11EdgeS004G034082P05AtanDown ^ 2)) = q11EdgeS004G034082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P05AtanDown ^ 2) 1 q11EdgeS004G034082P05AtanP1 q11EdgeS004G034082P05AtanP2 q11EdgeS004G034082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f1f49d99acff3230 : q11EdgeS004G034082P05AtanP3 = N3.frac (1155899727970413803611977795337234929584877611210008134392406390625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G034082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P05AtanP3_exact : (q11EdgeS004G034082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G034082P05AtanP3 := by
  have hBridge1 : q11EdgeS004G034082P05AtanP3 = N3.frac (1155899727970413803611977795337234929584877611210008134392406390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f1f49d99acff3230
  have hBridge2 : q11EdgeS004G034082P05AtanP2 = N3.frac (110140431691537706103602137189359552254850625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a8558bbb546c0a86
  have hBridge3 : q11EdgeS004G034082P05AtanDown = N3.frac (102444039185) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (102444039185 : Int) * (102444039185 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10494781164537815464225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G034082P05AtanDown * q11EdgeS004G034082P05AtanDown) = N3.frac (10494781164537815464225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P05AtanDown ^ 2) = (q11EdgeS004G034082P05AtanDown * q11EdgeS004G034082P05AtanDown) := pow_two q11EdgeS004G034082P05AtanDown
  have hBridge10 : (q11EdgeS004G034082P05AtanDown ^ 2) = N3.frac (10494781164537815464225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (110140431691537706103602137189359552254850625 : Int) * (10494781164537815464225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1155899727970413803611977795337234929584877611210008134392406390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082P05AtanP2 * (q11EdgeS004G034082P05AtanDown ^ 2)) = N3.frac (1155899727970413803611977795337234929584877611210008134392406390625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1155899727970413803611977795337234929584877611210008134392406390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1155899727970413803611977795337234929584877611210008134392406390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082P05AtanP2 * (q11EdgeS004G034082P05AtanDown ^ 2)) = q11EdgeS004G034082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P05AtanDown ^ 2) 2 q11EdgeS004G034082P05AtanP2 q11EdgeS004G034082P05AtanP3 q11EdgeS004G034082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_df7be5f65e04f25c : q11EdgeS004G034082P05AtanP4 = N3.frac (12130914693198283484228539048146383986619926937454684756120926761728754418788841062890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G034082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P05AtanP4_exact : (q11EdgeS004G034082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G034082P05AtanP4 := by
  have hBridge1 : q11EdgeS004G034082P05AtanP4 = N3.frac (12130914693198283484228539048146383986619926937454684756120926761728754418788841062890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_df7be5f65e04f25c
  have hBridge2 : q11EdgeS004G034082P05AtanP3 = N3.frac (1155899727970413803611977795337234929584877611210008134392406390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f1f49d99acff3230
  have hBridge3 : q11EdgeS004G034082P05AtanDown = N3.frac (102444039185) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (102444039185 : Int) * (102444039185 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10494781164537815464225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G034082P05AtanDown * q11EdgeS004G034082P05AtanDown) = N3.frac (10494781164537815464225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P05AtanDown ^ 2) = (q11EdgeS004G034082P05AtanDown * q11EdgeS004G034082P05AtanDown) := pow_two q11EdgeS004G034082P05AtanDown
  have hBridge10 : (q11EdgeS004G034082P05AtanDown ^ 2) = N3.frac (10494781164537815464225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1155899727970413803611977795337234929584877611210008134392406390625 : Int) * (10494781164537815464225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (12130914693198283484228539048146383986619926937454684756120926761728754418788841062890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082P05AtanP3 * (q11EdgeS004G034082P05AtanDown ^ 2)) = N3.frac (12130914693198283484228539048146383986619926937454684756120926761728754418788841062890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12130914693198283484228539048146383986619926937454684756120926761728754418788841062890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (12130914693198283484228539048146383986619926937454684756120926761728754418788841062890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082P05AtanP3 * (q11EdgeS004G034082P05AtanDown ^ 2)) = q11EdgeS004G034082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P05AtanDown ^ 2) 3 q11EdgeS004G034082P05AtanP3 q11EdgeS004G034082P05AtanP4 q11EdgeS004G034082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5754a778f45d77c3 : q11EdgeS004G034082P05AtanP5 = N3.frac (127311295030792377944610270955768681971662424379774733876598609707228655088083272901486211260675763904775390625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G034082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P05AtanP5_exact : (q11EdgeS004G034082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G034082P05AtanP5 := by
  have hBridge1 : q11EdgeS004G034082P05AtanP5 = N3.frac (127311295030792377944610270955768681971662424379774733876598609707228655088083272901486211260675763904775390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5754a778f45d77c3
  have hBridge2 : q11EdgeS004G034082P05AtanP4 = N3.frac (12130914693198283484228539048146383986619926937454684756120926761728754418788841062890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_df7be5f65e04f25c
  have hBridge3 : q11EdgeS004G034082P05AtanDown = N3.frac (102444039185) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (102444039185 : Int) * (102444039185 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10494781164537815464225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G034082P05AtanDown * q11EdgeS004G034082P05AtanDown) = N3.frac (10494781164537815464225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P05AtanDown ^ 2) = (q11EdgeS004G034082P05AtanDown * q11EdgeS004G034082P05AtanDown) := pow_two q11EdgeS004G034082P05AtanDown
  have hBridge10 : (q11EdgeS004G034082P05AtanDown ^ 2) = N3.frac (10494781164537815464225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12130914693198283484228539048146383986619926937454684756120926761728754418788841062890625 : Int) * (10494781164537815464225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (127311295030792377944610270955768681971662424379774733876598609707228655088083272901486211260675763904775390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082P05AtanP4 * (q11EdgeS004G034082P05AtanDown ^ 2)) = N3.frac (127311295030792377944610270955768681971662424379774733876598609707228655088083272901486211260675763904775390625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (127311295030792377944610270955768681971662424379774733876598609707228655088083272901486211260675763904775390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (127311295030792377944610270955768681971662424379774733876598609707228655088083272901486211260675763904775390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082P05AtanP4 * (q11EdgeS004G034082P05AtanDown ^ 2)) = q11EdgeS004G034082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P05AtanDown ^ 2) 4 q11EdgeS004G034082P05AtanP4 q11EdgeS004G034082P05AtanP5 q11EdgeS004G034082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5ed0986268a465d7 : q11EdgeS004G034082P05AtanP6 = N3.frac (1336104181122076631285936445361409664908088961283740274714037295744779559203151863784409031225234870340744617633645462903340087890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G034082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P05AtanP6_exact : (q11EdgeS004G034082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G034082P05AtanP6 := by
  have hBridge1 : q11EdgeS004G034082P05AtanP6 = N3.frac (1336104181122076631285936445361409664908088961283740274714037295744779559203151863784409031225234870340744617633645462903340087890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5ed0986268a465d7
  have hBridge2 : q11EdgeS004G034082P05AtanP5 = N3.frac (127311295030792377944610270955768681971662424379774733876598609707228655088083272901486211260675763904775390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5754a778f45d77c3
  have hBridge3 : q11EdgeS004G034082P05AtanDown = N3.frac (102444039185) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (102444039185 : Int) * (102444039185 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10494781164537815464225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G034082P05AtanDown * q11EdgeS004G034082P05AtanDown) = N3.frac (10494781164537815464225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082P05AtanDown ^ 2) = (q11EdgeS004G034082P05AtanDown * q11EdgeS004G034082P05AtanDown) := pow_two q11EdgeS004G034082P05AtanDown
  have hBridge10 : (q11EdgeS004G034082P05AtanDown ^ 2) = N3.frac (10494781164537815464225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (127311295030792377944610270955768681971662424379774733876598609707228655088083272901486211260675763904775390625 : Int) * (10494781164537815464225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1336104181122076631285936445361409664908088961283740274714037295744779559203151863784409031225234870340744617633645462903340087890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082P05AtanP5 * (q11EdgeS004G034082P05AtanDown ^ 2)) = N3.frac (1336104181122076631285936445361409664908088961283740274714037295744779559203151863784409031225234870340744617633645462903340087890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1336104181122076631285936445361409664908088961283740274714037295744779559203151863784409031225234870340744617633645462903340087890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1336104181122076631285936445361409664908088961283740274714037295744779559203151863784409031225234870340744617633645462903340087890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082P05AtanP5 * (q11EdgeS004G034082P05AtanDown ^ 2)) = q11EdgeS004G034082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082P05AtanDown ^ 2) 5 q11EdgeS004G034082P05AtanP5 q11EdgeS004G034082P05AtanP6 q11EdgeS004G034082P05AtanP5_exact hBridge19
def q11EdgeS004G034082P05AtanSeries : QI := ⟨((2872825101099984683869524674497119414186349350542592588010109903888730211710286593902063577872680914974242406608259365529295605706073336907896822984961414137915 : Rat) / (9009 * 2 ^ 520)), ((2872825101128298226569314800234614288197981146865475081908551508353956504916484801765549008221980676249466457284008816023140919450376056909653641611936661239749 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS004G034082P05AtanShifted : QI := ⟨((10858285880034855341847712563911275736083914148921875603996829899379594841831203891429125455925320941821691658006670855582242284775604064822666631985304981211154051793848138359 : Rat) / (4295825958251953125 * 2 ^ 520)), ((10858285880048356291102088311018568486191091772895886371764560505351275393561748729626541146165663321850421154284055123645186956873270636214146617518981114712153378361706513801 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G034082P05AtanPositive : QI := ⟨((10858285880034855341847712563911275736083914148921875603996829899379594841831203891429125455925320941821691658006670855582242284775604064822666631985304981211154051793848138359 : Rat) / (4295825958251953125 * 2 ^ 520)), ((10858285880048356291102088311018568486191091772895886371764560505351275393561748729626541146165663321850421154284055123645186956873270636214146617518981114712153378361706513801 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G034082P05AtanValue : QI := ⟨((809686083723 : Rat) / 1099511627776), ((809686083725 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_59a703fb4a432dd8 : q11EdgeS004G034082P05AtanSeries.lo = N3.frac (2872825101099984683869524674497119414186349350542592588010109903888730211710286593902063577872680914974242406608259365529295605706073336907896822984961414137915) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G034082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6fa2c2d09dc4dbd7 : q11EdgeS004G034082P05AtanSeries.hi = N3.frac (2872825101128298226569314800234614288197981146865475081908551508353956504916484801765549008221980676249466457284008816023140919450376056909653641611936661239749) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G034082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P05AtanSeries_exact : atser q11EdgeS004G034082P05AtanRatio = q11EdgeS004G034082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G034082P05AtanRatio q11EdgeS004G034082P05AtanDown q11EdgeS004G034082P05AtanUp q11EdgeS004G034082P05AtanH0 q11EdgeS004G034082P05AtanP6 q11EdgeS004G034082P05AtanSeries
    q11EdgeS004G034082P05AtanDown_exact q11EdgeS004G034082P05AtanUp_exact q11EdgeS004G034082P05AtanH0_exact q11EdgeS004G034082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082P05AtanDown = N3.frac (102444039185) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G034082P05AtanUp = N3.frac (51222019593) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G034082P05AtanH0 = N3.frac (1784347709615484058467098085002219282628071737126144674258684220433505734086391929233919363492643615144145844778687901834593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ca070f141276d44f
  have hBridge7 : q11EdgeS004G034082P05AtanP6 = N3.frac (1336104181122076631285936445361409664908088961283740274714037295744779559203151863784409031225234870340744617633645462903340087890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5ed0986268a465d7
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (102444039185 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 102444039185 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G034082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (102444039185 : Int) * (1784347709615484058467098085002219282628071737126144674258684220433505734086391929233919363492643615144145844778687901834593 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (182795786683513650168346227253205813001512770819141784297735707104631239109668524973707382304770640969066936345862831068428478680526705 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G034082P05AtanDown * q11EdgeS004G034082P05AtanH0) = N3.frac (182795786683513650168346227253205813001512770819141784297735707104631239109668524973707382304770640969066936345862831068428478680526705) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (102444039185 : Int) * (1336104181122076631285936445361409664908088961283740274714037295744779559203151863784409031225234870340744617633645462903340087890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (136875909086112355684029270148023863198681984973217436606167501394829630922194716909035781186905849618015635910939017776067235831248531494140625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G034082P05AtanDown * q11EdgeS004G034082P05AtanP6) = N3.frac (136875909086112355684029270148023863198681984973217436606167501394829630922194716909035781186905849618015635910939017776067235831248531494140625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (136875909086112355684029270148023863198681984973217436606167501394829630922194716909035781186905849618015635910939017776067235831248531494140625 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (136875909086112355684029270148023863198681984973217436606167501394829630922194716909035781186905849618015635910939017776067235831248531494140625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G034082P05AtanDown * q11EdgeS004G034082P05AtanP6) / (13 : Rat)) = N3.frac (136875909086112355684029270148023863198681984973217436606167501394829630922194716909035781186905849618015635910939017776067235831248531494140625) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((182795786683513650168346227253205813001512770819141784297735707104631239109668524973707382304770640969066936345862831068428478680526705 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (136875909086112355684029270148023863198681984973217436606167501394829630922194716909035781186905849618015635910939017776067235831248531494140625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2872825101099984683869524674497119414186349350542592588010109903888730211710286593902063577872680914974242406608259365529295605706073336907896822984961414137915 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G034082P05AtanDown * q11EdgeS004G034082P05AtanH0) - ((q11EdgeS004G034082P05AtanDown * q11EdgeS004G034082P05AtanP6) / (13 : Rat))) = N3.frac (2872825101099984683869524674497119414186349350542592588010109903888730211710286593902063577872680914974242406608259365529295605706073336907896822984961414137915) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((182795786683513650168346227253205813001512770819141784297735707104631239109668524973707382304770640969066936345862831068428478680526705 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (136875909086112355684029270148023863198681984973217436606167501394829630922194716909035781186905849618015635910939017776067235831248531494140625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2872825101100174393879518026222097478754774511616985961241282783255866359867219827770521739750316838566967458115829935200668167184710966096758933449612293044165 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G034082P05AtanDown * q11EdgeS004G034082P05AtanH0) + ((q11EdgeS004G034082P05AtanDown * q11EdgeS004G034082P05AtanP6) / (13 : Rat))) = N3.frac (2872825101100174393879518026222097478754774511616985961241282783255866359867219827770521739750316838566967458115829935200668167184710966096758933449612293044165) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((51222019593 : Int) * 1099511627776 - (102444039185 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G034082P05AtanUp - q11EdgeS004G034082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((2872825101100174393879518026222097478754774511616985961241282783255866359867219827770521739750316838566967458115829935200668167184710966096758933449612293044165 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2872825101128298226569314800234614288197981146865475081908551508353956504916484801765549008221980676249466457284008816023140919450376056909653641611936661239749 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G034082P05AtanDown * q11EdgeS004G034082P05AtanH0) + ((q11EdgeS004G034082P05AtanDown * q11EdgeS004G034082P05AtanP6) / (13 : Rat))) + (q11EdgeS004G034082P05AtanUp - q11EdgeS004G034082P05AtanDown)) = N3.frac (2872825101128298226569314800234614288197981146865475081908551508353956504916484801765549008221980676249466457284008816023140919450376056909653641611936661239749) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G034082P05AtanSeries.lo = N3.frac (2872825101099984683869524674497119414186349350542592588010109903888730211710286593902063577872680914974242406608259365529295605706073336907896822984961414137915) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_59a703fb4a432dd8
  have hBridge52 : q11EdgeS004G034082P05AtanSeries.hi = N3.frac (2872825101128298226569314800234614288197981146865475081908551508353956504916484801765549008221980676249466457284008816023140919450376056909653641611936661239749) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6fa2c2d09dc4dbd7
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (2872825101099984683869524674497119414186349350542592588010109903888730211710286593902063577872680914974242406608259365529295605706073336907896822984961414137915 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2872825101099984683869524674497119414186349350542592588010109903888730211710286593902063577872680914974242406608259365529295605706073336907896822984961414137915 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G034082P05AtanDown * q11EdgeS004G034082P05AtanH0) - ((q11EdgeS004G034082P05AtanDown * q11EdgeS004G034082P05AtanP6) / (13 : Rat))) = q11EdgeS004G034082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (2872825101128298226569314800234614288197981146865475081908551508353956504916484801765549008221980676249466457284008816023140919450376056909653641611936661239749 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2872825101128298226569314800234614288197981146865475081908551508353956504916484801765549008221980676249466457284008816023140919450376056909653641611936661239749 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G034082P05AtanDown * q11EdgeS004G034082P05AtanH0) + ((q11EdgeS004G034082P05AtanDown * q11EdgeS004G034082P05AtanP6) / (13 : Rat))) + (q11EdgeS004G034082P05AtanUp - q11EdgeS004G034082P05AtanDown)) = q11EdgeS004G034082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_79f029dd5f32455e : q11EdgeS004G034082P05AtanShifted.lo = N3.frac (10858285880034855341847712563911275736083914148921875603996829899379594841831203891429125455925320941821691658006670855582242284775604064822666631985304981211154051793848138359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G034082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_628eefe133377b81 : q11EdgeS004G034082P05AtanShifted.hi = N3.frac (10858285880048356291102088311018568486191091772895886371764560505351275393561748729626541146165663321850421154284055123645186956873270636214146617518981114712153378361706513801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G034082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P05AtanShifted_exact : atanS q11EdgeS004G034082P05AtanReduced = q11EdgeS004G034082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G034082P05AtanReduced q11EdgeS004G034082P05AtanRatio q11EdgeS004G034082P05AtanIndex q11EdgeS004G034082P05AtanSeries q11EdgeS004G034082P05AtanShifted
    q11EdgeS004G034082P05AtanIndex_exact q11EdgeS004G034082P05AtanRatio_exact q11EdgeS004G034082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G034082P05AtanSeries.lo = N3.frac (2872825101099984683869524674497119414186349350542592588010109903888730211710286593902063577872680914974242406608259365529295605706073336907896822984961414137915) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_59a703fb4a432dd8
  have hBridge9 : q11EdgeS004G034082P05AtanSeries.hi = N3.frac (2872825101128298226569314800234614288197981146865475081908551508353956504916484801765549008221980676249466457284008816023140919450376056909653641611936661239749) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6fa2c2d09dc4dbd7
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (2872825101099984683869524674497119414186349350542592588010109903888730211710286593902063577872680914974242406608259365529295605706073336907896822984961414137915 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (10858285880034855341847712563911275736083914148921875603996829899379594841831203891429125455925320941821691658006670855582242284775604064822666631985304981211154051793848138359 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G034082P05AtanSeries.lo) = N3.frac (10858285880034855341847712563911275736083914148921875603996829899379594841831203891429125455925320941821691658006670855582242284775604064822666631985304981211154051793848138359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (2872825101128298226569314800234614288197981146865475081908551508353956504916484801765549008221980676249466457284008816023140919450376056909653641611936661239749 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (10858285880048356291102088311018568486191091772895886371764560505351275393561748729626541146165663321850421154284055123645186956873270636214146617518981114712153378361706513801 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G034082P05AtanSeries.hi) = N3.frac (10858285880048356291102088311018568486191091772895886371764560505351275393561748729626541146165663321850421154284055123645186956873270636214146617518981114712153378361706513801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G034082P05AtanShifted.lo = N3.frac (10858285880034855341847712563911275736083914148921875603996829899379594841831203891429125455925320941821691658006670855582242284775604064822666631985304981211154051793848138359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_79f029dd5f32455e
  have hBridge21 : q11EdgeS004G034082P05AtanShifted.hi = N3.frac (10858285880048356291102088311018568486191091772895886371764560505351275393561748729626541146165663321850421154284055123645186956873270636214146617518981114712153378361706513801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_628eefe133377b81
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (10858285880034855341847712563911275736083914148921875603996829899379594841831203891429125455925320941821691658006670855582242284775604064822666631985304981211154051793848138359 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (10858285880034855341847712563911275736083914148921875603996829899379594841831203891429125455925320941821691658006670855582242284775604064822666631985304981211154051793848138359 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G034082P05AtanSeries.lo) = q11EdgeS004G034082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (10858285880048356291102088311018568486191091772895886371764560505351275393561748729626541146165663321850421154284055123645186956873270636214146617518981114712153378361706513801 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (10858285880048356291102088311018568486191091772895886371764560505351275393561748729626541146165663321850421154284055123645186956873270636214146617518981114712153378361706513801 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G034082P05AtanSeries.hi) = q11EdgeS004G034082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G034082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_b2233cadbcb6c3a9 : q11EdgeS004G034082P05AtanPositive.lo = N3.frac (10858285880034855341847712563911275736083914148921875603996829899379594841831203891429125455925320941821691658006670855582242284775604064822666631985304981211154051793848138359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G034082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5cd635dbed982c49 : q11EdgeS004G034082P05AtanPositive.hi = N3.frac (10858285880048356291102088311018568486191091772895886371764560505351275393561748729626541146165663321850421154284055123645186956873270636214146617518981114712153378361706513801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G034082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082P05AtanPositive_exact : atanP q11EdgeS004G034082P05AtanMagnitude = q11EdgeS004G034082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G034082P05AtanMagnitude q11EdgeS004G034082P05AtanReduced q11EdgeS004G034082P05AtanShifted q11EdgeS004G034082P05AtanPositive
    q11EdgeS004G034082P05AtanReduced_exact q11EdgeS004G034082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082P05AtanMagnitude = N3.frac (6278334568119109103) (6925760355000000000) := rfl
  have hInt5 : 0 < (6925760355000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6925760354999999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (6278334568119109103 : Int) * 1 ≤ (1 : Int) * 6925760355000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 647425786880890897 rfl
  have hBridge8 : q11EdgeS004G034082P05AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G034082P05AtanShifted.lo = N3.frac (10858285880034855341847712563911275736083914148921875603996829899379594841831203891429125455925320941821691658006670855582242284775604064822666631985304981211154051793848138359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_79f029dd5f32455e
  have hBridge10 : q11EdgeS004G034082P05AtanShifted.hi = N3.frac (10858285880048356291102088311018568486191091772895886371764560505351275393561748729626541146165663321850421154284055123645186956873270636214146617518981114712153378361706513801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_628eefe133377b81
  have hBridge11 : q11EdgeS004G034082P05AtanPositive.lo = N3.frac (10858285880034855341847712563911275736083914148921875603996829899379594841831203891429125455925320941821691658006670855582242284775604064822666631985304981211154051793848138359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b2233cadbcb6c3a9
  have hBridge12 : q11EdgeS004G034082P05AtanPositive.hi = N3.frac (10858285880048356291102088311018568486191091772895886371764560505351275393561748729626541146165663321850421154284055123645186956873270636214146617518981114712153378361706513801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5cd635dbed982c49
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (10858285880034855341847712563911275736083914148921875603996829899379594841831203891429125455925320941821691658006670855582242284775604064822666631985304981211154051793848138359 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (10858285880034855341847712563911275736083914148921875603996829899379594841831203891429125455925320941821691658006670855582242284775604064822666631985304981211154051793848138359 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G034082P05AtanShifted.lo = q11EdgeS004G034082P05AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (10858285880048356291102088311018568486191091772895886371764560505351275393561748729626541146165663321850421154284055123645186956873270636214146617518981114712153378361706513801 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (10858285880048356291102088311018568486191091772895886371764560505351275393561748729626541146165663321850421154284055123645186956873270636214146617518981114712153378361706513801 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G034082P05AtanShifted.hi = q11EdgeS004G034082P05AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G034082P05AtanValue_exact : atanI q11EdgeS004G034082P05AtanArgument = q11EdgeS004G034082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G034082P05AtanArgument q11EdgeS004G034082P05AtanMagnitude q11EdgeS004G034082P05AtanPositive q11EdgeS004G034082P05AtanValue
    q11EdgeS004G034082P05AtanMagnitude_exact q11EdgeS004G034082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082P05AtanArgument = N3.frac (6278334568119109103) (6925760355000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6925760355000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6925760354999999999 rfl
  have hInt7 : (0 : Int) * 6925760355000000000 ≤ (6278334568119109103 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6278334568119109103 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G034082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G034082P05AtanPositive.lo = N3.frac (10858285880034855341847712563911275736083914148921875603996829899379594841831203891429125455925320941821691658006670855582242284775604064822666631985304981211154051793848138359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b2233cadbcb6c3a9
  have hBridge10 : q11EdgeS004G034082P05AtanPositive.hi = N3.frac (10858285880048356291102088311018568486191091772895886371764560505351275393561748729626541146165663321850421154284055123645186956873270636214146617518981114712153378361706513801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5cd635dbed982c49
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (809686083723 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (10858285880034855341847712563911275736083914148921875603996829899379594841831203891429125455925320941821691658006670855582242284775604064822666631985304981211154051793848138359 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2318348537098706907098015901977233004699158399665436299541813912889572931806941539903330809781498102097540422024777587157795941942617182590074396450300639351779390051355459584 rfl
  have hInt13 : (10858285880034855341847712563911275736083914148921875603996829899379594841831203891429125455925320941821691658006670855582242284775604064822666631985304981211154051793848138359 : Int) * 1099511627776 < ((809686083723 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12426639456169464146376397087382687376460705696735549044685672054699461754097914992568359321100537173788628646627816752703223190168323570418643956076043552648220609948644540415 rfl
  have hBridge14 : (rdn q11EdgeS004G034082P05AtanPositive.lo) = N3.frac (809686083723) 1099511627776 := root129_rdn_cert (809686083723 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((809686083725 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (10858285880048356291102088311018568486191091772895886371764560505351275393561748729626541146165663321850421154284055123645186956873270636214146617518981114712153378361706513801 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2417811235030387046299177903523780420367915490913443412691677536833667031697152220113087607845824923342680346714810093228717171778748661438533654809611724657545094519718936575 rfl
  have hInt17 : (10858285880048356291102088311018568486191091772895886371764560505351275393561748729626541146165663321850421154284055123645186956873270636214146617518981114712153378361706513801 : Int) * 1099511627776 ≤ (809686083725 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12327176758237784007175235085836139960791948605487541931535808430755367654207704312358602523036210352543488721937784246632301960332192091570184697716732467342454905480281063424 rfl
  have hBridge18 : (rup q11EdgeS004G034082P05AtanPositive.hi) = N3.frac (809686083725) 1099511627776 := root129_rup_cert (809686083725 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G034082P05AtanValue.lo = N3.frac (809686083723) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G034082P05AtanValue.hi = N3.frac (809686083725) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (809686083723 : Int) * 1099511627776 = (809686083723 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G034082P05AtanPositive.lo) = q11EdgeS004G034082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (809686083725 : Int) * 1099511627776 = (809686083725 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G034082P05AtanPositive.hi) = q11EdgeS004G034082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G034082P05 : EV := ⟨⟨((50010888495 : Rat) / 549755813888), ((50010888497 : Rat) / 549755813888)⟩, ⟨((635730835717 : Rat) / 2199023255552), ((635730835719 : Rat) / 2199023255552)⟩, ⟨((809686083723 : Rat) / 1099511627776), ((809686083725 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G034082P05AtU_exact : edge q11EdgeS004G034082P05U q11EdgeS004G034082Y = q11EdgeS004G034082P05 := by
  refine q11Edge082_exact q11EdgeS004G034082P05U q11EdgeS004G034082Y q11EdgeS004G034082P05LogArgument q11EdgeS004G034082P05AtanArgument q11EdgeS004G034082P05LogValue q11EdgeS004G034082P05AtanValue q11EdgeS004G034082P05
    q11EdgeS004G034082P05LogArgument_exact q11EdgeS004G034082P05AtanArgument_exact q11EdgeS004G034082P05LogValue_exact q11EdgeS004G034082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082P05U = N3.frac (119288356794263072957) (133019550532322402500) := rfl
  have hBridge5 : q11EdgeS004G034082Y = N3.frac (52635778698000000) (53207820212928961) := rfl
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
  have hInt17 : 0 < (133019550532322402500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 133019550532322402499 rfl
  have hInt18 : (0 : Int) * 133019550532322402500 ≤ (119288356794263072957 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 119288356794263072957 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G034082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (53207820212928961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53207820212928960 rfl
  have hInt22 : (0 : Int) * 53207820212928961 ≤ (52635778698000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52635778698000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G034082P05LogValue.lo = N3.frac (635730835717) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G034082P05LogValue.hi = N3.frac (635730835719) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (635730835717 : Int) * (2199023255552 : Int) = (635730835717 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P05LogValue.lo) = N3.frac (635730835717) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (635730835719 : Int) * (2199023255552 : Int) = (635730835719 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P05LogValue.hi) = N3.frac (635730835719) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G034082P05AtanValue.lo = N3.frac (809686083723) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G034082P05AtanValue.hi = N3.frac (809686083725) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((635730835717 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1563292419835 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1563292419835) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (133019550532322402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (58502617012730276829762420736000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (119288356794263072957 : Int) * (-1563292419835 : Int) * (58502617012730276829762420736000 : Int) = (-37296516790208876513706335780419 : Int) * 133019550532322402500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G034082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P05LogValue.lo) - (1 : Rat))) = N3.frac (-37296516790208876513706335780419) (58502617012730276829762420736000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (53207820212928961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (457051695411955287732518912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (52635778698000000 : Int) * (809686083723 : Int) * (457051695411955287732518912 : Int) = (332956699356985374473859375 : Int) * 53207820212928961 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G034082Y * q11EdgeS004G034082P05AtanValue.lo) = N3.frac (332956699356985374473859375) (457051695411955287732518912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (58502617012730276829762420736000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (457051695411955287732518912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (58502617012730276829762420736000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-37296516790208876513706335780419 : Int) * 457051695411955287732518912 + (332956699356985374473859375 : Int) * 58502617012730276829762420736000) * (58502617012730276829762420736000 : Int) = (5321940727485251418947664219581 : Int) * 58502617012730276829762420736000 * 457051695411955287732518912 := rfl
  have hBridge57 : ((q11EdgeS004G034082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082P05AtanValue.lo)) = N3.frac (5321940727485251418947664219581) (58502617012730276829762420736000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((635730835719 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1563292419833 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1563292419833) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (133019550532322402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (292513085063651384148812103680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (119288356794263072957 : Int) * (-1563292419833 : Int) * (292513085063651384148812103680000 : Int) = (-186482583950805805854943152756181 : Int) * 133019550532322402500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G034082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P05LogValue.hi) - (1 : Rat))) = N3.frac (-186482583950805805854943152756181) (292513085063651384148812103680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (53207820212928961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (457051695411955287732518912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (52635778698000000 : Int) * (809686083725 : Int) * (457051695411955287732518912 : Int) = (332956699357807808516015625 : Int) * 53207820212928961 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G034082Y * q11EdgeS004G034082P05AtanValue.hi) = N3.frac (332956699357807808516015625) (457051695411955287732518912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (292513085063651384148812103680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (457051695411955287732518912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (292513085063651384148812103680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-186482583950805805854943152756181 : Int) * 457051695411955287732518912 + (332956699357807808516015625 : Int) * 292513085063651384148812103680000) * (292513085063651384148812103680000 : Int) = (26609703638191191595306847243819 : Int) * 292513085063651384148812103680000 * 457051695411955287732518912 := rfl
  have hBridge77 : ((q11EdgeS004G034082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082P05AtanValue.hi)) = N3.frac (26609703638191191595306847243819) (292513085063651384148812103680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (58502617012730276829762420736000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (100021776990 : Int) * 58502617012730276829762420736000 ≤ (5321940727485251418947664219581 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26010670592298973485834338041856 rfl
  have hInt80 : (5321940727485251418947664219581 : Int) * 1099511627776 < ((100021776990 : Int)+1) * 58502617012730276829762420736000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32491946420431303343928082694143 rfl
  have hBridge81 : (rdn ((q11EdgeS004G034082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082P05AtanValue.lo))) = N3.frac (100021776990) 1099511627776 := root129_rdn_cert (100021776990 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (292513085063651384148812103680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((100021776994 : Int)-1) * 292513085063651384148812103680000 < (26609703638191191595306847243819 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93568475632662495109853210476543 rfl
  have hInt84 : (26609703638191191595306847243819 : Int) * 1099511627776 ≤ (100021776994 : Int) * 292513085063651384148812103680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 198944609430988889038958893203456 rfl
  have hBridge85 : (rup ((q11EdgeS004G034082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082P05AtanValue.hi))) = N3.frac (100021776994) 1099511627776 := root129_rup_cert (100021776994 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G034082P05.g.lo = N3.frac (50010888495) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (100021776990 : Int) * 549755813888 = (50010888495 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G034082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082P05AtanValue.lo))) = q11EdgeS004G034082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G034082P05.g.hi = N3.frac (50010888497) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (100021776994 : Int) * 549755813888 = (50010888497 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G034082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082P05AtanValue.hi))) = q11EdgeS004G034082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G034082P05.l.lo = N3.frac (635730835717) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (635730835717 : Int) * 2199023255552 = (635730835717 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P05LogValue.lo) = q11EdgeS004G034082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G034082P05.l.hi = N3.frac (635730835719) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (635730835719 : Int) * 2199023255552 = (635730835719 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082P05LogValue.hi) = q11EdgeS004G034082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G034082P05.a.lo = N3.frac (809686083723) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (809686083723 : Int) * 1099511627776 = (809686083723 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G034082P05AtanValue.lo = q11EdgeS004G034082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G034082P05.a.hi = N3.frac (809686083725) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (809686083725 : Int) * 1099511627776 = (809686083725 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G034082P05AtanValue.hi = q11EdgeS004G034082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G034082P05_exact : edge (q11EdgeS004G034082X - pinnedEdge 5) q11EdgeS004G034082Y = q11EdgeS004G034082P05 := by
  rw [q11EdgeS004G034082P05U_exact]
  exact q11EdgeS004G034082P05AtU_exact

end Li2Lean.P0.Q11Data
end
