/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G034.Coordinates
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
def q11EdgeS000G034082P05U : Rat := ((956676141550955208973 : Rat) / 625437825252677322500)
def q11EdgeS000G034082P05LogArgument : Rat := ((916664239442551504498234318680482099714729 : Rat) / 391172473256798535086292954305769006250000)
def q11EdgeS000G034082P05AtanArgument : Rat := ((956676141550955208973 : Rat) / 37881388962500000000)
theorem q11EdgeS000G034082P05U_exact : q11EdgeS000G034082X - pinnedEdge 5 = q11EdgeS000G034082P05U := by
  have hBridge1 : q11EdgeS000G034082X = N3.frac (3007868477294095732321) (1250875650505354645000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (625437825252677322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007868477294095732321 : Int) * 32 - (28 : Int) * 1250875650505354645000) * (625437825252677322500 : Int) = (956676141550955208973 : Int) * 1250875650505354645000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G034082X - pinnedEdge 5) = N3.frac (956676141550955208973) (625437825252677322500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G034082P05U = N3.frac (956676141550955208973) (625437825252677322500) := rfl
  have hInt9 : (625437825252677322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (625437825252677322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (956676141550955208973 : Int) * 625437825252677322500 = (956676141550955208973 : Int) * 625437825252677322500 := rfl
  have hBridge12 : (q11EdgeS000G034082X - pinnedEdge 5) = q11EdgeS000G034082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G034082P05LogArgument_exact : q11EdgeS000G034082P05U ^ 2 + q11EdgeS000G034082Y ^ 2 = q11EdgeS000G034082P05LogArgument := by
  have hBridge1 : q11EdgeS000G034082P05U = N3.frac (956676141550955208973) (625437825252677322500) := rfl
  have hInt2 : (625437825252677322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (625437825252677322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (391172473256798535086292954305769006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (956676141550955208973 : Int) * (956676141550955208973 : Int) * (391172473256798535086292954305769006250000 : Int) = (915229239812823287671828068680482099714729 : Int) * 625437825252677322500 * 625437825252677322500 := rfl
  have hBridge6 : (q11EdgeS000G034082P05U * q11EdgeS000G034082P05U) = N3.frac (915229239812823287671828068680482099714729) (391172473256798535086292954305769006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P05U ^ 2) = (q11EdgeS000G034082P05U * q11EdgeS000G034082P05U) := pow_two q11EdgeS000G034082P05U
  have hBridge8 : (q11EdgeS000G034082P05U ^ 2) = N3.frac (915229239812823287671828068680482099714729) (391172473256798535086292954305769006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082Y = N3.frac (15152555585000000) (250175130101070929) := rfl
  have hInt10 : (250175130101070929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250175130101070929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62587595721087765613806872688923041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15152555585000000 : Int) * (15152555585000000 : Int) * (62587595721087765613806872688923041 : Int) = (229599940756514692225000000000000 : Int) * 250175130101070929 * 250175130101070929 := rfl
  have hBridge14 : (q11EdgeS000G034082Y * q11EdgeS000G034082Y) = N3.frac (229599940756514692225000000000000) (62587595721087765613806872688923041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G034082Y ^ 2) = (q11EdgeS000G034082Y * q11EdgeS000G034082Y) := pow_two q11EdgeS000G034082Y
  have hBridge16 : (q11EdgeS000G034082Y ^ 2) = N3.frac (229599940756514692225000000000000) (62587595721087765613806872688923041) := hBridge15.trans hBridge14
  have hInt17 : (391172473256798535086292954305769006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62587595721087765613806872688923041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (391172473256798535086292954305769006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((915229239812823287671828068680482099714729 : Int) * 62587595721087765613806872688923041 + (229599940756514692225000000000000 : Int) * 391172473256798535086292954305769006250000) * (391172473256798535086292954305769006250000 : Int) = (916664239442551504498234318680482099714729 : Int) * 391172473256798535086292954305769006250000 * 62587595721087765613806872688923041 := rfl
  have hBridge21 : ((q11EdgeS000G034082P05U ^ 2) + (q11EdgeS000G034082Y ^ 2)) = N3.frac (916664239442551504498234318680482099714729) (391172473256798535086292954305769006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G034082P05LogArgument = N3.frac (916664239442551504498234318680482099714729) (391172473256798535086292954305769006250000) := rfl
  have hInt23 : (391172473256798535086292954305769006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (391172473256798535086292954305769006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (916664239442551504498234318680482099714729 : Int) * 391172473256798535086292954305769006250000 = (916664239442551504498234318680482099714729 : Int) * 391172473256798535086292954305769006250000 := rfl
  have hBridge26 : ((q11EdgeS000G034082P05U ^ 2) + (q11EdgeS000G034082Y ^ 2)) = q11EdgeS000G034082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G034082P05AtanArgument_exact : q11EdgeS000G034082P05U / q11EdgeS000G034082Y = q11EdgeS000G034082P05AtanArgument := by
  have hBridge1 : q11EdgeS000G034082P05U = N3.frac (956676141550955208973) (625437825252677322500) := rfl
  have hBridge2 : q11EdgeS000G034082Y = N3.frac (15152555585000000) (250175130101070929) := rfl
  have hInt3 : (625437825252677322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250175130101070929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (37881388962500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15152555585000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (956676141550955208973 : Int) * 250175130101070929 * (37881388962500000000 : Int) = (956676141550955208973 : Int) * 625437825252677322500 * (15152555585000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G034082P05U / q11EdgeS000G034082Y) = N3.frac (956676141550955208973) (37881388962500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G034082P05AtanArgument = N3.frac (956676141550955208973) (37881388962500000000) := rfl
  have hInt10 : (37881388962500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (37881388962500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (956676141550955208973 : Int) * 37881388962500000000 = (956676141550955208973 : Int) * 37881388962500000000 := rfl
  have hBridge13 : (q11EdgeS000G034082P05U / q11EdgeS000G034082Y) = q11EdgeS000G034082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G034082P05LogK : Int := 1
def q11EdgeS000G034082P05LogDown : Rat := ((322071163917 : Rat) / 274877906944)
def q11EdgeS000G034082P05LogUp : Rat := ((1288284655669 : Rat) / 1099511627776)
def q11EdgeS000G034082P05LogY : Rat := ((47193256973 : Rat) / 596949070861)
theorem q11EdgeS000G034082P05LogK_exact : logRed q11EdgeS000G034082P05LogArgument = q11EdgeS000G034082P05LogK := by
  have hBridge1 : q11EdgeS000G034082P05LogArgument = N3.frac (916664239442551504498234318680482099714729) (391172473256798535086292954305769006250000) := rfl
  have hInt2 : (391172473256798535086292954305769006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (157361061381976922017053497747614436535369 : Int) * 916664239442551504498234318680482099714729 + (-368756156200404462724148499834582611110883 : Int) * 391172473256798535086292954305769006250000 = 1 := rfl
  have hBridge4 : q11EdgeS000G034082P05LogArgument.num = (916664239442551504498234318680482099714729 : Int) ∧ q11EdgeS000G034082P05LogArgument.den = (391172473256798535086292954305769006250000 : Nat) := N3.canonical hInt2 (157361061381976922017053497747614436535369) (-368756156200404462724148499834582611110883) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 916664239442551504498234318680482099714729 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (916664239442551504498234318680482099714729 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 916664239442551504498234318680482099714729 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 391172473256798535086292954305769006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (391172473256798535086292954305769006250000 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 391172473256798535086292954305769006250000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (391172473256798535086292954305769006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (782344946513597070172585908611538012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (916664239442551504498234318680482099714729 : Int) * 1 * (782344946513597070172585908611538012500000 : Int) = (916664239442551504498234318680482099714729 : Int) * 391172473256798535086292954305769006250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G034082P05LogArgument / pow2z (1 : Int)) = N3.frac (916664239442551504498234318680482099714729) (782344946513597070172585908611538012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (782344946513597070172585908611538012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 782344946513597070172585908611538012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (916664239442551504498234318680482099714729 : Int) * 3 ≤ (4 : Int) * 782344946513597070172585908611538012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 379387067726733767195640678404705750855813 rfl
  have hBridge42 : (q11EdgeS000G034082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (782344946513597070172585908611538012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 782344946513597070172585908611538012499999 rfl
  have hInt45 : (2 : Int) * 782344946513597070172585908611538012500000 ≤ (916664239442551504498234318680482099714729 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1185302825300460373149531138818370274144187 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G034082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 138 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G034082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G034082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 916664239442551504498234318680482099714729 : Int) - (Nat.log2 391172473256798535086292954305769006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G034082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G034082P05LogDown_exact : rdn (q11EdgeS000G034082P05LogArgument / pow2z q11EdgeS000G034082P05LogK) = q11EdgeS000G034082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G034082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G034082P05LogK]
  have hBridge8 : pow2z q11EdgeS000G034082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082P05LogArgument = N3.frac (916664239442551504498234318680482099714729) (391172473256798535086292954305769006250000) := rfl
  have hInt10 : (391172473256798535086292954305769006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (782344946513597070172585908611538012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (916664239442551504498234318680482099714729 : Int) * 1 * (782344946513597070172585908611538012500000 : Int) = (916664239442551504498234318680482099714729 : Int) * 391172473256798535086292954305769006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082P05LogArgument / pow2z q11EdgeS000G034082P05LogK) = N3.frac (916664239442551504498234318680482099714729) (782344946513597070172585908611538012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (782344946513597070172585908611538012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1288284655668 : Int) * 782344946513597070172585908611538012500000 ≤ (916664239442551504498234318680482099714729 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 659548922187931241479033492316448182712704 rfl
  have hInt18 : (916664239442551504498234318680482099714729 : Int) * 1099511627776 < ((1288284655668 : Int)+1) * 782344946513597070172585908611538012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122796024325665828693552416295089829787295 rfl
  have hBridge19 : (rdn (q11EdgeS000G034082P05LogArgument / pow2z q11EdgeS000G034082P05LogK)) = N3.frac (1288284655668) 1099511627776 := root129_rdn_cert (1288284655668 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G034082P05LogDown = N3.frac (322071163917) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1288284655668 : Int) * 274877906944 = (322071163917 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G034082P05LogArgument / pow2z q11EdgeS000G034082P05LogK)) = q11EdgeS000G034082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G034082P05LogUp_exact : rup (q11EdgeS000G034082P05LogArgument / pow2z q11EdgeS000G034082P05LogK) = q11EdgeS000G034082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G034082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G034082P05LogK]
  have hBridge8 : pow2z q11EdgeS000G034082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082P05LogArgument = N3.frac (916664239442551504498234318680482099714729) (391172473256798535086292954305769006250000) := rfl
  have hInt10 : (391172473256798535086292954305769006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (782344946513597070172585908611538012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (916664239442551504498234318680482099714729 : Int) * 1 * (782344946513597070172585908611538012500000 : Int) = (916664239442551504498234318680482099714729 : Int) * 391172473256798535086292954305769006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082P05LogArgument / pow2z q11EdgeS000G034082P05LogK) = N3.frac (916664239442551504498234318680482099714729) (782344946513597070172585908611538012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (782344946513597070172585908611538012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1288284655669 : Int)-1) * 782344946513597070172585908611538012500000 < (916664239442551504498234318680482099714729 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 659548922187931241479033492316448182712703 rfl
  have hInt18 : (916664239442551504498234318680482099714729 : Int) * 1099511627776 ≤ (1288284655669 : Int) * 782344946513597070172585908611538012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 122796024325665828693552416295089829787296 rfl
  have hBridge19 : (rup (q11EdgeS000G034082P05LogArgument / pow2z q11EdgeS000G034082P05LogK)) = N3.frac (1288284655669) 1099511627776 := root129_rup_cert (1288284655669 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G034082P05LogUp = N3.frac (1288284655669) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1288284655669 : Int) * 1099511627776 = (1288284655669 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G034082P05LogArgument / pow2z q11EdgeS000G034082P05LogK)) = q11EdgeS000G034082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G034082P05LogY_exact : logCoordinate q11EdgeS000G034082P05LogDown = q11EdgeS000G034082P05LogY := by
  have hBridge1 : q11EdgeS000G034082P05LogDown = N3.frac (322071163917) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((322071163917 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (47193256973 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS000G034082P05LogDown - (1 : Rat)) = N3.frac (47193256973) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((322071163917 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (596949070861 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS000G034082P05LogDown + (1 : Rat)) = N3.frac (596949070861) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (596949070861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (596949070861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (47193256973 : Int) * 274877906944 * (596949070861 : Int) = (47193256973 : Int) * 274877906944 * (596949070861 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G034082P05LogDown - (1 : Rat)) / (q11EdgeS000G034082P05LogDown + (1 : Rat))) = N3.frac (47193256973) (596949070861) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G034082P05LogDown = ((q11EdgeS000G034082P05LogDown - (1 : Rat)) / (q11EdgeS000G034082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G034082P05LogDown = N3.frac (47193256973) (596949070861) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G034082P05LogY = N3.frac (47193256973) (596949070861) := rfl
  have hInt23 : (596949070861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (596949070861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47193256973 : Int) * 596949070861 = (47193256973 : Int) * 596949070861 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G034082P05LogDown = q11EdgeS000G034082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G034082P05LogH0 : Rat := ((19951855729086196890230346680065653204303481375233531765290924983611242050642758521739207626621087349004848921376747450828 : Rat) / 19910219346840465638553422442054115534929496990567782773017270195260321567953615123644681041798497121115886544096374232465)
def q11EdgeS000G034082P05LogH1 : Rat := ((18694466929580106695789027273016068627957767845783301302673211360094165345290137357919508689786947 : Rat) / 55872934749425491458588284669620946487522837173089092039868932127578994376125009412695367986474665)
def q11EdgeS000G034082P05LogH2 : Rat := ((31499297806020423421977388901125411829203765695616280446241215834592023648 : Rat) / 156793091182541480399801189502140445159819262608301111426672234314654692865)
def q11EdgeS000G034082P05LogH3 : Rat := ((12632843768176629098299792284225874090553993533535 : Rat) / 87999936115149385466035766673760842990881356993413)
def q11EdgeS000G034082P05LogH4 : Rat := ((3939874956753399710199092 : Rat) / 35278471126979308728850779)
def q11EdgeS000G034082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G034082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G034082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G034082P05LogP1 : Rat := ((2227203503719613122729 : Rat) / 356348193201811199281321)
def q11EdgeS000G034082P05LogP2 : Rat := ((4960435446980920745011438485777782816407441 : Rat) / 126984034798195361422851034161271057706899505041)
def q11EdgeS000G034082P05LogP3 : Rat := ((11047899207490871899552408863194631965850700017350738115201826489 : Rat) / 45250531365812837056219679509997242470366309555065255822993429816639161)
def q11EdgeS000G034082P05LogP4 : Rat := ((24605919823664806983505139788595157044576121517501431038289504645032461072833720168481 : Rat) / 16124945093629290464239043194695799852098942907096419059125232937252235029184706901210784411681)
def q11EdgeS000G034082P05LogP5 : Rat := ((54802390843510143213408347342042993655807692854746448473347886888740824054484759685956640268353760410504649 : Rat) / 5746095049593207976494494211271029014409667241145103253396037574389703194214607539291394240057286326440371296997510601)
def q11EdgeS000G034082P05LogP6 : Rat := ((122056076898877435388848238291025682141064315555670669878554408211679502206435380221268345866538742500702030335658590401662067121 : Rat) / 2047610588888411380639866456074719977366029168484133171635356521486710568149967832174130341013505688439283535166521808257478401045657278783921)
theorem q11EdgeS000G034082P05LogH6_exact : hsum (q11EdgeS000G034082P05LogY ^ 2) 6 0 = q11EdgeS000G034082P05LogH6 := by
  have hBridge1 : q11EdgeS000G034082P05LogY = N3.frac (47193256973) (596949070861) := rfl
  have hInt2 : (596949070861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (596949070861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (356348193201811199281321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (47193256973 : Int) * (47193256973 : Int) * (356348193201811199281321 : Int) = (2227203503719613122729 : Int) * 596949070861 * 596949070861 := rfl
  have hBridge6 : (q11EdgeS000G034082P05LogY * q11EdgeS000G034082P05LogY) = N3.frac (2227203503719613122729) (356348193201811199281321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P05LogY ^ 2) = (q11EdgeS000G034082P05LogY * q11EdgeS000G034082P05LogY) := pow_two q11EdgeS000G034082P05LogY
  have hBridge8 : (q11EdgeS000G034082P05LogY ^ 2) = N3.frac (2227203503719613122729) (356348193201811199281321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G034082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G034082P05LogH5_exact : hsum (q11EdgeS000G034082P05LogY ^ 2) 5 1 = q11EdgeS000G034082P05LogH5 := by
  have hBridge1 : q11EdgeS000G034082P05LogY = N3.frac (47193256973) (596949070861) := rfl
  have hInt2 : (596949070861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (596949070861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (356348193201811199281321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (47193256973 : Int) * (47193256973 : Int) * (356348193201811199281321 : Int) = (2227203503719613122729 : Int) * 596949070861 * 596949070861 := rfl
  have hBridge6 : (q11EdgeS000G034082P05LogY * q11EdgeS000G034082P05LogY) = N3.frac (2227203503719613122729) (356348193201811199281321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P05LogY ^ 2) = (q11EdgeS000G034082P05LogY * q11EdgeS000G034082P05LogY) := pow_two q11EdgeS000G034082P05LogY
  have hBridge8 : (q11EdgeS000G034082P05LogY ^ 2) = N3.frac (2227203503719613122729) (356348193201811199281321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (356348193201811199281321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2227203503719613122729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 356348193201811199281321 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G034082P05LogY ^ 2) * q11EdgeS000G034082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G034082P05LogY ^ 2) * q11EdgeS000G034082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G034082P05LogY ^ 2) * q11EdgeS000G034082P05LogH6)) = q11EdgeS000G034082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082P05LogY ^ 2) 5 0 q11EdgeS000G034082P05LogH6 q11EdgeS000G034082P05LogH5 q11EdgeS000G034082P05LogH6_exact hBridge32
theorem q11EdgeS000G034082P05LogH4_exact : hsum (q11EdgeS000G034082P05LogY ^ 2) 4 2 = q11EdgeS000G034082P05LogH4 := by
  have hBridge1 : q11EdgeS000G034082P05LogY = N3.frac (47193256973) (596949070861) := rfl
  have hInt2 : (596949070861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (596949070861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (356348193201811199281321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (47193256973 : Int) * (47193256973 : Int) * (356348193201811199281321 : Int) = (2227203503719613122729 : Int) * 596949070861 * 596949070861 := rfl
  have hBridge6 : (q11EdgeS000G034082P05LogY * q11EdgeS000G034082P05LogY) = N3.frac (2227203503719613122729) (356348193201811199281321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P05LogY ^ 2) = (q11EdgeS000G034082P05LogY * q11EdgeS000G034082P05LogY) := pow_two q11EdgeS000G034082P05LogY
  have hBridge8 : (q11EdgeS000G034082P05LogY ^ 2) = N3.frac (2227203503719613122729) (356348193201811199281321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082P05LogH4 = N3.frac (3939874956753399710199092) (35278471126979308728850779) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (356348193201811199281321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3919830125219923192094531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2227203503719613122729 : Int) * (1 : Int) * (3919830125219923192094531 : Int) = (2227203503719613122729 : Int) * 356348193201811199281321 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G034082P05LogY ^ 2) * q11EdgeS000G034082P05LogH5) = N3.frac (2227203503719613122729) (3919830125219923192094531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3919830125219923192094531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (35278471126979308728850779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3919830125219923192094531 + (2227203503719613122729 : Int) * 9) * (35278471126979308728850779 : Int) = (3939874956753399710199092 : Int) * 9 * 3919830125219923192094531 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G034082P05LogY ^ 2) * q11EdgeS000G034082P05LogH5)) = N3.frac (3939874956753399710199092) (35278471126979308728850779) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (35278471126979308728850779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (35278471126979308728850779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3939874956753399710199092 : Int) * 35278471126979308728850779 = (3939874956753399710199092 : Int) * 35278471126979308728850779 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G034082P05LogY ^ 2) * q11EdgeS000G034082P05LogH5)) = q11EdgeS000G034082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082P05LogY ^ 2) 4 1 q11EdgeS000G034082P05LogH5 q11EdgeS000G034082P05LogH4 q11EdgeS000G034082P05LogH5_exact hBridge32
theorem q11EdgeS000G034082P05LogH3_exact : hsum (q11EdgeS000G034082P05LogY ^ 2) 3 3 = q11EdgeS000G034082P05LogH3 := by
  have hBridge1 : q11EdgeS000G034082P05LogY = N3.frac (47193256973) (596949070861) := rfl
  have hInt2 : (596949070861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (596949070861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (356348193201811199281321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (47193256973 : Int) * (47193256973 : Int) * (356348193201811199281321 : Int) = (2227203503719613122729 : Int) * 596949070861 * 596949070861 := rfl
  have hBridge6 : (q11EdgeS000G034082P05LogY * q11EdgeS000G034082P05LogY) = N3.frac (2227203503719613122729) (356348193201811199281321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P05LogY ^ 2) = (q11EdgeS000G034082P05LogY * q11EdgeS000G034082P05LogY) := pow_two q11EdgeS000G034082P05LogY
  have hBridge8 : (q11EdgeS000G034082P05LogY ^ 2) = N3.frac (2227203503719613122729) (356348193201811199281321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082P05LogH3 = N3.frac (12632843768176629098299792284225874090553993533535) (87999936115149385466035766673760842990881356993413) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082P05LogH4 = N3.frac (3939874956753399710199092) (35278471126979308728850779) := rfl
  have hInt19 : (356348193201811199281321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (35278471126979308728850779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12571419445021340780862252381965834712983050999059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2227203503719613122729 : Int) * (3939874956753399710199092 : Int) * (12571419445021340780862252381965834712983050999059 : Int) = (8774903307898331062505700322862768224420362068 : Int) * 356348193201811199281321 * 35278471126979308728850779 := rfl
  have hBridge23 : ((q11EdgeS000G034082P05LogY ^ 2) * q11EdgeS000G034082P05LogH4) = N3.frac (8774903307898331062505700322862768224420362068) (12571419445021340780862252381965834712983050999059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12571419445021340780862252381965834712983050999059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (87999936115149385466035766673760842990881356993413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12571419445021340780862252381965834712983050999059 + (8774903307898331062505700322862768224420362068 : Int) * 7) * (87999936115149385466035766673760842990881356993413 : Int) = (12632843768176629098299792284225874090553993533535 : Int) * 7 * 12571419445021340780862252381965834712983050999059 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G034082P05LogY ^ 2) * q11EdgeS000G034082P05LogH4)) = N3.frac (12632843768176629098299792284225874090553993533535) (87999936115149385466035766673760842990881356993413) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (87999936115149385466035766673760842990881356993413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (87999936115149385466035766673760842990881356993413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12632843768176629098299792284225874090553993533535 : Int) * 87999936115149385466035766673760842990881356993413 = (12632843768176629098299792284225874090553993533535 : Int) * 87999936115149385466035766673760842990881356993413 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G034082P05LogY ^ 2) * q11EdgeS000G034082P05LogH4)) = q11EdgeS000G034082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082P05LogY ^ 2) 3 2 q11EdgeS000G034082P05LogH4 q11EdgeS000G034082P05LogH3 q11EdgeS000G034082P05LogH4_exact hBridge32
theorem q11EdgeS000G034082P05LogH2_exact : hsum (q11EdgeS000G034082P05LogY ^ 2) 2 4 = q11EdgeS000G034082P05LogH2 := by
  have hBridge1 : q11EdgeS000G034082P05LogY = N3.frac (47193256973) (596949070861) := rfl
  have hInt2 : (596949070861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (596949070861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (356348193201811199281321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (47193256973 : Int) * (47193256973 : Int) * (356348193201811199281321 : Int) = (2227203503719613122729 : Int) * 596949070861 * 596949070861 := rfl
  have hBridge6 : (q11EdgeS000G034082P05LogY * q11EdgeS000G034082P05LogY) = N3.frac (2227203503719613122729) (356348193201811199281321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P05LogY ^ 2) = (q11EdgeS000G034082P05LogY * q11EdgeS000G034082P05LogY) := pow_two q11EdgeS000G034082P05LogY
  have hBridge8 : (q11EdgeS000G034082P05LogY ^ 2) = N3.frac (2227203503719613122729) (356348193201811199281321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082P05LogH2 = N3.frac (31499297806020423421977388901125411829203765695616280446241215834592023648) (156793091182541480399801189502140445159819262608301111426672234314654692865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082P05LogH3 = N3.frac (12632843768176629098299792284225874090553993533535) (87999936115149385466035766673760842990881356993413) := rfl
  have hInt19 : (356348193201811199281321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (87999936115149385466035766673760842990881356993413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (31358618236508296079960237900428089031963852521660222285334446862930938573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2227203503719613122729 : Int) * (12632843768176629098299792284225874090553993533535 : Int) * (31358618236508296079960237900428089031963852521660222285334446862930938573 : Int) = (28135913902425468403430200139464559447982634791211632181353794332217015 : Int) * 356348193201811199281321 * 87999936115149385466035766673760842990881356993413 := rfl
  have hBridge23 : ((q11EdgeS000G034082P05LogY ^ 2) * q11EdgeS000G034082P05LogH3) = N3.frac (28135913902425468403430200139464559447982634791211632181353794332217015) (31358618236508296079960237900428089031963852521660222285334446862930938573) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (31358618236508296079960237900428089031963852521660222285334446862930938573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (156793091182541480399801189502140445159819262608301111426672234314654692865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 31358618236508296079960237900428089031963852521660222285334446862930938573 + (28135913902425468403430200139464559447982634791211632181353794332217015 : Int) * 5) * (156793091182541480399801189502140445159819262608301111426672234314654692865 : Int) = (31499297806020423421977388901125411829203765695616280446241215834592023648 : Int) * 5 * 31358618236508296079960237900428089031963852521660222285334446862930938573 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G034082P05LogY ^ 2) * q11EdgeS000G034082P05LogH3)) = N3.frac (31499297806020423421977388901125411829203765695616280446241215834592023648) (156793091182541480399801189502140445159819262608301111426672234314654692865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (156793091182541480399801189502140445159819262608301111426672234314654692865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (156793091182541480399801189502140445159819262608301111426672234314654692865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (31499297806020423421977388901125411829203765695616280446241215834592023648 : Int) * 156793091182541480399801189502140445159819262608301111426672234314654692865 = (31499297806020423421977388901125411829203765695616280446241215834592023648 : Int) * 156793091182541480399801189502140445159819262608301111426672234314654692865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G034082P05LogY ^ 2) * q11EdgeS000G034082P05LogH3)) = q11EdgeS000G034082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082P05LogY ^ 2) 2 3 q11EdgeS000G034082P05LogH3 q11EdgeS000G034082P05LogH2 q11EdgeS000G034082P05LogH3_exact hBridge32
theorem q11EdgeS000G034082P05LogH1_exact : hsum (q11EdgeS000G034082P05LogY ^ 2) 1 5 = q11EdgeS000G034082P05LogH1 := by
  have hBridge1 : q11EdgeS000G034082P05LogY = N3.frac (47193256973) (596949070861) := rfl
  have hInt2 : (596949070861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (596949070861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (356348193201811199281321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (47193256973 : Int) * (47193256973 : Int) * (356348193201811199281321 : Int) = (2227203503719613122729 : Int) * 596949070861 * 596949070861 := rfl
  have hBridge6 : (q11EdgeS000G034082P05LogY * q11EdgeS000G034082P05LogY) = N3.frac (2227203503719613122729) (356348193201811199281321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P05LogY ^ 2) = (q11EdgeS000G034082P05LogY * q11EdgeS000G034082P05LogY) := pow_two q11EdgeS000G034082P05LogY
  have hBridge8 : (q11EdgeS000G034082P05LogY ^ 2) = N3.frac (2227203503719613122729) (356348193201811199281321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082P05LogH1 = N3.frac (18694466929580106695789027273016068627957767845783301302673211360094165345290137357919508689786947) (55872934749425491458588284669620946487522837173089092039868932127578994376125009412695367986474665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082P05LogH2 = N3.frac (31499297806020423421977388901125411829203765695616280446241215834592023648) (156793091182541480399801189502140445159819262608301111426672234314654692865) := rfl
  have hInt19 : (356348193201811199281321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (156793091182541480399801189502140445159819262608301111426672234314654692865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55872934749425491458588284669620946487522837173089092039868932127578994376125009412695367986474665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2227203503719613122729 : Int) * (31499297806020423421977388901125411829203765695616280446241215834592023648 : Int) * (55872934749425491458588284669620946487522837173089092039868932127578994376125009412695367986474665 : Int) = (70155346438276209592932383142419798783488788086937289383567317567833886581800887021052694295392 : Int) * 356348193201811199281321 * 156793091182541480399801189502140445159819262608301111426672234314654692865 := rfl
  have hBridge23 : ((q11EdgeS000G034082P05LogY ^ 2) * q11EdgeS000G034082P05LogH2) = N3.frac (70155346438276209592932383142419798783488788086937289383567317567833886581800887021052694295392) (55872934749425491458588284669620946487522837173089092039868932127578994376125009412695367986474665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55872934749425491458588284669620946487522837173089092039868932127578994376125009412695367986474665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (55872934749425491458588284669620946487522837173089092039868932127578994376125009412695367986474665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 55872934749425491458588284669620946487522837173089092039868932127578994376125009412695367986474665 + (70155346438276209592932383142419798783488788086937289383567317567833886581800887021052694295392 : Int) * 3) * (55872934749425491458588284669620946487522837173089092039868932127578994376125009412695367986474665 : Int) = (18694466929580106695789027273016068627957767845783301302673211360094165345290137357919508689786947 : Int) * 3 * 55872934749425491458588284669620946487522837173089092039868932127578994376125009412695367986474665 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G034082P05LogY ^ 2) * q11EdgeS000G034082P05LogH2)) = N3.frac (18694466929580106695789027273016068627957767845783301302673211360094165345290137357919508689786947) (55872934749425491458588284669620946487522837173089092039868932127578994376125009412695367986474665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (55872934749425491458588284669620946487522837173089092039868932127578994376125009412695367986474665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (55872934749425491458588284669620946487522837173089092039868932127578994376125009412695367986474665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18694466929580106695789027273016068627957767845783301302673211360094165345290137357919508689786947 : Int) * 55872934749425491458588284669620946487522837173089092039868932127578994376125009412695367986474665 = (18694466929580106695789027273016068627957767845783301302673211360094165345290137357919508689786947 : Int) * 55872934749425491458588284669620946487522837173089092039868932127578994376125009412695367986474665 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G034082P05LogY ^ 2) * q11EdgeS000G034082P05LogH2)) = q11EdgeS000G034082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082P05LogY ^ 2) 1 4 q11EdgeS000G034082P05LogH2 q11EdgeS000G034082P05LogH1 q11EdgeS000G034082P05LogH2_exact hBridge32
theorem q11EdgeS000G034082P05LogH0_exact : hsum (q11EdgeS000G034082P05LogY ^ 2) 0 6 = q11EdgeS000G034082P05LogH0 := by
  have hBridge1 : q11EdgeS000G034082P05LogY = N3.frac (47193256973) (596949070861) := rfl
  have hInt2 : (596949070861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (596949070861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (356348193201811199281321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (47193256973 : Int) * (47193256973 : Int) * (356348193201811199281321 : Int) = (2227203503719613122729 : Int) * 596949070861 * 596949070861 := rfl
  have hBridge6 : (q11EdgeS000G034082P05LogY * q11EdgeS000G034082P05LogY) = N3.frac (2227203503719613122729) (356348193201811199281321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P05LogY ^ 2) = (q11EdgeS000G034082P05LogY * q11EdgeS000G034082P05LogY) := pow_two q11EdgeS000G034082P05LogY
  have hBridge8 : (q11EdgeS000G034082P05LogY ^ 2) = N3.frac (2227203503719613122729) (356348193201811199281321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082P05LogH0 = N3.frac (19951855729086196890230346680065653204303481375233531765290924983611242050642758521739207626621087349004848921376747450828) (19910219346840465638553422442054115534929496990567782773017270195260321567953615123644681041798497121115886544096374232465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082P05LogH1 = N3.frac (18694466929580106695789027273016068627957767845783301302673211360094165345290137357919508689786947) (55872934749425491458588284669620946487522837173089092039868932127578994376125009412695367986474665) := rfl
  have hInt19 : (356348193201811199281321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (55872934749425491458588284669620946487522837173089092039868932127578994376125009412695367986474665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19910219346840465638553422442054115534929496990567782773017270195260321567953615123644681041798497121115886544096374232465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2227203503719613122729 : Int) * (18694466929580106695789027273016068627957767845783301302673211360094165345290137357919508689786947 : Int) * (19910219346840465638553422442054115534929496990567782773017270195260321567953615123644681041798497121115886544096374232465 : Int) = (41636382245731251676924238011537669373984384665748992273654788350920482689143398094526584822590227888962377280373218363 : Int) * 356348193201811199281321 * 55872934749425491458588284669620946487522837173089092039868932127578994376125009412695367986474665 := rfl
  have hBridge23 : ((q11EdgeS000G034082P05LogY ^ 2) * q11EdgeS000G034082P05LogH1) = N3.frac (41636382245731251676924238011537669373984384665748992273654788350920482689143398094526584822590227888962377280373218363) (19910219346840465638553422442054115534929496990567782773017270195260321567953615123644681041798497121115886544096374232465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19910219346840465638553422442054115534929496990567782773017270195260321567953615123644681041798497121115886544096374232465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19910219346840465638553422442054115534929496990567782773017270195260321567953615123644681041798497121115886544096374232465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19910219346840465638553422442054115534929496990567782773017270195260321567953615123644681041798497121115886544096374232465 + (41636382245731251676924238011537669373984384665748992273654788350920482689143398094526584822590227888962377280373218363 : Int) * 1) * (19910219346840465638553422442054115534929496990567782773017270195260321567953615123644681041798497121115886544096374232465 : Int) = (19951855729086196890230346680065653204303481375233531765290924983611242050642758521739207626621087349004848921376747450828 : Int) * 1 * 19910219346840465638553422442054115534929496990567782773017270195260321567953615123644681041798497121115886544096374232465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G034082P05LogY ^ 2) * q11EdgeS000G034082P05LogH1)) = N3.frac (19951855729086196890230346680065653204303481375233531765290924983611242050642758521739207626621087349004848921376747450828) (19910219346840465638553422442054115534929496990567782773017270195260321567953615123644681041798497121115886544096374232465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19910219346840465638553422442054115534929496990567782773017270195260321567953615123644681041798497121115886544096374232465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19910219346840465638553422442054115534929496990567782773017270195260321567953615123644681041798497121115886544096374232465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19951855729086196890230346680065653204303481375233531765290924983611242050642758521739207626621087349004848921376747450828 : Int) * 19910219346840465638553422442054115534929496990567782773017270195260321567953615123644681041798497121115886544096374232465 = (19951855729086196890230346680065653204303481375233531765290924983611242050642758521739207626621087349004848921376747450828 : Int) * 19910219346840465638553422442054115534929496990567782773017270195260321567953615123644681041798497121115886544096374232465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G034082P05LogY ^ 2) * q11EdgeS000G034082P05LogH1)) = q11EdgeS000G034082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082P05LogY ^ 2) 0 5 q11EdgeS000G034082P05LogH1 q11EdgeS000G034082P05LogH0 q11EdgeS000G034082P05LogH1_exact hBridge32
theorem q11EdgeS000G034082P05LogP0_exact : (q11EdgeS000G034082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G034082P05LogP0 := by
  have hBridge1 : q11EdgeS000G034082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G034082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G034082P05LogP1_exact : (q11EdgeS000G034082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G034082P05LogP1 := by
  have hBridge1 : q11EdgeS000G034082P05LogP1 = N3.frac (2227203503719613122729) (356348193201811199281321) := rfl
  have hBridge2 : q11EdgeS000G034082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G034082P05LogY = N3.frac (47193256973) (596949070861) := rfl
  have hInt4 : (596949070861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (596949070861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (356348193201811199281321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (47193256973 : Int) * (47193256973 : Int) * (356348193201811199281321 : Int) = (2227203503719613122729 : Int) * 596949070861 * 596949070861 := rfl
  have hBridge8 : (q11EdgeS000G034082P05LogY * q11EdgeS000G034082P05LogY) = N3.frac (2227203503719613122729) (356348193201811199281321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P05LogY ^ 2) = (q11EdgeS000G034082P05LogY * q11EdgeS000G034082P05LogY) := pow_two q11EdgeS000G034082P05LogY
  have hBridge10 : (q11EdgeS000G034082P05LogY ^ 2) = N3.frac (2227203503719613122729) (356348193201811199281321) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (356348193201811199281321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (356348193201811199281321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2227203503719613122729 : Int) * (356348193201811199281321 : Int) = (2227203503719613122729 : Int) * 1 * 356348193201811199281321 := rfl
  have hBridge15 : (q11EdgeS000G034082P05LogP0 * (q11EdgeS000G034082P05LogY ^ 2)) = N3.frac (2227203503719613122729) (356348193201811199281321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (356348193201811199281321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (356348193201811199281321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2227203503719613122729 : Int) * 356348193201811199281321 = (2227203503719613122729 : Int) * 356348193201811199281321 := rfl
  have hBridge19 : (q11EdgeS000G034082P05LogP0 * (q11EdgeS000G034082P05LogY ^ 2)) = q11EdgeS000G034082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P05LogY ^ 2) 0 q11EdgeS000G034082P05LogP0 q11EdgeS000G034082P05LogP1 q11EdgeS000G034082P05LogP0_exact hBridge19
theorem q11EdgeS000G034082P05LogP2_exact : (q11EdgeS000G034082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G034082P05LogP2 := by
  have hBridge1 : q11EdgeS000G034082P05LogP2 = N3.frac (4960435446980920745011438485777782816407441) (126984034798195361422851034161271057706899505041) := rfl
  have hBridge2 : q11EdgeS000G034082P05LogP1 = N3.frac (2227203503719613122729) (356348193201811199281321) := rfl
  have hBridge3 : q11EdgeS000G034082P05LogY = N3.frac (47193256973) (596949070861) := rfl
  have hInt4 : (596949070861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (596949070861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (356348193201811199281321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (47193256973 : Int) * (47193256973 : Int) * (356348193201811199281321 : Int) = (2227203503719613122729 : Int) * 596949070861 * 596949070861 := rfl
  have hBridge8 : (q11EdgeS000G034082P05LogY * q11EdgeS000G034082P05LogY) = N3.frac (2227203503719613122729) (356348193201811199281321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P05LogY ^ 2) = (q11EdgeS000G034082P05LogY * q11EdgeS000G034082P05LogY) := pow_two q11EdgeS000G034082P05LogY
  have hBridge10 : (q11EdgeS000G034082P05LogY ^ 2) = N3.frac (2227203503719613122729) (356348193201811199281321) := hBridge9.trans hBridge8
  have hInt11 : (356348193201811199281321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (356348193201811199281321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (126984034798195361422851034161271057706899505041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2227203503719613122729 : Int) * (2227203503719613122729 : Int) * (126984034798195361422851034161271057706899505041 : Int) = (4960435446980920745011438485777782816407441 : Int) * 356348193201811199281321 * 356348193201811199281321 := rfl
  have hBridge15 : (q11EdgeS000G034082P05LogP1 * (q11EdgeS000G034082P05LogY ^ 2)) = N3.frac (4960435446980920745011438485777782816407441) (126984034798195361422851034161271057706899505041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (126984034798195361422851034161271057706899505041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (126984034798195361422851034161271057706899505041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4960435446980920745011438485777782816407441 : Int) * 126984034798195361422851034161271057706899505041 = (4960435446980920745011438485777782816407441 : Int) * 126984034798195361422851034161271057706899505041 := rfl
  have hBridge19 : (q11EdgeS000G034082P05LogP1 * (q11EdgeS000G034082P05LogY ^ 2)) = q11EdgeS000G034082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P05LogY ^ 2) 1 q11EdgeS000G034082P05LogP1 q11EdgeS000G034082P05LogP2 q11EdgeS000G034082P05LogP1_exact hBridge19
theorem q11EdgeS000G034082P05LogP3_exact : (q11EdgeS000G034082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G034082P05LogP3 := by
  have hBridge1 : q11EdgeS000G034082P05LogP3 = N3.frac (11047899207490871899552408863194631965850700017350738115201826489) (45250531365812837056219679509997242470366309555065255822993429816639161) := rfl
  have hBridge2 : q11EdgeS000G034082P05LogP2 = N3.frac (4960435446980920745011438485777782816407441) (126984034798195361422851034161271057706899505041) := rfl
  have hBridge3 : q11EdgeS000G034082P05LogY = N3.frac (47193256973) (596949070861) := rfl
  have hInt4 : (596949070861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (596949070861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (356348193201811199281321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (47193256973 : Int) * (47193256973 : Int) * (356348193201811199281321 : Int) = (2227203503719613122729 : Int) * 596949070861 * 596949070861 := rfl
  have hBridge8 : (q11EdgeS000G034082P05LogY * q11EdgeS000G034082P05LogY) = N3.frac (2227203503719613122729) (356348193201811199281321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P05LogY ^ 2) = (q11EdgeS000G034082P05LogY * q11EdgeS000G034082P05LogY) := pow_two q11EdgeS000G034082P05LogY
  have hBridge10 : (q11EdgeS000G034082P05LogY ^ 2) = N3.frac (2227203503719613122729) (356348193201811199281321) := hBridge9.trans hBridge8
  have hInt11 : (126984034798195361422851034161271057706899505041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (356348193201811199281321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (45250531365812837056219679509997242470366309555065255822993429816639161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4960435446980920745011438485777782816407441 : Int) * (2227203503719613122729 : Int) * (45250531365812837056219679509997242470366309555065255822993429816639161 : Int) = (11047899207490871899552408863194631965850700017350738115201826489 : Int) * 126984034798195361422851034161271057706899505041 * 356348193201811199281321 := rfl
  have hBridge15 : (q11EdgeS000G034082P05LogP2 * (q11EdgeS000G034082P05LogY ^ 2)) = N3.frac (11047899207490871899552408863194631965850700017350738115201826489) (45250531365812837056219679509997242470366309555065255822993429816639161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (45250531365812837056219679509997242470366309555065255822993429816639161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (45250531365812837056219679509997242470366309555065255822993429816639161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11047899207490871899552408863194631965850700017350738115201826489 : Int) * 45250531365812837056219679509997242470366309555065255822993429816639161 = (11047899207490871899552408863194631965850700017350738115201826489 : Int) * 45250531365812837056219679509997242470366309555065255822993429816639161 := rfl
  have hBridge19 : (q11EdgeS000G034082P05LogP2 * (q11EdgeS000G034082P05LogY ^ 2)) = q11EdgeS000G034082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P05LogY ^ 2) 2 q11EdgeS000G034082P05LogP2 q11EdgeS000G034082P05LogP3 q11EdgeS000G034082P05LogP2_exact hBridge19
theorem q11EdgeS000G034082P05LogP4_exact : (q11EdgeS000G034082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G034082P05LogP4 := by
  have hBridge1 : q11EdgeS000G034082P05LogP4 = N3.frac (24605919823664806983505139788595157044576121517501431038289504645032461072833720168481) (16124945093629290464239043194695799852098942907096419059125232937252235029184706901210784411681) := rfl
  have hBridge2 : q11EdgeS000G034082P05LogP3 = N3.frac (11047899207490871899552408863194631965850700017350738115201826489) (45250531365812837056219679509997242470366309555065255822993429816639161) := rfl
  have hBridge3 : q11EdgeS000G034082P05LogY = N3.frac (47193256973) (596949070861) := rfl
  have hInt4 : (596949070861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (596949070861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (356348193201811199281321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (47193256973 : Int) * (47193256973 : Int) * (356348193201811199281321 : Int) = (2227203503719613122729 : Int) * 596949070861 * 596949070861 := rfl
  have hBridge8 : (q11EdgeS000G034082P05LogY * q11EdgeS000G034082P05LogY) = N3.frac (2227203503719613122729) (356348193201811199281321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P05LogY ^ 2) = (q11EdgeS000G034082P05LogY * q11EdgeS000G034082P05LogY) := pow_two q11EdgeS000G034082P05LogY
  have hBridge10 : (q11EdgeS000G034082P05LogY ^ 2) = N3.frac (2227203503719613122729) (356348193201811199281321) := hBridge9.trans hBridge8
  have hInt11 : (45250531365812837056219679509997242470366309555065255822993429816639161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (356348193201811199281321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16124945093629290464239043194695799852098942907096419059125232937252235029184706901210784411681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11047899207490871899552408863194631965850700017350738115201826489 : Int) * (2227203503719613122729 : Int) * (16124945093629290464239043194695799852098942907096419059125232937252235029184706901210784411681 : Int) = (24605919823664806983505139788595157044576121517501431038289504645032461072833720168481 : Int) * 45250531365812837056219679509997242470366309555065255822993429816639161 * 356348193201811199281321 := rfl
  have hBridge15 : (q11EdgeS000G034082P05LogP3 * (q11EdgeS000G034082P05LogY ^ 2)) = N3.frac (24605919823664806983505139788595157044576121517501431038289504645032461072833720168481) (16124945093629290464239043194695799852098942907096419059125232937252235029184706901210784411681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16124945093629290464239043194695799852098942907096419059125232937252235029184706901210784411681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16124945093629290464239043194695799852098942907096419059125232937252235029184706901210784411681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24605919823664806983505139788595157044576121517501431038289504645032461072833720168481 : Int) * 16124945093629290464239043194695799852098942907096419059125232937252235029184706901210784411681 = (24605919823664806983505139788595157044576121517501431038289504645032461072833720168481 : Int) * 16124945093629290464239043194695799852098942907096419059125232937252235029184706901210784411681 := rfl
  have hBridge19 : (q11EdgeS000G034082P05LogP3 * (q11EdgeS000G034082P05LogY ^ 2)) = q11EdgeS000G034082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P05LogY ^ 2) 3 q11EdgeS000G034082P05LogP3 q11EdgeS000G034082P05LogP4 q11EdgeS000G034082P05LogP3_exact hBridge19
theorem q11EdgeS000G034082P05LogP5_exact : (q11EdgeS000G034082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G034082P05LogP5 := by
  have hBridge1 : q11EdgeS000G034082P05LogP5 = N3.frac (54802390843510143213408347342042993655807692854746448473347886888740824054484759685956640268353760410504649) (5746095049593207976494494211271029014409667241145103253396037574389703194214607539291394240057286326440371296997510601) := rfl
  have hBridge2 : q11EdgeS000G034082P05LogP4 = N3.frac (24605919823664806983505139788595157044576121517501431038289504645032461072833720168481) (16124945093629290464239043194695799852098942907096419059125232937252235029184706901210784411681) := rfl
  have hBridge3 : q11EdgeS000G034082P05LogY = N3.frac (47193256973) (596949070861) := rfl
  have hInt4 : (596949070861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (596949070861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (356348193201811199281321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (47193256973 : Int) * (47193256973 : Int) * (356348193201811199281321 : Int) = (2227203503719613122729 : Int) * 596949070861 * 596949070861 := rfl
  have hBridge8 : (q11EdgeS000G034082P05LogY * q11EdgeS000G034082P05LogY) = N3.frac (2227203503719613122729) (356348193201811199281321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P05LogY ^ 2) = (q11EdgeS000G034082P05LogY * q11EdgeS000G034082P05LogY) := pow_two q11EdgeS000G034082P05LogY
  have hBridge10 : (q11EdgeS000G034082P05LogY ^ 2) = N3.frac (2227203503719613122729) (356348193201811199281321) := hBridge9.trans hBridge8
  have hInt11 : (16124945093629290464239043194695799852098942907096419059125232937252235029184706901210784411681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (356348193201811199281321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5746095049593207976494494211271029014409667241145103253396037574389703194214607539291394240057286326440371296997510601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24605919823664806983505139788595157044576121517501431038289504645032461072833720168481 : Int) * (2227203503719613122729 : Int) * (5746095049593207976494494211271029014409667241145103253396037574389703194214607539291394240057286326440371296997510601 : Int) = (54802390843510143213408347342042993655807692854746448473347886888740824054484759685956640268353760410504649 : Int) * 16124945093629290464239043194695799852098942907096419059125232937252235029184706901210784411681 * 356348193201811199281321 := rfl
  have hBridge15 : (q11EdgeS000G034082P05LogP4 * (q11EdgeS000G034082P05LogY ^ 2)) = N3.frac (54802390843510143213408347342042993655807692854746448473347886888740824054484759685956640268353760410504649) (5746095049593207976494494211271029014409667241145103253396037574389703194214607539291394240057286326440371296997510601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5746095049593207976494494211271029014409667241145103253396037574389703194214607539291394240057286326440371296997510601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5746095049593207976494494211271029014409667241145103253396037574389703194214607539291394240057286326440371296997510601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (54802390843510143213408347342042993655807692854746448473347886888740824054484759685956640268353760410504649 : Int) * 5746095049593207976494494211271029014409667241145103253396037574389703194214607539291394240057286326440371296997510601 = (54802390843510143213408347342042993655807692854746448473347886888740824054484759685956640268353760410504649 : Int) * 5746095049593207976494494211271029014409667241145103253396037574389703194214607539291394240057286326440371296997510601 := rfl
  have hBridge19 : (q11EdgeS000G034082P05LogP4 * (q11EdgeS000G034082P05LogY ^ 2)) = q11EdgeS000G034082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P05LogY ^ 2) 4 q11EdgeS000G034082P05LogP4 q11EdgeS000G034082P05LogP5 q11EdgeS000G034082P05LogP4_exact hBridge19
theorem q11EdgeS000G034082P05LogP6_exact : (q11EdgeS000G034082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G034082P05LogP6 := by
  have hBridge1 : q11EdgeS000G034082P05LogP6 = N3.frac (122056076898877435388848238291025682141064315555670669878554408211679502206435380221268345866538742500702030335658590401662067121) (2047610588888411380639866456074719977366029168484133171635356521486710568149967832174130341013505688439283535166521808257478401045657278783921) := rfl
  have hBridge2 : q11EdgeS000G034082P05LogP5 = N3.frac (54802390843510143213408347342042993655807692854746448473347886888740824054484759685956640268353760410504649) (5746095049593207976494494211271029014409667241145103253396037574389703194214607539291394240057286326440371296997510601) := rfl
  have hBridge3 : q11EdgeS000G034082P05LogY = N3.frac (47193256973) (596949070861) := rfl
  have hInt4 : (596949070861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (596949070861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (356348193201811199281321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (47193256973 : Int) * (47193256973 : Int) * (356348193201811199281321 : Int) = (2227203503719613122729 : Int) * 596949070861 * 596949070861 := rfl
  have hBridge8 : (q11EdgeS000G034082P05LogY * q11EdgeS000G034082P05LogY) = N3.frac (2227203503719613122729) (356348193201811199281321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P05LogY ^ 2) = (q11EdgeS000G034082P05LogY * q11EdgeS000G034082P05LogY) := pow_two q11EdgeS000G034082P05LogY
  have hBridge10 : (q11EdgeS000G034082P05LogY ^ 2) = N3.frac (2227203503719613122729) (356348193201811199281321) := hBridge9.trans hBridge8
  have hInt11 : (5746095049593207976494494211271029014409667241145103253396037574389703194214607539291394240057286326440371296997510601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (356348193201811199281321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2047610588888411380639866456074719977366029168484133171635356521486710568149967832174130341013505688439283535166521808257478401045657278783921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (54802390843510143213408347342042993655807692854746448473347886888740824054484759685956640268353760410504649 : Int) * (2227203503719613122729 : Int) * (2047610588888411380639866456074719977366029168484133171635356521486710568149967832174130341013505688439283535166521808257478401045657278783921 : Int) = (122056076898877435388848238291025682141064315555670669878554408211679502206435380221268345866538742500702030335658590401662067121 : Int) * 5746095049593207976494494211271029014409667241145103253396037574389703194214607539291394240057286326440371296997510601 * 356348193201811199281321 := rfl
  have hBridge15 : (q11EdgeS000G034082P05LogP5 * (q11EdgeS000G034082P05LogY ^ 2)) = N3.frac (122056076898877435388848238291025682141064315555670669878554408211679502206435380221268345866538742500702030335658590401662067121) (2047610588888411380639866456074719977366029168484133171635356521486710568149967832174130341013505688439283535166521808257478401045657278783921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2047610588888411380639866456074719977366029168484133171635356521486710568149967832174130341013505688439283535166521808257478401045657278783921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2047610588888411380639866456074719977366029168484133171635356521486710568149967832174130341013505688439283535166521808257478401045657278783921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (122056076898877435388848238291025682141064315555670669878554408211679502206435380221268345866538742500702030335658590401662067121 : Int) * 2047610588888411380639866456074719977366029168484133171635356521486710568149967832174130341013505688439283535166521808257478401045657278783921 = (122056076898877435388848238291025682141064315555670669878554408211679502206435380221268345866538742500702030335658590401662067121 : Int) * 2047610588888411380639866456074719977366029168484133171635356521486710568149967832174130341013505688439283535166521808257478401045657278783921 := rfl
  have hBridge19 : (q11EdgeS000G034082P05LogP5 * (q11EdgeS000G034082P05LogY ^ 2)) = q11EdgeS000G034082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P05LogY ^ 2) 5 q11EdgeS000G034082P05LogP5 q11EdgeS000G034082P05LogP6 q11EdgeS000G034082P05LogP5_exact hBridge19
def q11EdgeS000G034082P05LogPositive : QI := ⟨((468168028713 : Rat) / 549755813888), ((234084014357 : Rat) / 274877906944)⟩
theorem q11EdgeS000G034082P05LogPositive_exact : logPos q11EdgeS000G034082P05LogArgument q11EdgeS000G034082P05LogK = q11EdgeS000G034082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G034082P05LogArgument q11EdgeS000G034082P05LogK q11EdgeS000G034082P05LogDown q11EdgeS000G034082P05LogUp q11EdgeS000G034082P05LogY q11EdgeS000G034082P05LogH0 q11EdgeS000G034082P05LogP6 q11EdgeS000G034082P05LogPositive
    q11EdgeS000G034082P05LogDown_exact q11EdgeS000G034082P05LogUp_exact q11EdgeS000G034082P05LogY_exact q11EdgeS000G034082P05LogH0_exact q11EdgeS000G034082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082P05LogDown = N3.frac (322071163917) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G034082P05LogUp = N3.frac (1288284655669) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G034082P05LogY = N3.frac (47193256973) (596949070861) := rfl
  have hBridge7 : q11EdgeS000G034082P05LogH0 = N3.frac (19951855729086196890230346680065653204303481375233531765290924983611242050642758521739207626621087349004848921376747450828) (19910219346840465638553422442054115534929496990567782773017270195260321567953615123644681041798497121115886544096374232465) := rfl
  have hBridge8 : q11EdgeS000G034082P05LogP6 = N3.frac (122056076898877435388848238291025682141064315555670669878554408211679502206435380221268345866538742500702030335658590401662067121) (2047610588888411380639866456074719977366029168484133171635356521486710568149967832174130341013505688439283535166521808257478401045657278783921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (322071163917 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 322071163916 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G034082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (596949070861 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 596949070860 rfl
  have hInt15 : (0 : Int) * 596949070861 ≤ (47193256973 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47193256973 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G034082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (596949070861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19910219346840465638553422442054115534929496990567782773017270195260321567953615123644681041798497121115886544096374232465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (11885386939735122258931062586895829880857309219661533607193541504567237006009989221205689979806314360836311856004622902908923771702365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (47193256973 : Int) * (19951855729086196890230346680065653204303481375233531765290924983611242050642758521739207626621087349004848921376747450828 : Int) * (11885386939735122258931062586895829880857309219661533607193541504567237006009989221205689979806314360836311856004622902908923771702365 : Int) = (941593054510987160307914224035215788181795066019915502485732944856431159627687182738024032412530410962265170969574715393848485623644 : Int) * 596949070861 * 19910219346840465638553422442054115534929496990567782773017270195260321567953615123644681041798497121115886544096374232465 := rfl
  have hBridge21 : (q11EdgeS000G034082P05LogY * q11EdgeS000G034082P05LogH0) = N3.frac (941593054510987160307914224035215788181795066019915502485732944856431159627687182738024032412530410962265170969574715393848485623644) (11885386939735122258931062586895829880857309219661533607193541504567237006009989221205689979806314360836311856004622902908923771702365) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (11885386939735122258931062586895829880857309219661533607193541504567237006009989221205689979806314360836311856004622902908923771702365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (11885386939735122258931062586895829880857309219661533607193541504567237006009989221205689979806314360836311856004622902908923771702365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (941593054510987160307914224035215788181795066019915502485732944856431159627687182738024032412530410962265170969574715393848485623644 : Int) * (11885386939735122258931062586895829880857309219661533607193541504567237006009989221205689979806314360836311856004622902908923771702365 : Int) = (1883186109021974320615828448070431576363590132039831004971465889712862319255374365476048064825060821924530341939149430787696971247288 : Int) * 1 * 11885386939735122258931062586895829880857309219661533607193541504567237006009989221205689979806314360836311856004622902908923771702365 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G034082P05LogY * q11EdgeS000G034082P05LogH0)) = N3.frac (1883186109021974320615828448070431576363590132039831004971465889712862319255374365476048064825060821924530341939149430787696971247288) (11885386939735122258931062586895829880857309219661533607193541504567237006009989221205689979806314360836311856004622902908923771702365) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (596949070861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2047610588888411380639866456074719977366029168484133171635356521486710568149967832174130341013505688439283535166521808257478401045657278783921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1222319238522082224483306484608924959679406062231627720628715115397968856016352717123385488628721301766168455530190612352395328958981043409103288936425981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (47193256973 : Int) * (122056076898877435388848238291025682141064315555670669878554408211679502206435380221268345866538742500702030335658590401662067121 : Int) * (1222319238522082224483306484608924959679406062231627720628715115397968856016352717123385488628721301766168455530190612352395328958981043409103288936425981 : Int) = (5760223802204971743537119088166713377025865079739127210937668888495732127545025393101278646470205236895907550533577302020589219947727284733 : Int) * 596949070861 * 2047610588888411380639866456074719977366029168484133171635356521486710568149967832174130341013505688439283535166521808257478401045657278783921 := rfl
  have hBridge31 : (q11EdgeS000G034082P05LogY * q11EdgeS000G034082P05LogP6) = N3.frac (5760223802204971743537119088166713377025865079739127210937668888495732127545025393101278646470205236895907550533577302020589219947727284733) (1222319238522082224483306484608924959679406062231627720628715115397968856016352717123385488628721301766168455530190612352395328958981043409103288936425981) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (596949070861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (596949070861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (356348193201811199281321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (47193256973 : Int) * (47193256973 : Int) * (356348193201811199281321 : Int) = (2227203503719613122729 : Int) * 596949070861 * 596949070861 := rfl
  have hBridge36 : (q11EdgeS000G034082P05LogY * q11EdgeS000G034082P05LogY) = N3.frac (2227203503719613122729) (356348193201811199281321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G034082P05LogY ^ 2) = (q11EdgeS000G034082P05LogY * q11EdgeS000G034082P05LogY) := pow_two q11EdgeS000G034082P05LogY
  have hBridge38 : (q11EdgeS000G034082P05LogY ^ 2) = N3.frac (2227203503719613122729) (356348193201811199281321) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (356348193201811199281321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (356348193201811199281321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 356348193201811199281321 - (2227203503719613122729 : Int) * 1) * (356348193201811199281321 : Int) = (354120989698091586158592 : Int) * 1 * 356348193201811199281321 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G034082P05LogY ^ 2)) = N3.frac (354120989698091586158592) (356348193201811199281321) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1222319238522082224483306484608924959679406062231627720628715115397968856016352717123385488628721301766168455530190612352395328958981043409103288936425981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (356348193201811199281321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1214679649651882687802853439907650901190392578597464361196819392442280035000826316406473554576601220981531997636081641562130521919755114631435192381734912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (354120989698091586158592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (5760223802204971743537119088166713377025865079739127210937668888495732127545025393101278646470205236895907550533577302020589219947727284733 : Int) * 356348193201811199281321 * (1214679649651882687802853439907650901190392578597464361196819392442280035000826316406473554576601220981531997636081641562130521919755114631435192381734912 : Int) = (5760223802204971743537119088166713377025865079739127210937668888495732127545025393101278646470205236895907550533577302020589219947727284733 : Int) * 1222319238522082224483306484608924959679406062231627720628715115397968856016352717123385488628721301766168455530190612352395328958981043409103288936425981 * (354120989698091586158592 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G034082P05LogY * q11EdgeS000G034082P05LogP6) / ((1 : Rat) - (q11EdgeS000G034082P05LogY ^ 2))) = N3.frac (5760223802204971743537119088166713377025865079739127210937668888495732127545025393101278646470205236895907550533577302020589219947727284733) (1214679649651882687802853439907650901190392578597464361196819392442280035000826316406473554576601220981531997636081641562130521919755114631435192381734912) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1214679649651882687802853439907650901190392578597464361196819392442280035000826316406473554576601220981531997636081641562130521919755114631435192381734912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (607339824825941343901426719953825450595196289298732180598409696221140017500413158203236777288300610490765998818040820781065260959877557315717596190867456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (5760223802204971743537119088166713377025865079739127210937668888495732127545025393101278646470205236895907550533577302020589219947727284733 : Int) * (607339824825941343901426719953825450595196289298732180598409696221140017500413158203236777288300610490765998818040820781065260959877557315717596190867456 : Int) = (5760223802204971743537119088166713377025865079739127210937668888495732127545025393101278646470205236895907550533577302020589219947727284733 : Int) * 1 * 1214679649651882687802853439907650901190392578597464361196819392442280035000826316406473554576601220981531997636081641562130521919755114631435192381734912 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G034082P05LogY * q11EdgeS000G034082P05LogP6) / ((1 : Rat) - (q11EdgeS000G034082P05LogY ^ 2)))) = N3.frac (5760223802204971743537119088166713377025865079739127210937668888495732127545025393101278646470205236895907550533577302020589219947727284733) (607339824825941343901426719953825450595196289298732180598409696221140017500413158203236777288300610490765998818040820781065260959877557315717596190867456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS000G034082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G034082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS000G034082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G034082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1288284655669 : Int) * 274877906944 - (322071163917 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS000G034082P05LogUp - q11EdgeS000G034082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1288284655668 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (322071163917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1288284655668 : Int) = (1 : Int) * 1099511627776 * (322071163917 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G034082P05LogUp - q11EdgeS000G034082P05LogDown) / q11EdgeS000G034082P05LogDown) = N3.frac (1) (1288284655668) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (11885386939735122258931062586895829880857309219661533607193541504567237006009989221205689979806314360836311856004622902908923771702365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (607339824825941343901426719953825450595196289298732180598409696221140017500413158203236777288300610490765998818040820781065260959877557315717596190867456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (701477497673962252206147861546668395437451714140035668591163199135416720212977197724738477767987205116834728634837148002130376408658578699653823600451911680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1883186109021974320615828448070431576363590132039831004971465889712862319255374365476048064825060821924530341939149430787696971247288 : Int) * 607339824825941343901426719953825450595196289298732180598409696221140017500413158203236777288300610490765998818040820781065260959877557315717596190867456 - (5760223802204971743537119088166713377025865079739127210937668888495732127545025393101278646470205236895907550533577302020589219947727284733 : Int) * 11885386939735122258931062586895829880857309219661533607193541504567237006009989221205689979806314360836311856004622902908923771702365) * (701477497673962252206147861546668395437451714140035668591163199135416720212977197724738477767987205116834728634837148002130376408658578699653823600451911680 : Int) = (111145954785419971446184698727140464785989041651567897686107725524379553150856249645657766709279804723263744324367181698346560069680896986239313072122449801 : Int) * 11885386939735122258931062586895829880857309219661533607193541504567237006009989221205689979806314360836311856004622902908923771702365 * 607339824825941343901426719953825450595196289298732180598409696221140017500413158203236777288300610490765998818040820781065260959877557315717596190867456 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G034082P05LogY * q11EdgeS000G034082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G034082P05LogY * q11EdgeS000G034082P05LogP6) / ((1 : Rat) - (q11EdgeS000G034082P05LogY ^ 2))))) = N3.frac (111145954785419971446184698727140464785989041651567897686107725524379553150856249645657766709279804723263744324367181698346560069680896986239313072122449801) (701477497673962252206147861546668395437451714140035668591163199135416720212977197724738477767987205116834728634837148002130376408658578699653823600451911680) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G034082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (701477497673962252206147861546668395437451714140035668591163199135416720212977197724738477767987205116834728634837148002130376408658578699653823600451911680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (66898107306858277531256471781412925285096331991199080332866973794500038167283744595025871063994141112979386199458803940022504464021547193494207725568000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((111145954785419971446184698727140464785989041651567897686107725524379553150856249645657766709279804723263744324367181698346560069680896986239313072122449801 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 701477497673962252206147861546668395437451714140035668591163199135416720212977197724738477767987205116834728634837148002130376408658578699653823600451911680) * (66898107306858277531256471781412925285096331991199080332866973794500038167283744595025871063994141112979386199458803940022504464021547193494207725568000000000000000000000 : Int) = (56969938709676027343123870727271438282202308136236053239214551586300605478587617486548756974258146815803573428164755664477441912950500048449843689430450904306721216839481 : Int) * 701477497673962252206147861546668395437451714140035668591163199135416720212977197724738477767987205116834728634837148002130376408658578699653823600451911680 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G034082P05LogY * q11EdgeS000G034082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G034082P05LogY * q11EdgeS000G034082P05LogP6) / ((1 : Rat) - (q11EdgeS000G034082P05LogY ^ 2))))) + ((q11EdgeS000G034082P05LogK : Rat) * L2.lo)) = N3.frac (56969938709676027343123870727271438282202308136236053239214551586300605478587617486548756974258146815803573428164755664477441912950500048449843689430450904306721216839481) (66898107306858277531256471781412925285096331991199080332866973794500038167283744595025871063994141112979386199458803940022504464021547193494207725568000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (11885386939735122258931062586895829880857309219661533607193541504567237006009989221205689979806314360836311856004622902908923771702365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (607339824825941343901426719953825450595196289298732180598409696221140017500413158203236777288300610490765998818040820781065260959877557315717596190867456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (701477497673962252206147861546668395437451714140035668591163199135416720212977197724738477767987205116834728634837148002130376408658578699653823600451911680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1883186109021974320615828448070431576363590132039831004971465889712862319255374365476048064825060821924530341939149430787696971247288 : Int) * 607339824825941343901426719953825450595196289298732180598409696221140017500413158203236777288300610490765998818040820781065260959877557315717596190867456 + (5760223802204971743537119088166713377025865079739127210937668888495732127545025393101278646470205236895907550533577302020589219947727284733 : Int) * 11885386939735122258931062586895829880857309219661533607193541504567237006009989221205689979806314360836311856004622902908923771702365) * (701477497673962252206147861546668395437451714140035668591163199135416720212977197724738477767987205116834728634837148002130376408658578699653823600451911680 : Int) = (111145954785433277563167792211868035531082706759468827434441922908236819165988674786872395717937868676937090498464411244788292633248564547337392322150183031 : Int) * 11885386939735122258931062586895829880857309219661533607193541504567237006009989221205689979806314360836311856004622902908923771702365 * 607339824825941343901426719953825450595196289298732180598409696221140017500413158203236777288300610490765998818040820781065260959877557315717596190867456 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G034082P05LogY * q11EdgeS000G034082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G034082P05LogY * q11EdgeS000G034082P05LogP6) / ((1 : Rat) - (q11EdgeS000G034082P05LogY ^ 2))))) = N3.frac (111145954785433277563167792211868035531082706759468827434441922908236819165988674786872395717937868676937090498464411244788292633248564547337392322150183031) (701477497673962252206147861546668395437451714140035668591163199135416720212977197724738477767987205116834728634837148002130376408658578699653823600451911680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (701477497673962252206147861546668395437451714140035668591163199135416720212977197724738477767987205116834728634837148002130376408658578699653823600451911680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1288284655668 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (701477497673962252206147861546668395437451714140035668591163199135416720212977197724738477767987205116834728634837148002130376408658578699653823600451911680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((111145954785433277563167792211868035531082706759468827434441922908236819165988674786872395717937868676937090498464411244788292633248564547337392322150183031 : Int) * 1288284655668 + (1 : Int) * 701477497673962252206147861546668395437451714140035668591163199135416720212977197724738477767987205116834728634837148002130376408658578699653823600451911680) * (701477497673962252206147861546668395437451714140035668591163199135416720212977197724738477767987205116834728634837148002130376408658578699653823600451911680 : Int) = (111145954785977782610703449523917854813528005399437485776212648956579231657770380574327263548918038790562509384801340339516793076905166263241591019972636791 : Int) * 701477497673962252206147861546668395437451714140035668591163199135416720212977197724738477767987205116834728634837148002130376408658578699653823600451911680 * 1288284655668 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G034082P05LogY * q11EdgeS000G034082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G034082P05LogY * q11EdgeS000G034082P05LogP6) / ((1 : Rat) - (q11EdgeS000G034082P05LogY ^ 2))))) + ((q11EdgeS000G034082P05LogUp - q11EdgeS000G034082P05LogDown) / q11EdgeS000G034082P05LogDown)) = N3.frac (111145954785977782610703449523917854813528005399437485776212648956579231657770380574327263548918038790562509384801340339516793076905166263241591019972636791) (701477497673962252206147861546668395437451714140035668591163199135416720212977197724738477767987205116834728634837148002130376408658578699653823600451911680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G034082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (701477497673962252206147861546668395437451714140035668591163199135416720212977197724738477767987205116834728634837148002130376408658578699653823600451911680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (66898107306858277531256471781412925285096331991199080332866973794500038167283744595025871063994141112979386199458803940022504464021547193494207725568000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((111145954785977782610703449523917854813528005399437485776212648956579231657770380574327263548918038790562509384801340339516793076905166263241591019972636791 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 701477497673962252206147861546668395437451714140035668591163199135416720212977197724738477767987205116834728634837148002130376408658578699653823600451911680) * (66898107306858277531256471781412925285096331991199080332866973794500038167283744595025871063994141112979386199458803940022504464021547193494207725568000000000000000000000 : Int) = (56969938709729224361291388226665984054730490319446069154660105856695857150903719908099976300263244325666807331878186626685910134220022374442848328508481067947664155033799 : Int) * 701477497673962252206147861546668395437451714140035668591163199135416720212977197724738477767987205116834728634837148002130376408658578699653823600451911680 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G034082P05LogY * q11EdgeS000G034082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G034082P05LogY * q11EdgeS000G034082P05LogP6) / ((1 : Rat) - (q11EdgeS000G034082P05LogY ^ 2))))) + ((q11EdgeS000G034082P05LogUp - q11EdgeS000G034082P05LogDown) / q11EdgeS000G034082P05LogDown)) + ((q11EdgeS000G034082P05LogK : Rat) * L2.hi)) = N3.frac (56969938709729224361291388226665984054730490319446069154660105856695857150903719908099976300263244325666807331878186626685910134220022374442848328508481067947664155033799) (66898107306858277531256471781412925285096331991199080332866973794500038167283744595025871063994141112979386199458803940022504464021547193494207725568000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (66898107306858277531256471781412925285096331991199080332866973794500038167283744595025871063994141112979386199458803940022504464021547193494207725568000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (936336057426 : Int) * 66898107306858277531256471781412925285096331991199080332866973794500038167283744595025871063994141112979386199458803940022504464021547193494207725568000000000000000000000 ≤ (56969938709676027343123870727271438282202308136236053239214551586300605478587617486548756974258146815803573428164755664477441912950500048449843689430450904306721216839481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9679551493206312288814731492374535763888657672871160293476811455270742508404442624317701383164151068280568856721858584270839315292881932624783667966253904613216413024256 rfl
  have hInt114 : (56969938709676027343123870727271438282202308136236053239214551586300605478587617486548756974258146815803573428164755664477441912950500048449843689430450904306721216839481 : Int) * 1099511627776 < ((936336057426 : Int)+1) * 66898107306858277531256471781412925285096331991199080332866973794500038167283744595025871063994141112979386199458803940022504464021547193494207725568000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57218555813651965242441740289038389521207674318327920039390162339229295658879301970708169680829990044698817342736945355751665148728665260869424057601746095386783586975743 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G034082P05LogY * q11EdgeS000G034082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G034082P05LogY * q11EdgeS000G034082P05LogP6) / ((1 : Rat) - (q11EdgeS000G034082P05LogY ^ 2))))) + ((q11EdgeS000G034082P05LogK : Rat) * L2.lo))) = N3.frac (936336057426) 1099511627776 := root129_rdn_cert (936336057426 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (66898107306858277531256471781412925285096331991199080332866973794500038167283744595025871063994141112979386199458803940022504464021547193494207725568000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((936336057428 : Int)-1) * 66898107306858277531256471781412925285096331991199080332866973794500038167283744595025871063994141112979386199458803940022504464021547193494207725568000000000000000000000 < (56969938709729224361291388226665984054730490319446069154660105856695857150903719908099976300263244325666807331878186626685910134220022374442848328508481067947664155033799 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1272184224544645165820376519562625574318381740080236105441050790234633876837202122746200662498534562686510948893888463868172721813581040934901046879074678179962787201023 rfl
  have hInt118 : (56969938709729224361291388226665984054730490319446069154660105856695857150903719908099976300263244325666807331878186626685910134220022374442848328508481067947664155033799 : Int) * 1099511627776 ≤ (936336057428 : Int) * 66898107306858277531256471781412925285096331991199080332866973794500038167283744595025871063994141112979386199458803940022504464021547193494207725568000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 65625923082313632365436095261850299710777950251118844227425923004265404290446542472279670401495606550292875250564915476154331742207966152559306678688925321820037212798976 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G034082P05LogY * q11EdgeS000G034082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G034082P05LogY * q11EdgeS000G034082P05LogP6) / ((1 : Rat) - (q11EdgeS000G034082P05LogY ^ 2))))) + ((q11EdgeS000G034082P05LogUp - q11EdgeS000G034082P05LogDown) / q11EdgeS000G034082P05LogDown)) + ((q11EdgeS000G034082P05LogK : Rat) * L2.hi))) = N3.frac (936336057428) 1099511627776 := root129_rup_cert (936336057428 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G034082P05LogPositive.lo = N3.frac (468168028713) (549755813888) := rfl
  have hBridge121 : q11EdgeS000G034082P05LogPositive.hi = N3.frac (234084014357) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (936336057426 : Int) * 549755813888 = (468168028713 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G034082P05LogY * q11EdgeS000G034082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G034082P05LogY * q11EdgeS000G034082P05LogP6) / ((1 : Rat) - (q11EdgeS000G034082P05LogY ^ 2))))) + ((q11EdgeS000G034082P05LogK : Rat) * L2.lo))) = q11EdgeS000G034082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (936336057428 : Int) * 274877906944 = (234084014357 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G034082P05LogY * q11EdgeS000G034082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G034082P05LogY * q11EdgeS000G034082P05LogP6) / ((1 : Rat) - (q11EdgeS000G034082P05LogY ^ 2))))) + ((q11EdgeS000G034082P05LogUp - q11EdgeS000G034082P05LogDown) / q11EdgeS000G034082P05LogDown)) + ((q11EdgeS000G034082P05LogK : Rat) * L2.hi))) = q11EdgeS000G034082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G034082P05LogValue : QI := ⟨((468168028713 : Rat) / 549755813888), ((234084014357 : Rat) / 274877906944)⟩
theorem q11EdgeS000G034082P05LogValue_exact : logI q11EdgeS000G034082P05LogArgument = q11EdgeS000G034082P05LogValue := by
  refine q11LogI082_exact q11EdgeS000G034082P05LogArgument q11EdgeS000G034082P05LogK q11EdgeS000G034082P05LogPositive q11EdgeS000G034082P05LogValue q11EdgeS000G034082P05LogK_exact q11EdgeS000G034082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082P05LogArgument = N3.frac (916664239442551504498234318680482099714729) (391172473256798535086292954305769006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (391172473256798535086292954305769006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 391172473256798535086292954305769006249999 rfl
  have hInt7 : (0 : Int) * 391172473256798535086292954305769006250000 < (916664239442551504498234318680482099714729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 916664239442551504498234318680482099714728 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G034082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G034082P05LogPositive.lo = N3.frac (468168028713) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G034082P05LogPositive.hi = N3.frac (234084014357) (274877906944) := rfl
  have hBridge11 : q11EdgeS000G034082P05LogValue.lo = N3.frac (468168028713) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G034082P05LogValue.hi = N3.frac (234084014357) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (468168028713 : Int) * 549755813888 = (468168028713 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G034082P05LogPositive.lo = q11EdgeS000G034082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (234084014357 : Int) * 274877906944 = (234084014357 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS000G034082P05LogPositive.hi = q11EdgeS000G034082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G034082P05AtanMagnitude : Rat := ((956676141550955208973 : Rat) / 37881388962500000000)
def q11EdgeS000G034082P05AtanReduced : Rat := ((37881388962500000000 : Rat) / 956676141550955208973)
def q11EdgeS000G034082P05AtanRatio : Rat := ((37881388962500000000 : Rat) / 956676141550955208973)
def q11EdgeS000G034082P05AtanDown : Rat := ((43537228359 : Rat) / 1099511627776)
def q11EdgeS000G034082P05AtanUp : Rat := ((5442153545 : Rat) / 137438953472)
def q11EdgeS000G034082P05AtanIndex : Nat := 0
theorem q11EdgeS000G034082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G034082P05AtanArgument = q11EdgeS000G034082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS000G034082P05AtanArgument = N3.frac (956676141550955208973) (37881388962500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (37881388962500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37881388962499999999 rfl
  have hInt5 : (0 : Int) * 37881388962500000000 ≤ (956676141550955208973 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 956676141550955208973 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G034082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G034082P05AtanMagnitude = N3.frac (956676141550955208973) (37881388962500000000) := rfl
  have hInt8 : (37881388962500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (37881388962500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (956676141550955208973 : Int) * 37881388962500000000 = (956676141550955208973 : Int) * 37881388962500000000 := rfl
  have hBridge11 : q11EdgeS000G034082P05AtanArgument = q11EdgeS000G034082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G034082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS000G034082P05AtanMagnitude = q11EdgeS000G034082P05AtanReduced := by
  have hBridge1 : q11EdgeS000G034082P05AtanMagnitude = N3.frac (956676141550955208973) (37881388962500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (37881388962500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37881388962499999999 rfl
  have hInt5 : (1 : Int) * 37881388962500000000 < (956676141550955208973 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 918794752588455208972 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G034082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (37881388962500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (956676141550955208973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (956676141550955208973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 37881388962500000000 * (956676141550955208973 : Int) = (37881388962500000000 : Int) * 1 * (956676141550955208973 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G034082P05AtanMagnitude) = N3.frac (37881388962500000000) (956676141550955208973) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G034082P05AtanReduced = N3.frac (37881388962500000000) (956676141550955208973) := rfl
  have hInt14 : (956676141550955208973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (956676141550955208973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (37881388962500000000 : Int) * 956676141550955208973 = (37881388962500000000 : Int) * 956676141550955208973 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G034082P05AtanMagnitude) = q11EdgeS000G034082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G034082P05AtanIndex_exact : atIdx q11EdgeS000G034082P05AtanReduced = q11EdgeS000G034082P05AtanIndex := by
  have hBridge1 : q11EdgeS000G034082P05AtanReduced = N3.frac (37881388962500000000) (956676141550955208973) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (956676141550955208973 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 956676141550955208972 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (37881388962500000000 : Int) * 8 < (1 : Int) * 956676141550955208973 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 653625029850955208972 rfl
  have hBridge13 : q11EdgeS000G034082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G034082P05AtanIndex]
theorem q11EdgeS000G034082P05AtanRatio_exact : (q11EdgeS000G034082P05AtanReduced - (q11EdgeS000G034082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS000G034082P05AtanReduced * ((q11EdgeS000G034082P05AtanIndex : Rat) / 4)) = q11EdgeS000G034082P05AtanRatio := by
  have hBridge1 : q11EdgeS000G034082P05AtanReduced = N3.frac (37881388962500000000) (956676141550955208973) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G034082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G034082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G034082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G034082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (956676141550955208973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (956676141550955208973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((37881388962500000000 : Int) * 1 - (0 : Int) * 956676141550955208973) * (956676141550955208973 : Int) = (37881388962500000000 : Int) * 956676141550955208973 * 1 := rfl
  have hBridge16 : (q11EdgeS000G034082P05AtanReduced - ((q11EdgeS000G034082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (37881388962500000000) (956676141550955208973) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (956676141550955208973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37881388962500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 956676141550955208973 * 1 := rfl
  have hBridge22 : (q11EdgeS000G034082P05AtanReduced * ((q11EdgeS000G034082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G034082P05AtanReduced * ((q11EdgeS000G034082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (956676141550955208973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (956676141550955208973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (37881388962500000000 : Int) * 1 * (956676141550955208973 : Int) = (37881388962500000000 : Int) * 956676141550955208973 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G034082P05AtanReduced - ((q11EdgeS000G034082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G034082P05AtanReduced * ((q11EdgeS000G034082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (37881388962500000000) (956676141550955208973) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G034082P05AtanRatio = N3.frac (37881388962500000000) (956676141550955208973) := rfl
  have hInt35 : (956676141550955208973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (956676141550955208973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (37881388962500000000 : Int) * 956676141550955208973 = (37881388962500000000 : Int) * 956676141550955208973 := rfl
  have hBridge38 : ((q11EdgeS000G034082P05AtanReduced - ((q11EdgeS000G034082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G034082P05AtanReduced * ((q11EdgeS000G034082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G034082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G034082P05AtanDown_exact : rdn q11EdgeS000G034082P05AtanRatio = q11EdgeS000G034082P05AtanDown := by
  have hBridge1 : q11EdgeS000G034082P05AtanRatio = N3.frac (37881388962500000000) (956676141550955208973) := rfl
  have hInt2 : 0 < (956676141550955208973 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (43537228359 : Int) * 956676141550955208973 ≤ (37881388962500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 263229454761933134693 rfl
  have hInt4 : (37881388962500000000 : Int) * 1099511627776 < ((43537228359 : Int)+1) * 956676141550955208973 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 693446686789022074279 rfl
  have hBridge5 : (rdn q11EdgeS000G034082P05AtanRatio) = N3.frac (43537228359) 1099511627776 := root129_rdn_cert (43537228359 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G034082P05AtanDown = N3.frac (43537228359) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (43537228359 : Int) * 1099511627776 = (43537228359 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G034082P05AtanRatio) = q11EdgeS000G034082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G034082P05AtanUp_exact : rup q11EdgeS000G034082P05AtanRatio = q11EdgeS000G034082P05AtanUp := by
  have hBridge1 : q11EdgeS000G034082P05AtanRatio = N3.frac (37881388962500000000) (956676141550955208973) := rfl
  have hInt2 : 0 < (956676141550955208973 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((43537228360 : Int)-1) * 956676141550955208973 < (37881388962500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263229454761933134692 rfl
  have hInt4 : (37881388962500000000 : Int) * 1099511627776 ≤ (43537228360 : Int) * 956676141550955208973 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 693446686789022074280 rfl
  have hBridge5 : (rup q11EdgeS000G034082P05AtanRatio) = N3.frac (43537228360) 1099511627776 := root129_rup_cert (43537228360 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G034082P05AtanUp = N3.frac (5442153545) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (43537228360 : Int) * 137438953472 = (5442153545 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G034082P05AtanRatio) = q11EdgeS000G034082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G034082P05AtanH0 : Rat := ((993647102683866958920131159023087633050901959923641897293300654321415361978345359713764518605737011365677737725806569117837 : Rat) / (385 * 2 ^ 400))
def q11EdgeS000G034082P05AtanH1 : Rat := ((821582245628993096606382319254040547401791864090421619398398804503338518979967623745080477991076649 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS000G034082P05AtanH2 : Rat := ((135895045140139393243707183914978298049384316513626485595269400384577167277 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G034082P05AtanH3 : Rat := ((16056938044455428391414193637181422130623948835495 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G034082P05AtanH4 : Rat := ((13281124603482267497272007 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G034082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G034082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G034082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G034082P05AtanP1 : Rat := ((1895490253183713832881 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G034082P05AtanP2 : Rat := ((3592883299914459568168163590177827996760161 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G034082P05AtanP3 : Rat := ((6810275275814396207346763976793436937679999219879092227392653841 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G034082P05AtanP4 : Rat := ((12908810406804216422000530275113901531391387390154978944047912881907711831112556745921 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G034082P05AtanP5 : Rat := ((24468524306293884144972683338347370008209804585363798066260713779066099938250273917608771754333759772428401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G034082P05AtanP6 : Rat := ((46379849332368850335558121307374828101877496483005913331238623421575039611460419525715707169693403214696877766203764852852053281 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G034082P05AtanH6_exact : hsum (-q11EdgeS000G034082P05AtanDown ^ 2) 6 0 = q11EdgeS000G034082P05AtanH6 := by
  have hBridge1 : q11EdgeS000G034082P05AtanDown = N3.frac (43537228359) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43537228359 : Int) * (43537228359 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1895490253183713832881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G034082P05AtanDown * q11EdgeS000G034082P05AtanDown) = N3.frac (1895490253183713832881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P05AtanDown ^ 2) = (q11EdgeS000G034082P05AtanDown * q11EdgeS000G034082P05AtanDown) := pow_two q11EdgeS000G034082P05AtanDown
  have hBridge8 : (q11EdgeS000G034082P05AtanDown ^ 2) = N3.frac (1895490253183713832881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082P05AtanDown ^ 2)) = N3.frac (-1895490253183713832881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1895490253183713832881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G034082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G034082P05AtanH5_exact : hsum (-q11EdgeS000G034082P05AtanDown ^ 2) 5 1 = q11EdgeS000G034082P05AtanH5 := by
  have hBridge1 : q11EdgeS000G034082P05AtanDown = N3.frac (43537228359) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43537228359 : Int) * (43537228359 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1895490253183713832881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G034082P05AtanDown * q11EdgeS000G034082P05AtanDown) = N3.frac (1895490253183713832881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P05AtanDown ^ 2) = (q11EdgeS000G034082P05AtanDown * q11EdgeS000G034082P05AtanDown) := pow_two q11EdgeS000G034082P05AtanDown
  have hBridge8 : (q11EdgeS000G034082P05AtanDown ^ 2) = N3.frac (1895490253183713832881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082P05AtanDown ^ 2)) = N3.frac (-1895490253183713832881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1895490253183713832881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1895490253183713832881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G034082P05AtanDown ^ 2)) * q11EdgeS000G034082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G034082P05AtanDown ^ 2)) * q11EdgeS000G034082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G034082P05AtanDown ^ 2)) * q11EdgeS000G034082P05AtanH6)) = q11EdgeS000G034082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082P05AtanDown ^ 2) 5 0 q11EdgeS000G034082P05AtanH6 q11EdgeS000G034082P05AtanH5 q11EdgeS000G034082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5f6c15cb24ece0e5 : q11EdgeS000G034082P05AtanH4 = N3.frac (13281124603482267497272007) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G034082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P05AtanH4_exact : hsum (-q11EdgeS000G034082P05AtanDown ^ 2) 4 2 = q11EdgeS000G034082P05AtanH4 := by
  have hBridge1 : q11EdgeS000G034082P05AtanDown = N3.frac (43537228359) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43537228359 : Int) * (43537228359 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1895490253183713832881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G034082P05AtanDown * q11EdgeS000G034082P05AtanDown) = N3.frac (1895490253183713832881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P05AtanDown ^ 2) = (q11EdgeS000G034082P05AtanDown * q11EdgeS000G034082P05AtanDown) := pow_two q11EdgeS000G034082P05AtanDown
  have hBridge8 : (q11EdgeS000G034082P05AtanDown ^ 2) = N3.frac (1895490253183713832881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082P05AtanDown ^ 2)) = N3.frac (-1895490253183713832881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1895490253183713832881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082P05AtanH4 = N3.frac (13281124603482267497272007) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5f6c15cb24ece0e5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1895490253183713832881 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1895490253183713832881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G034082P05AtanDown ^ 2)) * q11EdgeS000G034082P05AtanH5) = N3.frac (-1895490253183713832881) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1895490253183713832881 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13281124603482267497272007 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G034082P05AtanDown ^ 2)) * q11EdgeS000G034082P05AtanH5)) = N3.frac (13281124603482267497272007) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13281124603482267497272007 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13281124603482267497272007 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G034082P05AtanDown ^ 2)) * q11EdgeS000G034082P05AtanH5)) = q11EdgeS000G034082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082P05AtanDown ^ 2) 4 1 q11EdgeS000G034082P05AtanH5 q11EdgeS000G034082P05AtanH4 q11EdgeS000G034082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c186a1e540d61905 : q11EdgeS000G034082P05AtanH3 = N3.frac (16056938044455428391414193637181422130623948835495) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G034082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P05AtanH3_exact : hsum (-q11EdgeS000G034082P05AtanDown ^ 2) 3 3 = q11EdgeS000G034082P05AtanH3 := by
  have hBridge1 : q11EdgeS000G034082P05AtanDown = N3.frac (43537228359) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43537228359 : Int) * (43537228359 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1895490253183713832881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G034082P05AtanDown * q11EdgeS000G034082P05AtanDown) = N3.frac (1895490253183713832881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P05AtanDown ^ 2) = (q11EdgeS000G034082P05AtanDown * q11EdgeS000G034082P05AtanDown) := pow_two q11EdgeS000G034082P05AtanDown
  have hBridge8 : (q11EdgeS000G034082P05AtanDown ^ 2) = N3.frac (1895490253183713832881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082P05AtanDown ^ 2)) = N3.frac (-1895490253183713832881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1895490253183713832881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082P05AtanH3 = N3.frac (16056938044455428391414193637181422130623948835495) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c186a1e540d61905
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082P05AtanH4 = N3.frac (13281124603482267497272007) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5f6c15cb24ece0e5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1895490253183713832881 : Int) * (13281124603482267497272007 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-2797138026357672689477074671098726513044162463 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G034082P05AtanDown ^ 2)) * q11EdgeS000G034082P05AtanH4) = N3.frac (-2797138026357672689477074671098726513044162463) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-2797138026357672689477074671098726513044162463 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16056938044455428391414193637181422130623948835495 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G034082P05AtanDown ^ 2)) * q11EdgeS000G034082P05AtanH4)) = N3.frac (16056938044455428391414193637181422130623948835495) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16056938044455428391414193637181422130623948835495 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16056938044455428391414193637181422130623948835495 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G034082P05AtanDown ^ 2)) * q11EdgeS000G034082P05AtanH4)) = q11EdgeS000G034082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082P05AtanDown ^ 2) 3 2 q11EdgeS000G034082P05AtanH4 q11EdgeS000G034082P05AtanH3 q11EdgeS000G034082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_36ed6402b951f2da : q11EdgeS000G034082P05AtanH2 = N3.frac (135895045140139393243707183914978298049384316513626485595269400384577167277) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G034082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P05AtanH2_exact : hsum (-q11EdgeS000G034082P05AtanDown ^ 2) 2 4 = q11EdgeS000G034082P05AtanH2 := by
  have hBridge1 : q11EdgeS000G034082P05AtanDown = N3.frac (43537228359) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43537228359 : Int) * (43537228359 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1895490253183713832881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G034082P05AtanDown * q11EdgeS000G034082P05AtanDown) = N3.frac (1895490253183713832881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P05AtanDown ^ 2) = (q11EdgeS000G034082P05AtanDown * q11EdgeS000G034082P05AtanDown) := pow_two q11EdgeS000G034082P05AtanDown
  have hBridge8 : (q11EdgeS000G034082P05AtanDown ^ 2) = N3.frac (1895490253183713832881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082P05AtanDown ^ 2)) = N3.frac (-1895490253183713832881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1895490253183713832881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082P05AtanH2 = N3.frac (135895045140139393243707183914978298049384316513626485595269400384577167277) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_36ed6402b951f2da
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082P05AtanH3 = N3.frac (16056938044455428391414193637181422130623948835495) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c186a1e540d61905
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1895490253183713832881 : Int) * (16056938044455428391414193637181422130623948835495 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-30435769559240026841344728445285533866388709159234836018855422990911095 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G034082P05AtanDown ^ 2)) * q11EdgeS000G034082P05AtanH3) = N3.frac (-30435769559240026841344728445285533866388709159234836018855422990911095) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-30435769559240026841344728445285533866388709159234836018855422990911095 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135895045140139393243707183914978298049384316513626485595269400384577167277 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G034082P05AtanDown ^ 2)) * q11EdgeS000G034082P05AtanH3)) = N3.frac (135895045140139393243707183914978298049384316513626485595269400384577167277) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135895045140139393243707183914978298049384316513626485595269400384577167277 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135895045140139393243707183914978298049384316513626485595269400384577167277 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G034082P05AtanDown ^ 2)) * q11EdgeS000G034082P05AtanH3)) = q11EdgeS000G034082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082P05AtanDown ^ 2) 2 3 q11EdgeS000G034082P05AtanH3 q11EdgeS000G034082P05AtanH2 q11EdgeS000G034082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_da0fb949f10df754 : q11EdgeS000G034082P05AtanH1 = N3.frac (821582245628993096606382319254040547401791864090421619398398804503338518979967623745080477991076649) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G034082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P05AtanH1_exact : hsum (-q11EdgeS000G034082P05AtanDown ^ 2) 1 5 = q11EdgeS000G034082P05AtanH1 := by
  have hBridge1 : q11EdgeS000G034082P05AtanDown = N3.frac (43537228359) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43537228359 : Int) * (43537228359 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1895490253183713832881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G034082P05AtanDown * q11EdgeS000G034082P05AtanDown) = N3.frac (1895490253183713832881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P05AtanDown ^ 2) = (q11EdgeS000G034082P05AtanDown * q11EdgeS000G034082P05AtanDown) := pow_two q11EdgeS000G034082P05AtanDown
  have hBridge8 : (q11EdgeS000G034082P05AtanDown ^ 2) = N3.frac (1895490253183713832881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082P05AtanDown ^ 2)) = N3.frac (-1895490253183713832881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1895490253183713832881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082P05AtanH1 = N3.frac (821582245628993096606382319254040547401791864090421619398398804503338518979967623745080477991076649) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_da0fb949f10df754
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082P05AtanH2 = N3.frac (135895045140139393243707183914978298049384316513626485595269400384577167277) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_36ed6402b951f2da
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1895490253183713832881 : Int) * (135895045140139393243707183914978298049384316513626485595269400384577167277 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-257587733519095038567012540412338906749792338963232343737404836072025148526329337919975159835037 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G034082P05AtanDown ^ 2)) * q11EdgeS000G034082P05AtanH2) = N3.frac (-257587733519095038567012540412338906749792338963232343737404836072025148526329337919975159835037) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-257587733519095038567012540412338906749792338963232343737404836072025148526329337919975159835037 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (821582245628993096606382319254040547401791864090421619398398804503338518979967623745080477991076649 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G034082P05AtanDown ^ 2)) * q11EdgeS000G034082P05AtanH2)) = N3.frac (821582245628993096606382319254040547401791864090421619398398804503338518979967623745080477991076649) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (821582245628993096606382319254040547401791864090421619398398804503338518979967623745080477991076649 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (821582245628993096606382319254040547401791864090421619398398804503338518979967623745080477991076649 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G034082P05AtanDown ^ 2)) * q11EdgeS000G034082P05AtanH2)) = q11EdgeS000G034082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082P05AtanDown ^ 2) 1 4 q11EdgeS000G034082P05AtanH2 q11EdgeS000G034082P05AtanH1 q11EdgeS000G034082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9a54980f2afffc33 : q11EdgeS000G034082P05AtanH0 = N3.frac (993647102683866958920131159023087633050901959923641897293300654321415361978345359713764518605737011365677737725806569117837) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G034082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P05AtanH0_exact : hsum (-q11EdgeS000G034082P05AtanDown ^ 2) 0 6 = q11EdgeS000G034082P05AtanH0 := by
  have hBridge1 : q11EdgeS000G034082P05AtanDown = N3.frac (43537228359) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43537228359 : Int) * (43537228359 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1895490253183713832881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G034082P05AtanDown * q11EdgeS000G034082P05AtanDown) = N3.frac (1895490253183713832881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P05AtanDown ^ 2) = (q11EdgeS000G034082P05AtanDown * q11EdgeS000G034082P05AtanDown) := pow_two q11EdgeS000G034082P05AtanDown
  have hBridge8 : (q11EdgeS000G034082P05AtanDown ^ 2) = N3.frac (1895490253183713832881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082P05AtanDown ^ 2)) = N3.frac (-1895490253183713832881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1895490253183713832881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082P05AtanH0 = N3.frac (993647102683866958920131159023087633050901959923641897293300654321415361978345359713764518605737011365677737725806569117837) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9a54980f2afffc33
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082P05AtanH1 = N3.frac (821582245628993096606382319254040547401791864090421619398398804503338518979967623745080477991076649) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_da0fb949f10df754
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1895490253183713832881 : Int) * (821582245628993096606382319254040547401791864090421619398398804503338518979967623745080477991076649 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-519100379592848097397722198071938566034770315609155146503197946733972498138500218648942407116053737144983483701215831923 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G034082P05AtanDown ^ 2)) * q11EdgeS000G034082P05AtanH1) = N3.frac (-519100379592848097397722198071938566034770315609155146503197946733972498138500218648942407116053737144983483701215831923) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-519100379592848097397722198071938566034770315609155146503197946733972498138500218648942407116053737144983483701215831923 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993647102683866958920131159023087633050901959923641897293300654321415361978345359713764518605737011365677737725806569117837 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G034082P05AtanDown ^ 2)) * q11EdgeS000G034082P05AtanH1)) = N3.frac (993647102683866958920131159023087633050901959923641897293300654321415361978345359713764518605737011365677737725806569117837) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993647102683866958920131159023087633050901959923641897293300654321415361978345359713764518605737011365677737725806569117837 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993647102683866958920131159023087633050901959923641897293300654321415361978345359713764518605737011365677737725806569117837 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G034082P05AtanDown ^ 2)) * q11EdgeS000G034082P05AtanH1)) = q11EdgeS000G034082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082P05AtanDown ^ 2) 0 5 q11EdgeS000G034082P05AtanH1 q11EdgeS000G034082P05AtanH0 q11EdgeS000G034082P05AtanH1_exact hBridge33
theorem q11EdgeS000G034082P05AtanP0_exact : (q11EdgeS000G034082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G034082P05AtanP0 := by
  have hBridge1 : q11EdgeS000G034082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G034082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_85279410d769f75c : q11EdgeS000G034082P05AtanP1 = N3.frac (1895490253183713832881) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G034082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P05AtanP1_exact : (q11EdgeS000G034082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G034082P05AtanP1 := by
  have hBridge1 : q11EdgeS000G034082P05AtanP1 = N3.frac (1895490253183713832881) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_85279410d769f75c
  have hBridge2 : q11EdgeS000G034082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G034082P05AtanDown = N3.frac (43537228359) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43537228359 : Int) * (43537228359 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1895490253183713832881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G034082P05AtanDown * q11EdgeS000G034082P05AtanDown) = N3.frac (1895490253183713832881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P05AtanDown ^ 2) = (q11EdgeS000G034082P05AtanDown * q11EdgeS000G034082P05AtanDown) := pow_two q11EdgeS000G034082P05AtanDown
  have hBridge10 : (q11EdgeS000G034082P05AtanDown ^ 2) = N3.frac (1895490253183713832881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1895490253183713832881 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1895490253183713832881 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082P05AtanP0 * (q11EdgeS000G034082P05AtanDown ^ 2)) = N3.frac (1895490253183713832881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1895490253183713832881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1895490253183713832881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082P05AtanP0 * (q11EdgeS000G034082P05AtanDown ^ 2)) = q11EdgeS000G034082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P05AtanDown ^ 2) 0 q11EdgeS000G034082P05AtanP0 q11EdgeS000G034082P05AtanP1 q11EdgeS000G034082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_325f15a1fe1fcd4b : q11EdgeS000G034082P05AtanP2 = N3.frac (3592883299914459568168163590177827996760161) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G034082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P05AtanP2_exact : (q11EdgeS000G034082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G034082P05AtanP2 := by
  have hBridge1 : q11EdgeS000G034082P05AtanP2 = N3.frac (3592883299914459568168163590177827996760161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_325f15a1fe1fcd4b
  have hBridge2 : q11EdgeS000G034082P05AtanP1 = N3.frac (1895490253183713832881) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_85279410d769f75c
  have hBridge3 : q11EdgeS000G034082P05AtanDown = N3.frac (43537228359) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43537228359 : Int) * (43537228359 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1895490253183713832881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G034082P05AtanDown * q11EdgeS000G034082P05AtanDown) = N3.frac (1895490253183713832881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P05AtanDown ^ 2) = (q11EdgeS000G034082P05AtanDown * q11EdgeS000G034082P05AtanDown) := pow_two q11EdgeS000G034082P05AtanDown
  have hBridge10 : (q11EdgeS000G034082P05AtanDown ^ 2) = N3.frac (1895490253183713832881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1895490253183713832881 : Int) * (1895490253183713832881 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (3592883299914459568168163590177827996760161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082P05AtanP1 * (q11EdgeS000G034082P05AtanDown ^ 2)) = N3.frac (3592883299914459568168163590177827996760161) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3592883299914459568168163590177827996760161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (3592883299914459568168163590177827996760161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082P05AtanP1 * (q11EdgeS000G034082P05AtanDown ^ 2)) = q11EdgeS000G034082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P05AtanDown ^ 2) 1 q11EdgeS000G034082P05AtanP1 q11EdgeS000G034082P05AtanP2 q11EdgeS000G034082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2620f1ae56d44048 : q11EdgeS000G034082P05AtanP3 = N3.frac (6810275275814396207346763976793436937679999219879092227392653841) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G034082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P05AtanP3_exact : (q11EdgeS000G034082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G034082P05AtanP3 := by
  have hBridge1 : q11EdgeS000G034082P05AtanP3 = N3.frac (6810275275814396207346763976793436937679999219879092227392653841) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2620f1ae56d44048
  have hBridge2 : q11EdgeS000G034082P05AtanP2 = N3.frac (3592883299914459568168163590177827996760161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_325f15a1fe1fcd4b
  have hBridge3 : q11EdgeS000G034082P05AtanDown = N3.frac (43537228359) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43537228359 : Int) * (43537228359 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1895490253183713832881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G034082P05AtanDown * q11EdgeS000G034082P05AtanDown) = N3.frac (1895490253183713832881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P05AtanDown ^ 2) = (q11EdgeS000G034082P05AtanDown * q11EdgeS000G034082P05AtanDown) := pow_two q11EdgeS000G034082P05AtanDown
  have hBridge10 : (q11EdgeS000G034082P05AtanDown ^ 2) = N3.frac (1895490253183713832881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3592883299914459568168163590177827996760161 : Int) * (1895490253183713832881 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (6810275275814396207346763976793436937679999219879092227392653841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082P05AtanP2 * (q11EdgeS000G034082P05AtanDown ^ 2)) = N3.frac (6810275275814396207346763976793436937679999219879092227392653841) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6810275275814396207346763976793436937679999219879092227392653841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (6810275275814396207346763976793436937679999219879092227392653841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082P05AtanP2 * (q11EdgeS000G034082P05AtanDown ^ 2)) = q11EdgeS000G034082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P05AtanDown ^ 2) 2 q11EdgeS000G034082P05AtanP2 q11EdgeS000G034082P05AtanP3 q11EdgeS000G034082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a88c6964a7c62e4b : q11EdgeS000G034082P05AtanP4 = N3.frac (12908810406804216422000530275113901531391387390154978944047912881907711831112556745921) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G034082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P05AtanP4_exact : (q11EdgeS000G034082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G034082P05AtanP4 := by
  have hBridge1 : q11EdgeS000G034082P05AtanP4 = N3.frac (12908810406804216422000530275113901531391387390154978944047912881907711831112556745921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a88c6964a7c62e4b
  have hBridge2 : q11EdgeS000G034082P05AtanP3 = N3.frac (6810275275814396207346763976793436937679999219879092227392653841) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2620f1ae56d44048
  have hBridge3 : q11EdgeS000G034082P05AtanDown = N3.frac (43537228359) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43537228359 : Int) * (43537228359 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1895490253183713832881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G034082P05AtanDown * q11EdgeS000G034082P05AtanDown) = N3.frac (1895490253183713832881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P05AtanDown ^ 2) = (q11EdgeS000G034082P05AtanDown * q11EdgeS000G034082P05AtanDown) := pow_two q11EdgeS000G034082P05AtanDown
  have hBridge10 : (q11EdgeS000G034082P05AtanDown ^ 2) = N3.frac (1895490253183713832881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6810275275814396207346763976793436937679999219879092227392653841 : Int) * (1895490253183713832881 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (12908810406804216422000530275113901531391387390154978944047912881907711831112556745921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082P05AtanP3 * (q11EdgeS000G034082P05AtanDown ^ 2)) = N3.frac (12908810406804216422000530275113901531391387390154978944047912881907711831112556745921) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12908810406804216422000530275113901531391387390154978944047912881907711831112556745921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (12908810406804216422000530275113901531391387390154978944047912881907711831112556745921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082P05AtanP3 * (q11EdgeS000G034082P05AtanDown ^ 2)) = q11EdgeS000G034082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P05AtanDown ^ 2) 3 q11EdgeS000G034082P05AtanP3 q11EdgeS000G034082P05AtanP4 q11EdgeS000G034082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_057313edfd5a6ebe : q11EdgeS000G034082P05AtanP5 = N3.frac (24468524306293884144972683338347370008209804585363798066260713779066099938250273917608771754333759772428401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G034082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P05AtanP5_exact : (q11EdgeS000G034082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G034082P05AtanP5 := by
  have hBridge1 : q11EdgeS000G034082P05AtanP5 = N3.frac (24468524306293884144972683338347370008209804585363798066260713779066099938250273917608771754333759772428401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_057313edfd5a6ebe
  have hBridge2 : q11EdgeS000G034082P05AtanP4 = N3.frac (12908810406804216422000530275113901531391387390154978944047912881907711831112556745921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a88c6964a7c62e4b
  have hBridge3 : q11EdgeS000G034082P05AtanDown = N3.frac (43537228359) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43537228359 : Int) * (43537228359 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1895490253183713832881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G034082P05AtanDown * q11EdgeS000G034082P05AtanDown) = N3.frac (1895490253183713832881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P05AtanDown ^ 2) = (q11EdgeS000G034082P05AtanDown * q11EdgeS000G034082P05AtanDown) := pow_two q11EdgeS000G034082P05AtanDown
  have hBridge10 : (q11EdgeS000G034082P05AtanDown ^ 2) = N3.frac (1895490253183713832881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12908810406804216422000530275113901531391387390154978944047912881907711831112556745921 : Int) * (1895490253183713832881 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (24468524306293884144972683338347370008209804585363798066260713779066099938250273917608771754333759772428401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082P05AtanP4 * (q11EdgeS000G034082P05AtanDown ^ 2)) = N3.frac (24468524306293884144972683338347370008209804585363798066260713779066099938250273917608771754333759772428401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24468524306293884144972683338347370008209804585363798066260713779066099938250273917608771754333759772428401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (24468524306293884144972683338347370008209804585363798066260713779066099938250273917608771754333759772428401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082P05AtanP4 * (q11EdgeS000G034082P05AtanDown ^ 2)) = q11EdgeS000G034082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P05AtanDown ^ 2) 4 q11EdgeS000G034082P05AtanP4 q11EdgeS000G034082P05AtanP5 q11EdgeS000G034082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d41b9fb2a4e5fe30 : q11EdgeS000G034082P05AtanP6 = N3.frac (46379849332368850335558121307374828101877496483005913331238623421575039611460419525715707169693403214696877766203764852852053281) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G034082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P05AtanP6_exact : (q11EdgeS000G034082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G034082P05AtanP6 := by
  have hBridge1 : q11EdgeS000G034082P05AtanP6 = N3.frac (46379849332368850335558121307374828101877496483005913331238623421575039611460419525715707169693403214696877766203764852852053281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d41b9fb2a4e5fe30
  have hBridge2 : q11EdgeS000G034082P05AtanP5 = N3.frac (24468524306293884144972683338347370008209804585363798066260713779066099938250273917608771754333759772428401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_057313edfd5a6ebe
  have hBridge3 : q11EdgeS000G034082P05AtanDown = N3.frac (43537228359) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43537228359 : Int) * (43537228359 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1895490253183713832881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G034082P05AtanDown * q11EdgeS000G034082P05AtanDown) = N3.frac (1895490253183713832881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P05AtanDown ^ 2) = (q11EdgeS000G034082P05AtanDown * q11EdgeS000G034082P05AtanDown) := pow_two q11EdgeS000G034082P05AtanDown
  have hBridge10 : (q11EdgeS000G034082P05AtanDown ^ 2) = N3.frac (1895490253183713832881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24468524306293884144972683338347370008209804585363798066260713779066099938250273917608771754333759772428401 : Int) * (1895490253183713832881 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (46379849332368850335558121307374828101877496483005913331238623421575039611460419525715707169693403214696877766203764852852053281 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082P05AtanP5 * (q11EdgeS000G034082P05AtanDown ^ 2)) = N3.frac (46379849332368850335558121307374828101877496483005913331238623421575039611460419525715707169693403214696877766203764852852053281) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (46379849332368850335558121307374828101877496483005913331238623421575039611460419525715707169693403214696877766203764852852053281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (46379849332368850335558121307374828101877496483005913331238623421575039611460419525715707169693403214696877766203764852852053281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082P05AtanP5 * (q11EdgeS000G034082P05AtanDown ^ 2)) = q11EdgeS000G034082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P05AtanDown ^ 2) 5 q11EdgeS000G034082P05AtanP5 q11EdgeS000G034082P05AtanP6 q11EdgeS000G034082P05AtanP5_exact hBridge19
def q11EdgeS000G034082P05AtanSeries : QI := ⟨((679885773550366336821347496854584858346151283468646089977654091214498384062188113889302444727921215156466593891183459459860051559070577240903589267338056697689 : Rat) / (5005 * 2 ^ 520)), ((679885773565990689870501608534954124638931613737592995529146804212911279461226833736052560460962994355690327496127143276197149355735099010779991760733829855399 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G034082P05AtanShifted : QI := ⟨((679885773550366336821347496854584858346151283468646089977654091214498384062188113889302444727921215156466593891183459459860051559070577240903589267338056697689 : Rat) / (5005 * 2 ^ 520)), ((679885773565990689870501608534954124638931613737592995529146804212911279461226833736052560460962994355690327496127143276197149355735099010779991760733829855399 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G034082P05AtanPositive : QI := ⟨((501729385292324541048683253484326030735401545417311988965935328105957159541474947817553928922027807967977997350714161711284278772348667834894333992461897464335542110719781173 : Rat) / (95462799072265625 * 2 ^ 520)), ((501729385292622551934590424588809702311929929893352883248897679374562506303828595886550534314775781420572892925450187215119776016095433467639426219791957043486978583211857611 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS000G034082P05AtanValue : QI := ⟨((1683594330629 : Rat) / 1099511627776), ((1683594330631 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_c8553b20b211ea4b : q11EdgeS000G034082P05AtanSeries.lo = N3.frac (679885773550366336821347496854584858346151283468646089977654091214498384062188113889302444727921215156466593891183459459860051559070577240903589267338056697689) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G034082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_94ecff3e43c0077e : q11EdgeS000G034082P05AtanSeries.hi = N3.frac (679885773565990689870501608534954124638931613737592995529146804212911279461226833736052560460962994355690327496127143276197149355735099010779991760733829855399) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G034082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P05AtanSeries_exact : atser q11EdgeS000G034082P05AtanRatio = q11EdgeS000G034082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G034082P05AtanRatio q11EdgeS000G034082P05AtanDown q11EdgeS000G034082P05AtanUp q11EdgeS000G034082P05AtanH0 q11EdgeS000G034082P05AtanP6 q11EdgeS000G034082P05AtanSeries
    q11EdgeS000G034082P05AtanDown_exact q11EdgeS000G034082P05AtanUp_exact q11EdgeS000G034082P05AtanH0_exact q11EdgeS000G034082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082P05AtanDown = N3.frac (43537228359) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G034082P05AtanUp = N3.frac (5442153545) (137438953472) := rfl
  have hBridge6 : q11EdgeS000G034082P05AtanH0 = N3.frac (993647102683866958920131159023087633050901959923641897293300654321415361978345359713764518605737011365677737725806569117837) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9a54980f2afffc33
  have hBridge7 : q11EdgeS000G034082P05AtanP6 = N3.frac (46379849332368850335558121307374828101877496483005913331238623421575039611460419525715707169693403214696877766203764852852053281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d41b9fb2a4e5fe30
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (43537228359 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43537228359 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G034082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (43537228359 : Int) * (993647102683866958920131159023087633050901959923641897293300654321415361978345359713764518605737011365677737725806569117837 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (43260640817806237575680622312619509633405914500116263485398454588035580798541867938826164722089676551325690122170949927145586649139483 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G034082P05AtanDown * q11EdgeS000G034082P05AtanH0) = N3.frac (43260640817806237575680622312619509633405914500116263485398454588035580798541867938826164722089676551325690122170949927145586649139483) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (43537228359 : Int) * (46379849332368850335558121307374828101877496483005913331238623421575039611460419525715707169693403214696877766203764852852053281 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2019250091639356327477487705076201521879811081023847811449498356225918427018622918381027215960115259774122672271523122924157876136932195879 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G034082P05AtanDown * q11EdgeS000G034082P05AtanP6) = N3.frac (2019250091639356327477487705076201521879811081023847811449498356225918427018622918381027215960115259774122672271523122924157876136932195879) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2019250091639356327477487705076201521879811081023847811449498356225918427018622918381027215960115259774122672271523122924157876136932195879 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2019250091639356327477487705076201521879811081023847811449498356225918427018622918381027215960115259774122672271523122924157876136932195879 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G034082P05AtanDown * q11EdgeS000G034082P05AtanP6) / (13 : Rat)) = N3.frac (2019250091639356327477487705076201521879811081023847811449498356225918427018622918381027215960115259774122672271523122924157876136932195879) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((43260640817806237575680622312619509633405914500116263485398454588035580798541867938826164722089676551325690122170949927145586649139483 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2019250091639356327477487705076201521879811081023847811449498356225918427018622918381027215960115259774122672271523122924157876136932195879 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (679885773550366336821347496854584858346151283468646089977654091214498384062188113889302444727921215156466593891183459459860051559070577240903589267338056697689 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G034082P05AtanDown * q11EdgeS000G034082P05AtanH0) - ((q11EdgeS000G034082P05AtanDown * q11EdgeS000G034082P05AtanP6) / (13 : Rat))) = N3.frac (679885773550366336821347496854584858346151283468646089977654091214498384062188113889302444727921215156466593891183459459860051559070577240903589267338056697689) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((43260640817806237575680622312619509633405914500116263485398454588035580798541867938826164722089676551325690122170949927145586649139483 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2019250091639356327477487705076201521879811081023847811449498356225918427018622918381027215960115259774122672271523122924157876136932195879 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (679885773550366338376170067416889230503816816377321261825108623602861198878301848183259633532260862309857550180472209485934509208143381892505153892775847524519 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G034082P05AtanDown * q11EdgeS000G034082P05AtanH0) + ((q11EdgeS000G034082P05AtanDown * q11EdgeS000G034082P05AtanP6) / (13 : Rat))) = N3.frac (679885773550366338376170067416889230503816816377321261825108623602861198878301848183259633532260862309857550180472209485934509208143381892505153892775847524519) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((5442153545 : Int) * 1099511627776 - (43537228359 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G034082P05AtanUp - q11EdgeS000G034082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((679885773550366338376170067416889230503816816377321261825108623602861198878301848183259633532260862309857550180472209485934509208143381892505153892775847524519 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (679885773565990689870501608534954124638931613737592995529146804212911279461226833736052560460962994355690327496127143276197149355735099010779991760733829855399 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G034082P05AtanDown * q11EdgeS000G034082P05AtanH0) + ((q11EdgeS000G034082P05AtanDown * q11EdgeS000G034082P05AtanP6) / (13 : Rat))) + (q11EdgeS000G034082P05AtanUp - q11EdgeS000G034082P05AtanDown)) = N3.frac (679885773565990689870501608534954124638931613737592995529146804212911279461226833736052560460962994355690327496127143276197149355735099010779991760733829855399) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G034082P05AtanSeries.lo = N3.frac (679885773550366336821347496854584858346151283468646089977654091214498384062188113889302444727921215156466593891183459459860051559070577240903589267338056697689) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c8553b20b211ea4b
  have hBridge52 : q11EdgeS000G034082P05AtanSeries.hi = N3.frac (679885773565990689870501608534954124638931613737592995529146804212911279461226833736052560460962994355690327496127143276197149355735099010779991760733829855399) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_94ecff3e43c0077e
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (679885773550366336821347496854584858346151283468646089977654091214498384062188113889302444727921215156466593891183459459860051559070577240903589267338056697689 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (679885773550366336821347496854584858346151283468646089977654091214498384062188113889302444727921215156466593891183459459860051559070577240903589267338056697689 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G034082P05AtanDown * q11EdgeS000G034082P05AtanH0) - ((q11EdgeS000G034082P05AtanDown * q11EdgeS000G034082P05AtanP6) / (13 : Rat))) = q11EdgeS000G034082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (679885773565990689870501608534954124638931613737592995529146804212911279461226833736052560460962994355690327496127143276197149355735099010779991760733829855399 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (679885773565990689870501608534954124638931613737592995529146804212911279461226833736052560460962994355690327496127143276197149355735099010779991760733829855399 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G034082P05AtanDown * q11EdgeS000G034082P05AtanH0) + ((q11EdgeS000G034082P05AtanDown * q11EdgeS000G034082P05AtanP6) / (13 : Rat))) + (q11EdgeS000G034082P05AtanUp - q11EdgeS000G034082P05AtanDown)) = q11EdgeS000G034082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f666fc50f0fcb4e5 : q11EdgeS000G034082P05AtanShifted.lo = N3.frac (679885773550366336821347496854584858346151283468646089977654091214498384062188113889302444727921215156466593891183459459860051559070577240903589267338056697689) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G034082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2ca3d1ff038489eb : q11EdgeS000G034082P05AtanShifted.hi = N3.frac (679885773565990689870501608534954124638931613737592995529146804212911279461226833736052560460962994355690327496127143276197149355735099010779991760733829855399) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G034082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P05AtanShifted_exact : atanS q11EdgeS000G034082P05AtanReduced = q11EdgeS000G034082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G034082P05AtanReduced q11EdgeS000G034082P05AtanRatio q11EdgeS000G034082P05AtanIndex q11EdgeS000G034082P05AtanSeries q11EdgeS000G034082P05AtanShifted
    q11EdgeS000G034082P05AtanIndex_exact q11EdgeS000G034082P05AtanRatio_exact q11EdgeS000G034082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082P05AtanSeries.lo = N3.frac (679885773550366336821347496854584858346151283468646089977654091214498384062188113889302444727921215156466593891183459459860051559070577240903589267338056697689) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c8553b20b211ea4b
  have hBridge5 : q11EdgeS000G034082P05AtanSeries.hi = N3.frac (679885773565990689870501608534954124638931613737592995529146804212911279461226833736052560460962994355690327496127143276197149355735099010779991760733829855399) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_94ecff3e43c0077e
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (679885773550366336821347496854584858346151283468646089977654091214498384062188113889302444727921215156466593891183459459860051559070577240903589267338056697689 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (679885773550366336821347496854584858346151283468646089977654091214498384062188113889302444727921215156466593891183459459860051559070577240903589267338056697689 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G034082P05AtanSeries.lo) = N3.frac (679885773550366336821347496854584858346151283468646089977654091214498384062188113889302444727921215156466593891183459459860051559070577240903589267338056697689) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (679885773565990689870501608534954124638931613737592995529146804212911279461226833736052560460962994355690327496127143276197149355735099010779991760733829855399 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (679885773565990689870501608534954124638931613737592995529146804212911279461226833736052560460962994355690327496127143276197149355735099010779991760733829855399 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G034082P05AtanSeries.hi) = N3.frac (679885773565990689870501608534954124638931613737592995529146804212911279461226833736052560460962994355690327496127143276197149355735099010779991760733829855399) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G034082P05AtanShifted.lo = N3.frac (679885773550366336821347496854584858346151283468646089977654091214498384062188113889302444727921215156466593891183459459860051559070577240903589267338056697689) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f666fc50f0fcb4e5
  have hBridge17 : q11EdgeS000G034082P05AtanShifted.hi = N3.frac (679885773565990689870501608534954124638931613737592995529146804212911279461226833736052560460962994355690327496127143276197149355735099010779991760733829855399) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2ca3d1ff038489eb
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (679885773550366336821347496854584858346151283468646089977654091214498384062188113889302444727921215156466593891183459459860051559070577240903589267338056697689 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (679885773550366336821347496854584858346151283468646089977654091214498384062188113889302444727921215156466593891183459459860051559070577240903589267338056697689 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G034082P05AtanSeries.lo) = q11EdgeS000G034082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (679885773565990689870501608534954124638931613737592995529146804212911279461226833736052560460962994355690327496127143276197149355735099010779991760733829855399 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (679885773565990689870501608534954124638931613737592995529146804212911279461226833736052560460962994355690327496127143276197149355735099010779991760733829855399 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G034082P05AtanSeries.hi) = q11EdgeS000G034082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G034082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_75342ae0c41c35e8 : q11EdgeS000G034082P05AtanPositive.lo = N3.frac (501729385292324541048683253484326030735401545417311988965935328105957159541474947817553928922027807967977997350714161711284278772348667834894333992461897464335542110719781173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G034082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_df1bfbc30637912f : q11EdgeS000G034082P05AtanPositive.hi = N3.frac (501729385292622551934590424588809702311929929893352883248897679374562506303828595886550534314775781420572892925450187215119776016095433467639426219791957043486978583211857611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G034082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P05AtanPositive_exact : atanP q11EdgeS000G034082P05AtanMagnitude = q11EdgeS000G034082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G034082P05AtanMagnitude q11EdgeS000G034082P05AtanReduced q11EdgeS000G034082P05AtanShifted q11EdgeS000G034082P05AtanPositive
    q11EdgeS000G034082P05AtanReduced_exact q11EdgeS000G034082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082P05AtanMagnitude = N3.frac (956676141550955208973) (37881388962500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (37881388962500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37881388962499999999 rfl
  have hInt7 : (1 : Int) * 37881388962500000000 < (956676141550955208973 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 918794752588455208972 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G034082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G034082P05AtanShifted.lo = N3.frac (679885773550366336821347496854584858346151283468646089977654091214498384062188113889302444727921215156466593891183459459860051559070577240903589267338056697689) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f666fc50f0fcb4e5
  have hBridge24 : q11EdgeS000G034082P05AtanShifted.hi = N3.frac (679885773565990689870501608534954124638931613737592995529146804212911279461226833736052560460962994355690327496127143276197149355735099010779991760733829855399) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2ca3d1ff038489eb
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (679885773565990689870501608534954124638931613737592995529146804212911279461226833736052560460962994355690327496127143276197149355735099010779991760733829855399 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (501729385292324541048683253484326030735401545417311988965935328105957159541474947817553928922027807967977997350714161711284278772348667834894333992461897464335542110719781173 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G034082P05AtanShifted.hi) = N3.frac (501729385292324541048683253484326030735401545417311988965935328105957159541474947817553928922027807967977997350714161711284278772348667834894333992461897464335542110719781173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (679885773550366336821347496854584858346151283468646089977654091214498384062188113889302444727921215156466593891183459459860051559070577240903589267338056697689 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (501729385292622551934590424588809702311929929893352883248897679374562506303828595886550534314775781420572892925450187215119776016095433467639426219791957043486978583211857611 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G034082P05AtanShifted.lo) = N3.frac (501729385292622551934590424588809702311929929893352883248897679374562506303828595886550534314775781420572892925450187215119776016095433467639426219791957043486978583211857611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G034082P05AtanPositive.lo = N3.frac (501729385292324541048683253484326030735401545417311988965935328105957159541474947817553928922027807967977997350714161711284278772348667834894333992461897464335542110719781173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_75342ae0c41c35e8
  have hBridge46 : q11EdgeS000G034082P05AtanPositive.hi = N3.frac (501729385292622551934590424588809702311929929893352883248897679374562506303828595886550534314775781420572892925450187215119776016095433467639426219791957043486978583211857611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_df1bfbc30637912f
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (501729385292324541048683253484326030735401545417311988965935328105957159541474947817553928922027807967977997350714161711284278772348667834894333992461897464335542110719781173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (501729385292324541048683253484326030735401545417311988965935328105957159541474947817553928922027807967977997350714161711284278772348667834894333992461897464335542110719781173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G034082P05AtanShifted.hi) = q11EdgeS000G034082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (501729385292622551934590424588809702311929929893352883248897679374562506303828595886550534314775781420572892925450187215119776016095433467639426219791957043486978583211857611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (501729385292622551934590424588809702311929929893352883248897679374562506303828595886550534314775781420572892925450187215119776016095433467639426219791957043486978583211857611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G034082P05AtanShifted.lo) = q11EdgeS000G034082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G034082P05AtanValue_exact : atanI q11EdgeS000G034082P05AtanArgument = q11EdgeS000G034082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G034082P05AtanArgument q11EdgeS000G034082P05AtanMagnitude q11EdgeS000G034082P05AtanPositive q11EdgeS000G034082P05AtanValue
    q11EdgeS000G034082P05AtanMagnitude_exact q11EdgeS000G034082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082P05AtanArgument = N3.frac (956676141550955208973) (37881388962500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (37881388962500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37881388962499999999 rfl
  have hInt7 : (0 : Int) * 37881388962500000000 ≤ (956676141550955208973 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 956676141550955208973 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G034082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G034082P05AtanPositive.lo = N3.frac (501729385292324541048683253484326030735401545417311988965935328105957159541474947817553928922027807967977997350714161711284278772348667834894333992461897464335542110719781173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_75342ae0c41c35e8
  have hBridge10 : q11EdgeS000G034082P05AtanPositive.hi = N3.frac (501729385292622551934590424588809702311929929893352883248897679374562506303828595886550534314775781420572892925450187215119776016095433467639426219791957043486978583211857611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_df1bfbc30637912f
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1683594330629 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (501729385292324541048683253484326030735401545417311988965935328105957159541474947817553928922027807967977997350714161711284278772348667834894333992461897464335542110719781173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 60776330302562953313647683290894305867434896359850582202238579385111992871086860286431640125516129607700953434212464550317446898905169393898660920248662008901416527748661248 rfl
  have hInt13 : (501729385292324541048683253484326030735401545417311988965935328105957159541474947817553928922027807967977997350714161711284278772348667834894333992461897464335542110719781173 : Int) * 1099511627776 < ((1683594330629 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 266890069547840847874672605361548369269450972449060203225038886561311000149021062657383696116306876523102803646956298557705200481337958450739524691447875591098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS000G034082P05AtanPositive.lo) = N3.frac (1683594330629) 1099511627776 := root129_rdn_cert (1683594330629 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1683594330631 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (501729385292622551934590424588809702311929929893352883248897679374562506303828595886550534314775781420572892925450187215119776016095433467639426219791957043486978583211857611 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 60776364710920671647520901760159801049841572553606983443524537451080025165275691741280380471541527963643659583861807244662517513393003696179717596409553087319828135344603135 rfl
  have hInt17 : (501729385292622551934590424588809702311929929893352883248897679374562506303828595886550534314775781420572892925450187215119776016095433467639426219791957043486978583211857611 : Int) * 1099511627776 ≤ (1683594330631 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 266890035139483129540799386892282874087044296255303801983752928495342967854832231202534955770281478167160097497306955863360129866850124148458468015286984512680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS000G034082P05AtanPositive.hi) = N3.frac (1683594330631) 1099511627776 := root129_rup_cert (1683594330631 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G034082P05AtanValue.lo = N3.frac (1683594330629) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G034082P05AtanValue.hi = N3.frac (1683594330631) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1683594330629 : Int) * 1099511627776 = (1683594330629 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G034082P05AtanPositive.lo) = q11EdgeS000G034082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1683594330631 : Int) * 1099511627776 = (1683594330631 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G034082P05AtanPositive.hi) = q11EdgeS000G034082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G034082P05 : EV := ⟨⟨((-863738080493 : Rat) / 1099511627776), ((-431869040245 : Rat) / 549755813888)⟩, ⟨((468168028713 : Rat) / 1099511627776), ((234084014357 : Rat) / 549755813888)⟩, ⟨((1683594330629 : Rat) / 1099511627776), ((1683594330631 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G034082P05AtU_exact : edge q11EdgeS000G034082P05U q11EdgeS000G034082Y = q11EdgeS000G034082P05 := by
  refine q11Edge082_exact q11EdgeS000G034082P05U q11EdgeS000G034082Y q11EdgeS000G034082P05LogArgument q11EdgeS000G034082P05AtanArgument q11EdgeS000G034082P05LogValue q11EdgeS000G034082P05AtanValue q11EdgeS000G034082P05
    q11EdgeS000G034082P05LogArgument_exact q11EdgeS000G034082P05AtanArgument_exact q11EdgeS000G034082P05LogValue_exact q11EdgeS000G034082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082P05U = N3.frac (956676141550955208973) (625437825252677322500) := rfl
  have hBridge5 : q11EdgeS000G034082Y = N3.frac (15152555585000000) (250175130101070929) := rfl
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
  have hInt17 : 0 < (625437825252677322500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 625437825252677322499 rfl
  have hInt18 : (0 : Int) * 625437825252677322500 ≤ (956676141550955208973 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 956676141550955208973 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G034082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250175130101070929 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250175130101070928 rfl
  have hInt22 : (0 : Int) * 250175130101070929 ≤ (15152555585000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15152555585000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G034082P05LogValue.lo = N3.frac (468168028713) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G034082P05LogValue.hi = N3.frac (234084014357) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (468168028713 : Int) * (1099511627776 : Int) = (468168028713 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P05LogValue.lo) = N3.frac (468168028713) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (234084014357 : Int) * (549755813888 : Int) = (234084014357 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P05LogValue.hi) = N3.frac (234084014357) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G034082P05AtanValue.lo = N3.frac (1683594330629) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G034082P05AtanValue.hi = N3.frac (1683594330631) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((468168028713 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-631343599063 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P05LogValue.lo) - (1 : Rat)) = N3.frac (-631343599063) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (625437825252677322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (687676161316252681364056309760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (956676141550955208973 : Int) * (-631343599063 : Int) * (687676161316252681364056309760000 : Int) = (-603991358344484100438521091992299 : Int) * 625437825252677322500 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G034082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P05LogValue.lo) - (1 : Rat))) = N3.frac (-603991358344484100438521091992299) (687676161316252681364056309760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250175130101070929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4297976008226579258525351936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (15152555585000000 : Int) * (1683594330629 : Int) * (4297976008226579258525351936 : Int) = (398605573085106101765078125 : Int) * 250175130101070929 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G034082Y * q11EdgeS000G034082P05AtanValue.lo) = N3.frac (398605573085106101765078125) (4297976008226579258525351936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (687676161316252681364056309760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4297976008226579258525351936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (687676161316252681364056309760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-603991358344484100438521091992299 : Int) * 4297976008226579258525351936 + (398605573085106101765078125 : Int) * 687676161316252681364056309760000) * (687676161316252681364056309760000 : Int) = (-540214466650867124156108591992299 : Int) * 687676161316252681364056309760000 * 4297976008226579258525351936 := rfl
  have hBridge57 : ((q11EdgeS000G034082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082P05AtanValue.lo)) = N3.frac (-540214466650867124156108591992299) (687676161316252681364056309760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((234084014357 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-315671799531 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P05LogValue.hi) - (1 : Rat)) = N3.frac (-315671799531) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (625437825252677322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (343838080658126340682028154880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (956676141550955208973 : Int) * (-315671799531 : Int) * (343838080658126340682028154880000 : Int) = (-301995679171763712148485068391663 : Int) * 625437825252677322500 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS000G034082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P05LogValue.hi) - (1 : Rat))) = N3.frac (-301995679171763712148485068391663) (343838080658126340682028154880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250175130101070929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4297976008226579258525351936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (15152555585000000 : Int) * (1683594330631 : Int) * (4297976008226579258525351936 : Int) = (398605573085579619127109375 : Int) * 250175130101070929 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G034082Y * q11EdgeS000G034082P05AtanValue.hi) = N3.frac (398605573085579619127109375) (4297976008226579258525351936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (343838080658126340682028154880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4297976008226579258525351936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (343838080658126340682028154880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-301995679171763712148485068391663 : Int) * 4297976008226579258525351936 + (398605573085579619127109375 : Int) * 343838080658126340682028154880000) * (343838080658126340682028154880000 : Int) = (-270107233324917342618316318391663 : Int) * 343838080658126340682028154880000 * 4297976008226579258525351936 := rfl
  have hBridge77 : ((q11EdgeS000G034082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082P05AtanValue.hi)) = N3.frac (-270107233324917342618316318391663) (343838080658126340682028154880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (687676161316252681364056309760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-863738080493 : Int) * 687676161316252681364056309760000 ≤ (-540214466650867124156108591992299 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 656132562387501601195309165182976 rfl
  have hInt80 : (-540214466650867124156108591992299 : Int) * 1099511627776 < ((-863738080493 : Int)+1) * 687676161316252681364056309760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31543598928751080168747144577023 rfl
  have hBridge81 : (rdn ((q11EdgeS000G034082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082P05AtanValue.lo))) = N3.frac (-863738080493) 1099511627776 := root129_rdn_cert (-863738080493 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (343838080658126340682028154880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-863738080490 : Int)-1) * 343838080658126340682028154880000 < (-270107233324917342618316318391663 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 207979418343649169588783008448511 rfl
  have hInt84 : (-270107233324917342618316318391663 : Int) * 1099511627776 ≤ (-863738080490 : Int) * 343838080658126340682028154880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 135858662314477171093245146431488 rfl
  have hBridge85 : (rup ((q11EdgeS000G034082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082P05AtanValue.hi))) = N3.frac (-863738080490) 1099511627776 := root129_rup_cert (-863738080490 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G034082P05.g.lo = N3.frac (-863738080493) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-863738080493 : Int) * 1099511627776 = (-863738080493 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G034082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082P05AtanValue.lo))) = q11EdgeS000G034082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G034082P05.g.hi = N3.frac (-431869040245) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-863738080490 : Int) * 549755813888 = (-431869040245 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G034082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082P05AtanValue.hi))) = q11EdgeS000G034082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G034082P05.l.lo = N3.frac (468168028713) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (468168028713 : Int) * 1099511627776 = (468168028713 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P05LogValue.lo) = q11EdgeS000G034082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G034082P05.l.hi = N3.frac (234084014357) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (234084014357 : Int) * 549755813888 = (234084014357 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P05LogValue.hi) = q11EdgeS000G034082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G034082P05.a.lo = N3.frac (1683594330629) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1683594330629 : Int) * 1099511627776 = (1683594330629 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G034082P05AtanValue.lo = q11EdgeS000G034082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G034082P05.a.hi = N3.frac (1683594330631) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1683594330631 : Int) * 1099511627776 = (1683594330631 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G034082P05AtanValue.hi = q11EdgeS000G034082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G034082P05_exact : edge (q11EdgeS000G034082X - pinnedEdge 5) q11EdgeS000G034082Y = q11EdgeS000G034082P05 := by
  rw [q11EdgeS000G034082P05U_exact]
  exact q11EdgeS000G034082P05AtU_exact

end Li2Lean.P0.Q11Data
end
