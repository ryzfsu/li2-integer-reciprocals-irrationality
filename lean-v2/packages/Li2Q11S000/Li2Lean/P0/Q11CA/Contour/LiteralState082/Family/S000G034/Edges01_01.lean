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
def q11EdgeS000G034082P01U : Rat := ((1269395054177293870223 : Rat) / 625437825252677322500)
def q11EdgeS000G034082P01LogArgument : Rat := ((1612798803199503056789027520502649966069729 : Rat) / 391172473256798535086292954305769006250000)
def q11EdgeS000G034082P01AtanArgument : Rat := ((1269395054177293870223 : Rat) / 37881388962500000000)
theorem q11EdgeS000G034082P01U_exact : q11EdgeS000G034082X - pinnedEdge 1 = q11EdgeS000G034082P01U := by
  have hBridge1 : q11EdgeS000G034082X = N3.frac (3007868477294095732321) (1250875650505354645000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (625437825252677322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007868477294095732321 : Int) * 32 - (12 : Int) * 1250875650505354645000) * (625437825252677322500 : Int) = (1269395054177293870223 : Int) * 1250875650505354645000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G034082X - pinnedEdge 1) = N3.frac (1269395054177293870223) (625437825252677322500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G034082P01U = N3.frac (1269395054177293870223) (625437825252677322500) := rfl
  have hInt9 : (625437825252677322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (625437825252677322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1269395054177293870223 : Int) * 625437825252677322500 = (1269395054177293870223 : Int) * 625437825252677322500 := rfl
  have hBridge12 : (q11EdgeS000G034082X - pinnedEdge 1) = q11EdgeS000G034082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G034082P01LogArgument_exact : q11EdgeS000G034082P01U ^ 2 + q11EdgeS000G034082Y ^ 2 = q11EdgeS000G034082P01LogArgument := by
  have hBridge1 : q11EdgeS000G034082P01U = N3.frac (1269395054177293870223) (625437825252677322500) := rfl
  have hInt2 : (625437825252677322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (625437825252677322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (391172473256798535086292954305769006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1269395054177293870223 : Int) * (1269395054177293870223 : Int) * (391172473256798535086292954305769006250000 : Int) = (1611363803569774839962621270502649966069729 : Int) * 625437825252677322500 * 625437825252677322500 := rfl
  have hBridge6 : (q11EdgeS000G034082P01U * q11EdgeS000G034082P01U) = N3.frac (1611363803569774839962621270502649966069729) (391172473256798535086292954305769006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P01U ^ 2) = (q11EdgeS000G034082P01U * q11EdgeS000G034082P01U) := pow_two q11EdgeS000G034082P01U
  have hBridge8 : (q11EdgeS000G034082P01U ^ 2) = N3.frac (1611363803569774839962621270502649966069729) (391172473256798535086292954305769006250000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1611363803569774839962621270502649966069729 : Int) * 62587595721087765613806872688923041 + (229599940756514692225000000000000 : Int) * 391172473256798535086292954305769006250000) * (391172473256798535086292954305769006250000 : Int) = (1612798803199503056789027520502649966069729 : Int) * 391172473256798535086292954305769006250000 * 62587595721087765613806872688923041 := rfl
  have hBridge21 : ((q11EdgeS000G034082P01U ^ 2) + (q11EdgeS000G034082Y ^ 2)) = N3.frac (1612798803199503056789027520502649966069729) (391172473256798535086292954305769006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G034082P01LogArgument = N3.frac (1612798803199503056789027520502649966069729) (391172473256798535086292954305769006250000) := rfl
  have hInt23 : (391172473256798535086292954305769006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (391172473256798535086292954305769006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1612798803199503056789027520502649966069729 : Int) * 391172473256798535086292954305769006250000 = (1612798803199503056789027520502649966069729 : Int) * 391172473256798535086292954305769006250000 := rfl
  have hBridge26 : ((q11EdgeS000G034082P01U ^ 2) + (q11EdgeS000G034082Y ^ 2)) = q11EdgeS000G034082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G034082P01AtanArgument_exact : q11EdgeS000G034082P01U / q11EdgeS000G034082Y = q11EdgeS000G034082P01AtanArgument := by
  have hBridge1 : q11EdgeS000G034082P01U = N3.frac (1269395054177293870223) (625437825252677322500) := rfl
  have hBridge2 : q11EdgeS000G034082Y = N3.frac (15152555585000000) (250175130101070929) := rfl
  have hInt3 : (625437825252677322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250175130101070929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (37881388962500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15152555585000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1269395054177293870223 : Int) * 250175130101070929 * (37881388962500000000 : Int) = (1269395054177293870223 : Int) * 625437825252677322500 * (15152555585000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G034082P01U / q11EdgeS000G034082Y) = N3.frac (1269395054177293870223) (37881388962500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G034082P01AtanArgument = N3.frac (1269395054177293870223) (37881388962500000000) := rfl
  have hInt10 : (37881388962500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (37881388962500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1269395054177293870223 : Int) * 37881388962500000000 = (1269395054177293870223 : Int) * 37881388962500000000 := rfl
  have hBridge13 : (q11EdgeS000G034082P01U / q11EdgeS000G034082Y) = q11EdgeS000G034082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G034082P01LogK : Int := 2
def q11EdgeS000G034082P01LogDown : Rat := ((35416183849 : Rat) / 34359738368)
def q11EdgeS000G034082P01LogUp : Rat := ((1133317883169 : Rat) / 1099511627776)
def q11EdgeS000G034082P01LogY : Rat := ((1056445481 : Rat) / 69775922217)
theorem q11EdgeS000G034082P01LogK_exact : logRed q11EdgeS000G034082P01LogArgument = q11EdgeS000G034082P01LogK := by
  have hBridge1 : q11EdgeS000G034082P01LogArgument = N3.frac (1612798803199503056789027520502649966069729) (391172473256798535086292954305769006250000) := rfl
  have hInt2 : (391172473256798535086292954305769006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-91261045637375306072704462193378451619631 : Int) * 1612798803199503056789027520502649966069729 + (376268053723885213850851427740010271035285 : Int) * 391172473256798535086292954305769006250000 = 1 := rfl
  have hBridge4 : q11EdgeS000G034082P01LogArgument.num = (1612798803199503056789027520502649966069729 : Int) ∧ q11EdgeS000G034082P01LogArgument.den = (391172473256798535086292954305769006250000 : Nat) := N3.canonical hInt2 (-91261045637375306072704462193378451619631) (376268053723885213850851427740010271035285) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1612798803199503056789027520502649966069729 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1612798803199503056789027520502649966069729 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1612798803199503056789027520502649966069729 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 391172473256798535086292954305769006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (391172473256798535086292954305769006250000 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 391172473256798535086292954305769006250000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (391172473256798535086292954305769006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1564689893027194140345171817223076025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1612798803199503056789027520502649966069729 : Int) * 1 * (1564689893027194140345171817223076025000000 : Int) = (1612798803199503056789027520502649966069729 : Int) * 391172473256798535086292954305769006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G034082P01LogArgument / pow2z (2 : Int)) = N3.frac (1612798803199503056789027520502649966069729) (1564689893027194140345171817223076025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1564689893027194140345171817223076025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1564689893027194140345171817223076024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1612798803199503056789027520502649966069729 : Int) * 3 ≤ (4 : Int) * 1564689893027194140345171817223076025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1420363162510267391013604707384354201790813 rfl
  have hBridge42 : (q11EdgeS000G034082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1564689893027194140345171817223076025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1564689893027194140345171817223076024999999 rfl
  have hInt45 : (2 : Int) * 1564689893027194140345171817223076025000000 ≤ (1612798803199503056789027520502649966069729 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1709016623544120889676738927061797848209187 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G034082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 138 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G034082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G034082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1612798803199503056789027520502649966069729 : Int) - (Nat.log2 391172473256798535086292954305769006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G034082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G034082P01LogDown_exact : rdn (q11EdgeS000G034082P01LogArgument / pow2z q11EdgeS000G034082P01LogK) = q11EdgeS000G034082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G034082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G034082P01LogK]
  have hBridge8 : pow2z q11EdgeS000G034082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082P01LogArgument = N3.frac (1612798803199503056789027520502649966069729) (391172473256798535086292954305769006250000) := rfl
  have hInt10 : (391172473256798535086292954305769006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1564689893027194140345171817223076025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1612798803199503056789027520502649966069729 : Int) * 1 * (1564689893027194140345171817223076025000000 : Int) = (1612798803199503056789027520502649966069729 : Int) * 391172473256798535086292954305769006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082P01LogArgument / pow2z q11EdgeS000G034082P01LogK) = N3.frac (1612798803199503056789027520502649966069729) (1564689893027194140345171817223076025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1564689893027194140345171817223076025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1133317883168 : Int) * 1564689893027194140345171817223076025000000 ≤ (1612798803199503056789027520502649966069729 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1126256249827788139421553220347054709192704 rfl
  have hInt18 : (1612798803199503056789027520502649966069729 : Int) * 1099511627776 < ((1133317883168 : Int)+1) * 1564689893027194140345171817223076025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 438433643199406000923618596876021315807295 rfl
  have hBridge19 : (rdn (q11EdgeS000G034082P01LogArgument / pow2z q11EdgeS000G034082P01LogK)) = N3.frac (1133317883168) 1099511627776 := root129_rdn_cert (1133317883168 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G034082P01LogDown = N3.frac (35416183849) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1133317883168 : Int) * 34359738368 = (35416183849 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G034082P01LogArgument / pow2z q11EdgeS000G034082P01LogK)) = q11EdgeS000G034082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G034082P01LogUp_exact : rup (q11EdgeS000G034082P01LogArgument / pow2z q11EdgeS000G034082P01LogK) = q11EdgeS000G034082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G034082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G034082P01LogK]
  have hBridge8 : pow2z q11EdgeS000G034082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082P01LogArgument = N3.frac (1612798803199503056789027520502649966069729) (391172473256798535086292954305769006250000) := rfl
  have hInt10 : (391172473256798535086292954305769006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1564689893027194140345171817223076025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1612798803199503056789027520502649966069729 : Int) * 1 * (1564689893027194140345171817223076025000000 : Int) = (1612798803199503056789027520502649966069729 : Int) * 391172473256798535086292954305769006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082P01LogArgument / pow2z q11EdgeS000G034082P01LogK) = N3.frac (1612798803199503056789027520502649966069729) (1564689893027194140345171817223076025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1564689893027194140345171817223076025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1133317883169 : Int)-1) * 1564689893027194140345171817223076025000000 < (1612798803199503056789027520502649966069729 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1126256249827788139421553220347054709192703 rfl
  have hInt18 : (1612798803199503056789027520502649966069729 : Int) * 1099511627776 ≤ (1133317883169 : Int) * 1564689893027194140345171817223076025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 438433643199406000923618596876021315807296 rfl
  have hBridge19 : (rup (q11EdgeS000G034082P01LogArgument / pow2z q11EdgeS000G034082P01LogK)) = N3.frac (1133317883169) 1099511627776 := root129_rup_cert (1133317883169 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G034082P01LogUp = N3.frac (1133317883169) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1133317883169 : Int) * 1099511627776 = (1133317883169 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G034082P01LogArgument / pow2z q11EdgeS000G034082P01LogK)) = q11EdgeS000G034082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G034082P01LogY_exact : logCoordinate q11EdgeS000G034082P01LogDown = q11EdgeS000G034082P01LogY := by
  have hBridge1 : q11EdgeS000G034082P01LogDown = N3.frac (35416183849) (34359738368) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((35416183849 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (1056445481 : Int) * 34359738368 * 1 := rfl
  have hBridge7 : (q11EdgeS000G034082P01LogDown - (1 : Rat)) = N3.frac (1056445481) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((35416183849 : Int) * 1 + (1 : Int) * 34359738368) * (34359738368 : Int) = (69775922217 : Int) * 34359738368 * 1 := rfl
  have hBridge13 : (q11EdgeS000G034082P01LogDown + (1 : Rat)) = N3.frac (69775922217) (34359738368) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (69775922217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (69775922217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1056445481 : Int) * 34359738368 * (69775922217 : Int) = (1056445481 : Int) * 34359738368 * (69775922217 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G034082P01LogDown - (1 : Rat)) / (q11EdgeS000G034082P01LogDown + (1 : Rat))) = N3.frac (1056445481) (69775922217) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G034082P01LogDown = ((q11EdgeS000G034082P01LogDown - (1 : Rat)) / (q11EdgeS000G034082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G034082P01LogDown = N3.frac (1056445481) (69775922217) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G034082P01LogY = N3.frac (1056445481) (69775922217) := rfl
  have hInt23 : (69775922217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (69775922217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1056445481 : Int) * 69775922217 = (1056445481 : Int) * 69775922217 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G034082P01LogDown = q11EdgeS000G034082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G034082P01LogH0 : Rat := ((16718958534273832453671883534063940511314725034396084978624031831815405021874908611520000985118755072426494516 : Rat) / 16717680926558935896604204304695962973998750341940841129750810963998987075583618865879472040793851922988543855)
def q11EdgeS000G034082P01LogH1 : Rat := ((1144730742331121973416656637874596746679145053266203225943115830469838994414674481261301 : Rat) / 3433719870119876497506486161621436507216800941910936290811715398908171815127745221213695)
def q11EdgeS000G034082P01LogH2 : Rat := ((141076541761108280901622154462187859370399215981379241898026025376 : Rat) / 705267207709707807818203553648405586078466431403758755640647994255)
def q11EdgeS000G034082P01LogH3 : Rat := ((28976768860244224043534682105566691952629535 : Rat) / 202801216849001806101367154456515241489142213)
def q11EdgeS000G034082P01LogH4 : Rat := ((661302681815433383188 : Rat) / 5950608059284575127331)
def q11EdgeS000G034082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G034082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G034082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G034082P01LogP1 : Rat := ((1116077054325321361 : Rat) / 4868679321232834195089)
def q11EdgeS000G034082P01LogP2 : Rat := ((1245627991191486328482134975922892321 : Rat) / 23704038333000211102757199871540742511717921)
def q11EdgeS000G034082P01LogP3 : Rat := ((1390216819194161404767727839553083807333839894924168881 : Rat) / 115407361261588550370251490597011823176476325138796887286651489969)
def q11EdgeS000G034082P01LogP4 : Rat := ((1551589092439737542339002752894899561945254480383542534077784186160767041 : Rat) / 561881433292343426864697735538053246635476517767244120314644338003155387929994672562241)
def q11EdgeS000G034082P01LogP5 : Rat := ((1731692983813441024052164689505348973676265545197098936566949840525670080805675312582062801 : Rat) / 2735620515255098601262506158950248486654340965044864912141041794108925157822773996234822697584448496489034449)
def q11EdgeS000G034082P01LogP6 : Rat := ((1932702804370331662055222713023838551568552544301597911031101491075272464900083995471800053396365348608792161 : Rat) / 13318859033362809600521164557044499255499620530983821472143552624965961707201661189437621002957335905470405855386929707447707620961)
theorem q11EdgeS000G034082P01LogH6_exact : hsum (q11EdgeS000G034082P01LogY ^ 2) 6 0 = q11EdgeS000G034082P01LogH6 := by
  have hBridge1 : q11EdgeS000G034082P01LogY = N3.frac (1056445481) (69775922217) := rfl
  have hInt2 : (69775922217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (69775922217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4868679321232834195089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1056445481 : Int) * (1056445481 : Int) * (4868679321232834195089 : Int) = (1116077054325321361 : Int) * 69775922217 * 69775922217 := rfl
  have hBridge6 : (q11EdgeS000G034082P01LogY * q11EdgeS000G034082P01LogY) = N3.frac (1116077054325321361) (4868679321232834195089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P01LogY ^ 2) = (q11EdgeS000G034082P01LogY * q11EdgeS000G034082P01LogY) := pow_two q11EdgeS000G034082P01LogY
  have hBridge8 : (q11EdgeS000G034082P01LogY ^ 2) = N3.frac (1116077054325321361) (4868679321232834195089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G034082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G034082P01LogH5_exact : hsum (q11EdgeS000G034082P01LogY ^ 2) 5 1 = q11EdgeS000G034082P01LogH5 := by
  have hBridge1 : q11EdgeS000G034082P01LogY = N3.frac (1056445481) (69775922217) := rfl
  have hInt2 : (69775922217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (69775922217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4868679321232834195089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1056445481 : Int) * (1056445481 : Int) * (4868679321232834195089 : Int) = (1116077054325321361 : Int) * 69775922217 * 69775922217 := rfl
  have hBridge6 : (q11EdgeS000G034082P01LogY * q11EdgeS000G034082P01LogY) = N3.frac (1116077054325321361) (4868679321232834195089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P01LogY ^ 2) = (q11EdgeS000G034082P01LogY * q11EdgeS000G034082P01LogY) := pow_two q11EdgeS000G034082P01LogY
  have hBridge8 : (q11EdgeS000G034082P01LogY ^ 2) = N3.frac (1116077054325321361) (4868679321232834195089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4868679321232834195089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1116077054325321361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4868679321232834195089 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G034082P01LogY ^ 2) * q11EdgeS000G034082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G034082P01LogY ^ 2) * q11EdgeS000G034082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G034082P01LogY ^ 2) * q11EdgeS000G034082P01LogH6)) = q11EdgeS000G034082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082P01LogY ^ 2) 5 0 q11EdgeS000G034082P01LogH6 q11EdgeS000G034082P01LogH5 q11EdgeS000G034082P01LogH6_exact hBridge32
theorem q11EdgeS000G034082P01LogH4_exact : hsum (q11EdgeS000G034082P01LogY ^ 2) 4 2 = q11EdgeS000G034082P01LogH4 := by
  have hBridge1 : q11EdgeS000G034082P01LogY = N3.frac (1056445481) (69775922217) := rfl
  have hInt2 : (69775922217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (69775922217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4868679321232834195089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1056445481 : Int) * (1056445481 : Int) * (4868679321232834195089 : Int) = (1116077054325321361 : Int) * 69775922217 * 69775922217 := rfl
  have hBridge6 : (q11EdgeS000G034082P01LogY * q11EdgeS000G034082P01LogY) = N3.frac (1116077054325321361) (4868679321232834195089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P01LogY ^ 2) = (q11EdgeS000G034082P01LogY * q11EdgeS000G034082P01LogY) := pow_two q11EdgeS000G034082P01LogY
  have hBridge8 : (q11EdgeS000G034082P01LogY ^ 2) = N3.frac (1116077054325321361) (4868679321232834195089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082P01LogH4 = N3.frac (661302681815433383188) (5950608059284575127331) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4868679321232834195089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (53555472533561176145979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1116077054325321361 : Int) * (1 : Int) * (53555472533561176145979 : Int) = (1116077054325321361 : Int) * 4868679321232834195089 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G034082P01LogY ^ 2) * q11EdgeS000G034082P01LogH5) = N3.frac (1116077054325321361) (53555472533561176145979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (53555472533561176145979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5950608059284575127331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 53555472533561176145979 + (1116077054325321361 : Int) * 9) * (5950608059284575127331 : Int) = (661302681815433383188 : Int) * 9 * 53555472533561176145979 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G034082P01LogY ^ 2) * q11EdgeS000G034082P01LogH5)) = N3.frac (661302681815433383188) (5950608059284575127331) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5950608059284575127331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5950608059284575127331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (661302681815433383188 : Int) * 5950608059284575127331 = (661302681815433383188 : Int) * 5950608059284575127331 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G034082P01LogY ^ 2) * q11EdgeS000G034082P01LogH5)) = q11EdgeS000G034082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082P01LogY ^ 2) 4 1 q11EdgeS000G034082P01LogH5 q11EdgeS000G034082P01LogH4 q11EdgeS000G034082P01LogH5_exact hBridge32
theorem q11EdgeS000G034082P01LogH3_exact : hsum (q11EdgeS000G034082P01LogY ^ 2) 3 3 = q11EdgeS000G034082P01LogH3 := by
  have hBridge1 : q11EdgeS000G034082P01LogY = N3.frac (1056445481) (69775922217) := rfl
  have hInt2 : (69775922217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (69775922217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4868679321232834195089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1056445481 : Int) * (1056445481 : Int) * (4868679321232834195089 : Int) = (1116077054325321361 : Int) * 69775922217 * 69775922217 := rfl
  have hBridge6 : (q11EdgeS000G034082P01LogY * q11EdgeS000G034082P01LogY) = N3.frac (1116077054325321361) (4868679321232834195089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P01LogY ^ 2) = (q11EdgeS000G034082P01LogY * q11EdgeS000G034082P01LogY) := pow_two q11EdgeS000G034082P01LogY
  have hBridge8 : (q11EdgeS000G034082P01LogY ^ 2) = N3.frac (1116077054325321361) (4868679321232834195089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082P01LogH3 = N3.frac (28976768860244224043534682105566691952629535) (202801216849001806101367154456515241489142213) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082P01LogH4 = N3.frac (661302681815433383188) (5950608059284575127331) := rfl
  have hInt19 : (4868679321232834195089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5950608059284575127331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (28971602407000258014481022065216463069877459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1116077054325321361 : Int) * (661302681815433383188 : Int) * (28971602407000258014481022065216463069877459 : Int) = (738064749138004150522862907175554678868 : Int) * 4868679321232834195089 * 5950608059284575127331 := rfl
  have hBridge23 : ((q11EdgeS000G034082P01LogY ^ 2) * q11EdgeS000G034082P01LogH4) = N3.frac (738064749138004150522862907175554678868) (28971602407000258014481022065216463069877459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (28971602407000258014481022065216463069877459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (202801216849001806101367154456515241489142213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 28971602407000258014481022065216463069877459 + (738064749138004150522862907175554678868 : Int) * 7) * (202801216849001806101367154456515241489142213 : Int) = (28976768860244224043534682105566691952629535 : Int) * 7 * 28971602407000258014481022065216463069877459 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G034082P01LogY ^ 2) * q11EdgeS000G034082P01LogH4)) = N3.frac (28976768860244224043534682105566691952629535) (202801216849001806101367154456515241489142213) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (202801216849001806101367154456515241489142213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (202801216849001806101367154456515241489142213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (28976768860244224043534682105566691952629535 : Int) * 202801216849001806101367154456515241489142213 = (28976768860244224043534682105566691952629535 : Int) * 202801216849001806101367154456515241489142213 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G034082P01LogY ^ 2) * q11EdgeS000G034082P01LogH4)) = q11EdgeS000G034082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082P01LogY ^ 2) 3 2 q11EdgeS000G034082P01LogH4 q11EdgeS000G034082P01LogH3 q11EdgeS000G034082P01LogH4_exact hBridge32
theorem q11EdgeS000G034082P01LogH2_exact : hsum (q11EdgeS000G034082P01LogY ^ 2) 2 4 = q11EdgeS000G034082P01LogH2 := by
  have hBridge1 : q11EdgeS000G034082P01LogY = N3.frac (1056445481) (69775922217) := rfl
  have hInt2 : (69775922217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (69775922217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4868679321232834195089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1056445481 : Int) * (1056445481 : Int) * (4868679321232834195089 : Int) = (1116077054325321361 : Int) * 69775922217 * 69775922217 := rfl
  have hBridge6 : (q11EdgeS000G034082P01LogY * q11EdgeS000G034082P01LogY) = N3.frac (1116077054325321361) (4868679321232834195089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P01LogY ^ 2) = (q11EdgeS000G034082P01LogY * q11EdgeS000G034082P01LogY) := pow_two q11EdgeS000G034082P01LogY
  have hBridge8 : (q11EdgeS000G034082P01LogY ^ 2) = N3.frac (1116077054325321361) (4868679321232834195089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082P01LogH2 = N3.frac (141076541761108280901622154462187859370399215981379241898026025376) (705267207709707807818203553648405586078466431403758755640647994255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082P01LogH3 = N3.frac (28976768860244224043534682105566691952629535) (202801216849001806101367154456515241489142213) := rfl
  have hInt19 : (4868679321232834195089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (202801216849001806101367154456515241489142213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (141053441541941561563640710729681117215693286280751751128129598851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1116077054325321361 : Int) * (28976768860244224043534682105566691952629535 : Int) * (141053441541941561563640710729681117215693286280751751128129598851 : Int) = (4620043833343867596288746501348430941185940125498153979285305 : Int) * 4868679321232834195089 * 202801216849001806101367154456515241489142213 := rfl
  have hBridge23 : ((q11EdgeS000G034082P01LogY ^ 2) * q11EdgeS000G034082P01LogH3) = N3.frac (4620043833343867596288746501348430941185940125498153979285305) (141053441541941561563640710729681117215693286280751751128129598851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (141053441541941561563640710729681117215693286280751751128129598851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (705267207709707807818203553648405586078466431403758755640647994255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 141053441541941561563640710729681117215693286280751751128129598851 + (4620043833343867596288746501348430941185940125498153979285305 : Int) * 5) * (705267207709707807818203553648405586078466431403758755640647994255 : Int) = (141076541761108280901622154462187859370399215981379241898026025376 : Int) * 5 * 141053441541941561563640710729681117215693286280751751128129598851 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G034082P01LogY ^ 2) * q11EdgeS000G034082P01LogH3)) = N3.frac (141076541761108280901622154462187859370399215981379241898026025376) (705267207709707807818203553648405586078466431403758755640647994255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (705267207709707807818203553648405586078466431403758755640647994255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (705267207709707807818203553648405586078466431403758755640647994255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (141076541761108280901622154462187859370399215981379241898026025376 : Int) * 705267207709707807818203553648405586078466431403758755640647994255 = (141076541761108280901622154462187859370399215981379241898026025376 : Int) * 705267207709707807818203553648405586078466431403758755640647994255 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G034082P01LogY ^ 2) * q11EdgeS000G034082P01LogH3)) = q11EdgeS000G034082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082P01LogY ^ 2) 2 3 q11EdgeS000G034082P01LogH3 q11EdgeS000G034082P01LogH2 q11EdgeS000G034082P01LogH3_exact hBridge32
theorem q11EdgeS000G034082P01LogH1_exact : hsum (q11EdgeS000G034082P01LogY ^ 2) 1 5 = q11EdgeS000G034082P01LogH1 := by
  have hBridge1 : q11EdgeS000G034082P01LogY = N3.frac (1056445481) (69775922217) := rfl
  have hInt2 : (69775922217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (69775922217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4868679321232834195089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1056445481 : Int) * (1056445481 : Int) * (4868679321232834195089 : Int) = (1116077054325321361 : Int) * 69775922217 * 69775922217 := rfl
  have hBridge6 : (q11EdgeS000G034082P01LogY * q11EdgeS000G034082P01LogY) = N3.frac (1116077054325321361) (4868679321232834195089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P01LogY ^ 2) = (q11EdgeS000G034082P01LogY * q11EdgeS000G034082P01LogY) := pow_two q11EdgeS000G034082P01LogY
  have hBridge8 : (q11EdgeS000G034082P01LogY ^ 2) = N3.frac (1116077054325321361) (4868679321232834195089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082P01LogH1 = N3.frac (1144730742331121973416656637874596746679145053266203225943115830469838994414674481261301) (3433719870119876497506486161621436507216800941910936290811715398908171815127745221213695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082P01LogH2 = N3.frac (141076541761108280901622154462187859370399215981379241898026025376) (705267207709707807818203553648405586078466431403758755640647994255) := rfl
  have hInt19 : (4868679321232834195089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (705267207709707807818203553648405586078466431403758755640647994255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3433719870119876497506486161621436507216800941910936290811715398908171815127745221213695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1116077054325321361 : Int) * (141076541761108280901622154462187859370399215981379241898026025376 : Int) * (3433719870119876497506486161621436507216800941910936290811715398908171815127745221213695 : Int) = (157452291163140914494584000784577606878072629224462339210697500448389372092740856736 : Int) * 4868679321232834195089 * 705267207709707807818203553648405586078466431403758755640647994255 := rfl
  have hBridge23 : ((q11EdgeS000G034082P01LogY ^ 2) * q11EdgeS000G034082P01LogH2) = N3.frac (157452291163140914494584000784577606878072629224462339210697500448389372092740856736) (3433719870119876497506486161621436507216800941910936290811715398908171815127745221213695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3433719870119876497506486161621436507216800941910936290811715398908171815127745221213695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3433719870119876497506486161621436507216800941910936290811715398908171815127745221213695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3433719870119876497506486161621436507216800941910936290811715398908171815127745221213695 + (157452291163140914494584000784577606878072629224462339210697500448389372092740856736 : Int) * 3) * (3433719870119876497506486161621436507216800941910936290811715398908171815127745221213695 : Int) = (1144730742331121973416656637874596746679145053266203225943115830469838994414674481261301 : Int) * 3 * 3433719870119876497506486161621436507216800941910936290811715398908171815127745221213695 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G034082P01LogY ^ 2) * q11EdgeS000G034082P01LogH2)) = N3.frac (1144730742331121973416656637874596746679145053266203225943115830469838994414674481261301) (3433719870119876497506486161621436507216800941910936290811715398908171815127745221213695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3433719870119876497506486161621436507216800941910936290811715398908171815127745221213695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3433719870119876497506486161621436507216800941910936290811715398908171815127745221213695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1144730742331121973416656637874596746679145053266203225943115830469838994414674481261301 : Int) * 3433719870119876497506486161621436507216800941910936290811715398908171815127745221213695 = (1144730742331121973416656637874596746679145053266203225943115830469838994414674481261301 : Int) * 3433719870119876497506486161621436507216800941910936290811715398908171815127745221213695 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G034082P01LogY ^ 2) * q11EdgeS000G034082P01LogH2)) = q11EdgeS000G034082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082P01LogY ^ 2) 1 4 q11EdgeS000G034082P01LogH2 q11EdgeS000G034082P01LogH1 q11EdgeS000G034082P01LogH2_exact hBridge32
theorem q11EdgeS000G034082P01LogH0_exact : hsum (q11EdgeS000G034082P01LogY ^ 2) 0 6 = q11EdgeS000G034082P01LogH0 := by
  have hBridge1 : q11EdgeS000G034082P01LogY = N3.frac (1056445481) (69775922217) := rfl
  have hInt2 : (69775922217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (69775922217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4868679321232834195089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1056445481 : Int) * (1056445481 : Int) * (4868679321232834195089 : Int) = (1116077054325321361 : Int) * 69775922217 * 69775922217 := rfl
  have hBridge6 : (q11EdgeS000G034082P01LogY * q11EdgeS000G034082P01LogY) = N3.frac (1116077054325321361) (4868679321232834195089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P01LogY ^ 2) = (q11EdgeS000G034082P01LogY * q11EdgeS000G034082P01LogY) := pow_two q11EdgeS000G034082P01LogY
  have hBridge8 : (q11EdgeS000G034082P01LogY ^ 2) = N3.frac (1116077054325321361) (4868679321232834195089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082P01LogH0 = N3.frac (16718958534273832453671883534063940511314725034396084978624031831815405021874908611520000985118755072426494516) (16717680926558935896604204304695962973998750341940841129750810963998987075583618865879472040793851922988543855) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082P01LogH1 = N3.frac (1144730742331121973416656637874596746679145053266203225943115830469838994414674481261301) (3433719870119876497506486161621436507216800941910936290811715398908171815127745221213695) := rfl
  have hInt19 : (4868679321232834195089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3433719870119876497506486161621436507216800941910936290811715398908171815127745221213695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16717680926558935896604204304695962973998750341940841129750810963998987075583618865879472040793851922988543855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1116077054325321361 : Int) * (1144730742331121973416656637874596746679145053266203225943115830469838994414674481261301 : Int) * (16717680926558935896604204304695962973998750341940841129750810963998987075583618865879472040793851922988543855 : Int) = (1277607714896557067679229367977537315974692455243848873220867816417946291289745640528944324903149437950661 : Int) * 4868679321232834195089 * 3433719870119876497506486161621436507216800941910936290811715398908171815127745221213695 := rfl
  have hBridge23 : ((q11EdgeS000G034082P01LogY ^ 2) * q11EdgeS000G034082P01LogH1) = N3.frac (1277607714896557067679229367977537315974692455243848873220867816417946291289745640528944324903149437950661) (16717680926558935896604204304695962973998750341940841129750810963998987075583618865879472040793851922988543855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16717680926558935896604204304695962973998750341940841129750810963998987075583618865879472040793851922988543855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16717680926558935896604204304695962973998750341940841129750810963998987075583618865879472040793851922988543855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16717680926558935896604204304695962973998750341940841129750810963998987075583618865879472040793851922988543855 + (1277607714896557067679229367977537315974692455243848873220867816417946291289745640528944324903149437950661 : Int) * 1) * (16717680926558935896604204304695962973998750341940841129750810963998987075583618865879472040793851922988543855 : Int) = (16718958534273832453671883534063940511314725034396084978624031831815405021874908611520000985118755072426494516 : Int) * 1 * 16717680926558935896604204304695962973998750341940841129750810963998987075583618865879472040793851922988543855 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G034082P01LogY ^ 2) * q11EdgeS000G034082P01LogH1)) = N3.frac (16718958534273832453671883534063940511314725034396084978624031831815405021874908611520000985118755072426494516) (16717680926558935896604204304695962973998750341940841129750810963998987075583618865879472040793851922988543855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16717680926558935896604204304695962973998750341940841129750810963998987075583618865879472040793851922988543855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16717680926558935896604204304695962973998750341940841129750810963998987075583618865879472040793851922988543855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16718958534273832453671883534063940511314725034396084978624031831815405021874908611520000985118755072426494516 : Int) * 16717680926558935896604204304695962973998750341940841129750810963998987075583618865879472040793851922988543855 = (16718958534273832453671883534063940511314725034396084978624031831815405021874908611520000985118755072426494516 : Int) * 16717680926558935896604204304695962973998750341940841129750810963998987075583618865879472040793851922988543855 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G034082P01LogY ^ 2) * q11EdgeS000G034082P01LogH1)) = q11EdgeS000G034082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082P01LogY ^ 2) 0 5 q11EdgeS000G034082P01LogH1 q11EdgeS000G034082P01LogH0 q11EdgeS000G034082P01LogH1_exact hBridge32
theorem q11EdgeS000G034082P01LogP0_exact : (q11EdgeS000G034082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G034082P01LogP0 := by
  have hBridge1 : q11EdgeS000G034082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G034082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G034082P01LogP1_exact : (q11EdgeS000G034082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G034082P01LogP1 := by
  have hBridge1 : q11EdgeS000G034082P01LogP1 = N3.frac (1116077054325321361) (4868679321232834195089) := rfl
  have hBridge2 : q11EdgeS000G034082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G034082P01LogY = N3.frac (1056445481) (69775922217) := rfl
  have hInt4 : (69775922217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (69775922217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4868679321232834195089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1056445481 : Int) * (1056445481 : Int) * (4868679321232834195089 : Int) = (1116077054325321361 : Int) * 69775922217 * 69775922217 := rfl
  have hBridge8 : (q11EdgeS000G034082P01LogY * q11EdgeS000G034082P01LogY) = N3.frac (1116077054325321361) (4868679321232834195089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P01LogY ^ 2) = (q11EdgeS000G034082P01LogY * q11EdgeS000G034082P01LogY) := pow_two q11EdgeS000G034082P01LogY
  have hBridge10 : (q11EdgeS000G034082P01LogY ^ 2) = N3.frac (1116077054325321361) (4868679321232834195089) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4868679321232834195089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4868679321232834195089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1116077054325321361 : Int) * (4868679321232834195089 : Int) = (1116077054325321361 : Int) * 1 * 4868679321232834195089 := rfl
  have hBridge15 : (q11EdgeS000G034082P01LogP0 * (q11EdgeS000G034082P01LogY ^ 2)) = N3.frac (1116077054325321361) (4868679321232834195089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4868679321232834195089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4868679321232834195089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1116077054325321361 : Int) * 4868679321232834195089 = (1116077054325321361 : Int) * 4868679321232834195089 := rfl
  have hBridge19 : (q11EdgeS000G034082P01LogP0 * (q11EdgeS000G034082P01LogY ^ 2)) = q11EdgeS000G034082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P01LogY ^ 2) 0 q11EdgeS000G034082P01LogP0 q11EdgeS000G034082P01LogP1 q11EdgeS000G034082P01LogP0_exact hBridge19
theorem q11EdgeS000G034082P01LogP2_exact : (q11EdgeS000G034082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G034082P01LogP2 := by
  have hBridge1 : q11EdgeS000G034082P01LogP2 = N3.frac (1245627991191486328482134975922892321) (23704038333000211102757199871540742511717921) := rfl
  have hBridge2 : q11EdgeS000G034082P01LogP1 = N3.frac (1116077054325321361) (4868679321232834195089) := rfl
  have hBridge3 : q11EdgeS000G034082P01LogY = N3.frac (1056445481) (69775922217) := rfl
  have hInt4 : (69775922217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (69775922217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4868679321232834195089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1056445481 : Int) * (1056445481 : Int) * (4868679321232834195089 : Int) = (1116077054325321361 : Int) * 69775922217 * 69775922217 := rfl
  have hBridge8 : (q11EdgeS000G034082P01LogY * q11EdgeS000G034082P01LogY) = N3.frac (1116077054325321361) (4868679321232834195089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P01LogY ^ 2) = (q11EdgeS000G034082P01LogY * q11EdgeS000G034082P01LogY) := pow_two q11EdgeS000G034082P01LogY
  have hBridge10 : (q11EdgeS000G034082P01LogY ^ 2) = N3.frac (1116077054325321361) (4868679321232834195089) := hBridge9.trans hBridge8
  have hInt11 : (4868679321232834195089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4868679321232834195089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (23704038333000211102757199871540742511717921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1116077054325321361 : Int) * (1116077054325321361 : Int) * (23704038333000211102757199871540742511717921 : Int) = (1245627991191486328482134975922892321 : Int) * 4868679321232834195089 * 4868679321232834195089 := rfl
  have hBridge15 : (q11EdgeS000G034082P01LogP1 * (q11EdgeS000G034082P01LogY ^ 2)) = N3.frac (1245627991191486328482134975922892321) (23704038333000211102757199871540742511717921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (23704038333000211102757199871540742511717921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (23704038333000211102757199871540742511717921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1245627991191486328482134975922892321 : Int) * 23704038333000211102757199871540742511717921 = (1245627991191486328482134975922892321 : Int) * 23704038333000211102757199871540742511717921 := rfl
  have hBridge19 : (q11EdgeS000G034082P01LogP1 * (q11EdgeS000G034082P01LogY ^ 2)) = q11EdgeS000G034082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P01LogY ^ 2) 1 q11EdgeS000G034082P01LogP1 q11EdgeS000G034082P01LogP2 q11EdgeS000G034082P01LogP1_exact hBridge19
theorem q11EdgeS000G034082P01LogP3_exact : (q11EdgeS000G034082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G034082P01LogP3 := by
  have hBridge1 : q11EdgeS000G034082P01LogP3 = N3.frac (1390216819194161404767727839553083807333839894924168881) (115407361261588550370251490597011823176476325138796887286651489969) := rfl
  have hBridge2 : q11EdgeS000G034082P01LogP2 = N3.frac (1245627991191486328482134975922892321) (23704038333000211102757199871540742511717921) := rfl
  have hBridge3 : q11EdgeS000G034082P01LogY = N3.frac (1056445481) (69775922217) := rfl
  have hInt4 : (69775922217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (69775922217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4868679321232834195089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1056445481 : Int) * (1056445481 : Int) * (4868679321232834195089 : Int) = (1116077054325321361 : Int) * 69775922217 * 69775922217 := rfl
  have hBridge8 : (q11EdgeS000G034082P01LogY * q11EdgeS000G034082P01LogY) = N3.frac (1116077054325321361) (4868679321232834195089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P01LogY ^ 2) = (q11EdgeS000G034082P01LogY * q11EdgeS000G034082P01LogY) := pow_two q11EdgeS000G034082P01LogY
  have hBridge10 : (q11EdgeS000G034082P01LogY ^ 2) = N3.frac (1116077054325321361) (4868679321232834195089) := hBridge9.trans hBridge8
  have hInt11 : (23704038333000211102757199871540742511717921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4868679321232834195089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (115407361261588550370251490597011823176476325138796887286651489969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1245627991191486328482134975922892321 : Int) * (1116077054325321361 : Int) * (115407361261588550370251490597011823176476325138796887286651489969 : Int) = (1390216819194161404767727839553083807333839894924168881 : Int) * 23704038333000211102757199871540742511717921 * 4868679321232834195089 := rfl
  have hBridge15 : (q11EdgeS000G034082P01LogP2 * (q11EdgeS000G034082P01LogY ^ 2)) = N3.frac (1390216819194161404767727839553083807333839894924168881) (115407361261588550370251490597011823176476325138796887286651489969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (115407361261588550370251490597011823176476325138796887286651489969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (115407361261588550370251490597011823176476325138796887286651489969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1390216819194161404767727839553083807333839894924168881 : Int) * 115407361261588550370251490597011823176476325138796887286651489969 = (1390216819194161404767727839553083807333839894924168881 : Int) * 115407361261588550370251490597011823176476325138796887286651489969 := rfl
  have hBridge19 : (q11EdgeS000G034082P01LogP2 * (q11EdgeS000G034082P01LogY ^ 2)) = q11EdgeS000G034082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P01LogY ^ 2) 2 q11EdgeS000G034082P01LogP2 q11EdgeS000G034082P01LogP3 q11EdgeS000G034082P01LogP2_exact hBridge19
theorem q11EdgeS000G034082P01LogP4_exact : (q11EdgeS000G034082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G034082P01LogP4 := by
  have hBridge1 : q11EdgeS000G034082P01LogP4 = N3.frac (1551589092439737542339002752894899561945254480383542534077784186160767041) (561881433292343426864697735538053246635476517767244120314644338003155387929994672562241) := rfl
  have hBridge2 : q11EdgeS000G034082P01LogP3 = N3.frac (1390216819194161404767727839553083807333839894924168881) (115407361261588550370251490597011823176476325138796887286651489969) := rfl
  have hBridge3 : q11EdgeS000G034082P01LogY = N3.frac (1056445481) (69775922217) := rfl
  have hInt4 : (69775922217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (69775922217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4868679321232834195089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1056445481 : Int) * (1056445481 : Int) * (4868679321232834195089 : Int) = (1116077054325321361 : Int) * 69775922217 * 69775922217 := rfl
  have hBridge8 : (q11EdgeS000G034082P01LogY * q11EdgeS000G034082P01LogY) = N3.frac (1116077054325321361) (4868679321232834195089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P01LogY ^ 2) = (q11EdgeS000G034082P01LogY * q11EdgeS000G034082P01LogY) := pow_two q11EdgeS000G034082P01LogY
  have hBridge10 : (q11EdgeS000G034082P01LogY ^ 2) = N3.frac (1116077054325321361) (4868679321232834195089) := hBridge9.trans hBridge8
  have hInt11 : (115407361261588550370251490597011823176476325138796887286651489969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4868679321232834195089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (561881433292343426864697735538053246635476517767244120314644338003155387929994672562241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1390216819194161404767727839553083807333839894924168881 : Int) * (1116077054325321361 : Int) * (561881433292343426864697735538053246635476517767244120314644338003155387929994672562241 : Int) = (1551589092439737542339002752894899561945254480383542534077784186160767041 : Int) * 115407361261588550370251490597011823176476325138796887286651489969 * 4868679321232834195089 := rfl
  have hBridge15 : (q11EdgeS000G034082P01LogP3 * (q11EdgeS000G034082P01LogY ^ 2)) = N3.frac (1551589092439737542339002752894899561945254480383542534077784186160767041) (561881433292343426864697735538053246635476517767244120314644338003155387929994672562241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (561881433292343426864697735538053246635476517767244120314644338003155387929994672562241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (561881433292343426864697735538053246635476517767244120314644338003155387929994672562241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1551589092439737542339002752894899561945254480383542534077784186160767041 : Int) * 561881433292343426864697735538053246635476517767244120314644338003155387929994672562241 = (1551589092439737542339002752894899561945254480383542534077784186160767041 : Int) * 561881433292343426864697735538053246635476517767244120314644338003155387929994672562241 := rfl
  have hBridge19 : (q11EdgeS000G034082P01LogP3 * (q11EdgeS000G034082P01LogY ^ 2)) = q11EdgeS000G034082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P01LogY ^ 2) 3 q11EdgeS000G034082P01LogP3 q11EdgeS000G034082P01LogP4 q11EdgeS000G034082P01LogP3_exact hBridge19
theorem q11EdgeS000G034082P01LogP5_exact : (q11EdgeS000G034082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G034082P01LogP5 := by
  have hBridge1 : q11EdgeS000G034082P01LogP5 = N3.frac (1731692983813441024052164689505348973676265545197098936566949840525670080805675312582062801) (2735620515255098601262506158950248486654340965044864912141041794108925157822773996234822697584448496489034449) := rfl
  have hBridge2 : q11EdgeS000G034082P01LogP4 = N3.frac (1551589092439737542339002752894899561945254480383542534077784186160767041) (561881433292343426864697735538053246635476517767244120314644338003155387929994672562241) := rfl
  have hBridge3 : q11EdgeS000G034082P01LogY = N3.frac (1056445481) (69775922217) := rfl
  have hInt4 : (69775922217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (69775922217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4868679321232834195089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1056445481 : Int) * (1056445481 : Int) * (4868679321232834195089 : Int) = (1116077054325321361 : Int) * 69775922217 * 69775922217 := rfl
  have hBridge8 : (q11EdgeS000G034082P01LogY * q11EdgeS000G034082P01LogY) = N3.frac (1116077054325321361) (4868679321232834195089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P01LogY ^ 2) = (q11EdgeS000G034082P01LogY * q11EdgeS000G034082P01LogY) := pow_two q11EdgeS000G034082P01LogY
  have hBridge10 : (q11EdgeS000G034082P01LogY ^ 2) = N3.frac (1116077054325321361) (4868679321232834195089) := hBridge9.trans hBridge8
  have hInt11 : (561881433292343426864697735538053246635476517767244120314644338003155387929994672562241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4868679321232834195089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2735620515255098601262506158950248486654340965044864912141041794108925157822773996234822697584448496489034449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1551589092439737542339002752894899561945254480383542534077784186160767041 : Int) * (1116077054325321361 : Int) * (2735620515255098601262506158950248486654340965044864912141041794108925157822773996234822697584448496489034449 : Int) = (1731692983813441024052164689505348973676265545197098936566949840525670080805675312582062801 : Int) * 561881433292343426864697735538053246635476517767244120314644338003155387929994672562241 * 4868679321232834195089 := rfl
  have hBridge15 : (q11EdgeS000G034082P01LogP4 * (q11EdgeS000G034082P01LogY ^ 2)) = N3.frac (1731692983813441024052164689505348973676265545197098936566949840525670080805675312582062801) (2735620515255098601262506158950248486654340965044864912141041794108925157822773996234822697584448496489034449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2735620515255098601262506158950248486654340965044864912141041794108925157822773996234822697584448496489034449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2735620515255098601262506158950248486654340965044864912141041794108925157822773996234822697584448496489034449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1731692983813441024052164689505348973676265545197098936566949840525670080805675312582062801 : Int) * 2735620515255098601262506158950248486654340965044864912141041794108925157822773996234822697584448496489034449 = (1731692983813441024052164689505348973676265545197098936566949840525670080805675312582062801 : Int) * 2735620515255098601262506158950248486654340965044864912141041794108925157822773996234822697584448496489034449 := rfl
  have hBridge19 : (q11EdgeS000G034082P01LogP4 * (q11EdgeS000G034082P01LogY ^ 2)) = q11EdgeS000G034082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P01LogY ^ 2) 4 q11EdgeS000G034082P01LogP4 q11EdgeS000G034082P01LogP5 q11EdgeS000G034082P01LogP4_exact hBridge19
theorem q11EdgeS000G034082P01LogP6_exact : (q11EdgeS000G034082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G034082P01LogP6 := by
  have hBridge1 : q11EdgeS000G034082P01LogP6 = N3.frac (1932702804370331662055222713023838551568552544301597911031101491075272464900083995471800053396365348608792161) (13318859033362809600521164557044499255499620530983821472143552624965961707201661189437621002957335905470405855386929707447707620961) := rfl
  have hBridge2 : q11EdgeS000G034082P01LogP5 = N3.frac (1731692983813441024052164689505348973676265545197098936566949840525670080805675312582062801) (2735620515255098601262506158950248486654340965044864912141041794108925157822773996234822697584448496489034449) := rfl
  have hBridge3 : q11EdgeS000G034082P01LogY = N3.frac (1056445481) (69775922217) := rfl
  have hInt4 : (69775922217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (69775922217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4868679321232834195089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1056445481 : Int) * (1056445481 : Int) * (4868679321232834195089 : Int) = (1116077054325321361 : Int) * 69775922217 * 69775922217 := rfl
  have hBridge8 : (q11EdgeS000G034082P01LogY * q11EdgeS000G034082P01LogY) = N3.frac (1116077054325321361) (4868679321232834195089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P01LogY ^ 2) = (q11EdgeS000G034082P01LogY * q11EdgeS000G034082P01LogY) := pow_two q11EdgeS000G034082P01LogY
  have hBridge10 : (q11EdgeS000G034082P01LogY ^ 2) = N3.frac (1116077054325321361) (4868679321232834195089) := hBridge9.trans hBridge8
  have hInt11 : (2735620515255098601262506158950248486654340965044864912141041794108925157822773996234822697584448496489034449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4868679321232834195089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13318859033362809600521164557044499255499620530983821472143552624965961707201661189437621002957335905470405855386929707447707620961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1731692983813441024052164689505348973676265545197098936566949840525670080805675312582062801 : Int) * (1116077054325321361 : Int) * (13318859033362809600521164557044499255499620530983821472143552624965961707201661189437621002957335905470405855386929707447707620961 : Int) = (1932702804370331662055222713023838551568552544301597911031101491075272464900083995471800053396365348608792161 : Int) * 2735620515255098601262506158950248486654340965044864912141041794108925157822773996234822697584448496489034449 * 4868679321232834195089 := rfl
  have hBridge15 : (q11EdgeS000G034082P01LogP5 * (q11EdgeS000G034082P01LogY ^ 2)) = N3.frac (1932702804370331662055222713023838551568552544301597911031101491075272464900083995471800053396365348608792161) (13318859033362809600521164557044499255499620530983821472143552624965961707201661189437621002957335905470405855386929707447707620961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13318859033362809600521164557044499255499620530983821472143552624965961707201661189437621002957335905470405855386929707447707620961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13318859033362809600521164557044499255499620530983821472143552624965961707201661189437621002957335905470405855386929707447707620961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1932702804370331662055222713023838551568552544301597911031101491075272464900083995471800053396365348608792161 : Int) * 13318859033362809600521164557044499255499620530983821472143552624965961707201661189437621002957335905470405855386929707447707620961 = (1932702804370331662055222713023838551568552544301597911031101491075272464900083995471800053396365348608792161 : Int) * 13318859033362809600521164557044499255499620530983821472143552624965961707201661189437621002957335905470405855386929707447707620961 := rfl
  have hBridge19 : (q11EdgeS000G034082P01LogP5 * (q11EdgeS000G034082P01LogY ^ 2)) = q11EdgeS000G034082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P01LogY ^ 2) 5 q11EdgeS000G034082P01LogP5 q11EdgeS000G034082P01LogP6 q11EdgeS000G034082P01LogP5_exact hBridge19
def q11EdgeS000G034082P01LogPositive : QI := ⟨((194692965535 : Rat) / 137438953472), ((778771862141 : Rat) / 549755813888)⟩
theorem q11EdgeS000G034082P01LogPositive_exact : logPos q11EdgeS000G034082P01LogArgument q11EdgeS000G034082P01LogK = q11EdgeS000G034082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G034082P01LogArgument q11EdgeS000G034082P01LogK q11EdgeS000G034082P01LogDown q11EdgeS000G034082P01LogUp q11EdgeS000G034082P01LogY q11EdgeS000G034082P01LogH0 q11EdgeS000G034082P01LogP6 q11EdgeS000G034082P01LogPositive
    q11EdgeS000G034082P01LogDown_exact q11EdgeS000G034082P01LogUp_exact q11EdgeS000G034082P01LogY_exact q11EdgeS000G034082P01LogH0_exact q11EdgeS000G034082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082P01LogDown = N3.frac (35416183849) (34359738368) := rfl
  have hBridge5 : q11EdgeS000G034082P01LogUp = N3.frac (1133317883169) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G034082P01LogY = N3.frac (1056445481) (69775922217) := rfl
  have hBridge7 : q11EdgeS000G034082P01LogH0 = N3.frac (16718958534273832453671883534063940511314725034396084978624031831815405021874908611520000985118755072426494516) (16717680926558935896604204304695962973998750341940841129750810963998987075583618865879472040793851922988543855) := rfl
  have hBridge8 : q11EdgeS000G034082P01LogP6 = N3.frac (1932702804370331662055222713023838551568552544301597911031101491075272464900083995471800053396365348608792161) (13318859033362809600521164557044499255499620530983821472143552624965961707201661189437621002957335905470405855386929707447707620961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt11 : (0 : Int) * 34359738368 < (35416183849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35416183848 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G034082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (69775922217 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69775922216 rfl
  have hInt15 : (0 : Int) * 69775922217 ≤ (1056445481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1056445481 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G034082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (69775922217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16717680926558935896604204304695962973998750341940841129750810963998987075583618865879472040793851922988543855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1166491603980200800587744113999642080307648797314466283485046990416664109452710889864979796415458062710264510208573326535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1056445481 : Int) * (16718958534273832453671883534063940511314725034396084978624031831815405021874908611520000985118755072426494516 : Int) * (1166491603980200800587744113999642080307648797314466283485046990416664109452710889864979796415458062710264510208573326535 : Int) = (17662668190559973912232803216320159518231270631345313539759340026721536661544453349928289581844257044610797836099482196 : Int) * 69775922217 * 16717680926558935896604204304695962973998750341940841129750810963998987075583618865879472040793851922988543855 := rfl
  have hBridge21 : (q11EdgeS000G034082P01LogY * q11EdgeS000G034082P01LogH0) = N3.frac (17662668190559973912232803216320159518231270631345313539759340026721536661544453349928289581844257044610797836099482196) (1166491603980200800587744113999642080307648797314466283485046990416664109452710889864979796415458062710264510208573326535) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1166491603980200800587744113999642080307648797314466283485046990416664109452710889864979796415458062710264510208573326535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1166491603980200800587744113999642080307648797314466283485046990416664109452710889864979796415458062710264510208573326535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (17662668190559973912232803216320159518231270631345313539759340026721536661544453349928289581844257044610797836099482196 : Int) * (1166491603980200800587744113999642080307648797314466283485046990416664109452710889864979796415458062710264510208573326535 : Int) = (35325336381119947824465606432640319036462541262690627079518680053443073323088906699856579163688514089221595672198964392 : Int) * 1 * 1166491603980200800587744113999642080307648797314466283485046990416664109452710889864979796415458062710264510208573326535 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G034082P01LogY * q11EdgeS000G034082P01LogH0)) = N3.frac (35325336381119947824465606432640319036462541262690627079518680053443073323088906699856579163688514089221595672198964392) (1166491603980200800587744113999642080307648797314466283485046990416664109452710889864979796415458062710264510208573326535) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (69775922217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (13318859033362809600521164557044499255499620530983821472143552624965961707201661189437621002957335905470405855386929707447707620961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (929335671931111210626545620794594239459455931642943365525702960217671116354303639887387145075876597109644303760899757705317812555132854790537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1056445481 : Int) * (1932702804370331662055222713023838551568552544301597911031101491075272464900083995471800053396365348608792161 : Int) * (929335671931111210626545620794594239459455931642943365525702960217671116354303639887387145075876597109644303760899757705317812555132854790537 : Int) = (2041795143793063934849459207622594083078182797138475414187847220698833426387424853536607629346148874362748115356674441 : Int) * 69775922217 * 13318859033362809600521164557044499255499620530983821472143552624965961707201661189437621002957335905470405855386929707447707620961 := rfl
  have hBridge31 : (q11EdgeS000G034082P01LogY * q11EdgeS000G034082P01LogP6) = N3.frac (2041795143793063934849459207622594083078182797138475414187847220698833426387424853536607629346148874362748115356674441) (929335671931111210626545620794594239459455931642943365525702960217671116354303639887387145075876597109644303760899757705317812555132854790537) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (69775922217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (69775922217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4868679321232834195089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1056445481 : Int) * (1056445481 : Int) * (4868679321232834195089 : Int) = (1116077054325321361 : Int) * 69775922217 * 69775922217 := rfl
  have hBridge36 : (q11EdgeS000G034082P01LogY * q11EdgeS000G034082P01LogY) = N3.frac (1116077054325321361) (4868679321232834195089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G034082P01LogY ^ 2) = (q11EdgeS000G034082P01LogY * q11EdgeS000G034082P01LogY) := pow_two q11EdgeS000G034082P01LogY
  have hBridge38 : (q11EdgeS000G034082P01LogY ^ 2) = N3.frac (1116077054325321361) (4868679321232834195089) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4868679321232834195089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4868679321232834195089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4868679321232834195089 - (1116077054325321361 : Int) * 1) * (4868679321232834195089 : Int) = (4867563244178508873728 : Int) * 1 * 4868679321232834195089 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G034082P01LogY ^ 2)) = N3.frac (4867563244178508873728) (4868679321232834195089) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (929335671931111210626545620794594239459455931642943365525702960217671116354303639887387145075876597109644303760899757705317812555132854790537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4868679321232834195089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (929122634647122320146901022508288212244070974312287595448969140604397845877999796901442215879021151205013787559506612680107286579367037108224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4867563244178508873728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (2041795143793063934849459207622594083078182797138475414187847220698833426387424853536607629346148874362748115356674441 : Int) * 4868679321232834195089 * (929122634647122320146901022508288212244070974312287595448969140604397845877999796901442215879021151205013787559506612680107286579367037108224 : Int) = (2041795143793063934849459207622594083078182797138475414187847220698833426387424853536607629346148874362748115356674441 : Int) * 929335671931111210626545620794594239459455931642943365525702960217671116354303639887387145075876597109644303760899757705317812555132854790537 * (4867563244178508873728 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G034082P01LogY * q11EdgeS000G034082P01LogP6) / ((1 : Rat) - (q11EdgeS000G034082P01LogY ^ 2))) = N3.frac (2041795143793063934849459207622594083078182797138475414187847220698833426387424853536607629346148874362748115356674441) (929122634647122320146901022508288212244070974312287595448969140604397845877999796901442215879021151205013787559506612680107286579367037108224) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (929122634647122320146901022508288212244070974312287595448969140604397845877999796901442215879021151205013787559506612680107286579367037108224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (464561317323561160073450511254144106122035487156143797724484570302198922938999898450721107939510575602506893779753306340053643289683518554112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (2041795143793063934849459207622594083078182797138475414187847220698833426387424853536607629346148874362748115356674441 : Int) * (464561317323561160073450511254144106122035487156143797724484570302198922938999898450721107939510575602506893779753306340053643289683518554112 : Int) = (2041795143793063934849459207622594083078182797138475414187847220698833426387424853536607629346148874362748115356674441 : Int) * 1 * 929122634647122320146901022508288212244070974312287595448969140604397845877999796901442215879021151205013787559506612680107286579367037108224 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G034082P01LogY * q11EdgeS000G034082P01LogP6) / ((1 : Rat) - (q11EdgeS000G034082P01LogY ^ 2)))) = N3.frac (2041795143793063934849459207622594083078182797138475414187847220698833426387424853536607629346148874362748115356674441) (464561317323561160073450511254144106122035487156143797724484570302198922938999898450721107939510575602506893779753306340053643289683518554112) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS000G034082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G034082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G034082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G034082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1133317883169 : Int) * 34359738368 - (35416183849 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge70 : (q11EdgeS000G034082P01LogUp - q11EdgeS000G034082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1133317883168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (35416183849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 34359738368 * (1133317883168 : Int) = (1 : Int) * 1099511627776 * (35416183849 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G034082P01LogUp - q11EdgeS000G034082P01LogDown) / q11EdgeS000G034082P01LogDown) = N3.frac (1) (1133317883168) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1166491603980200800587744113999642080307648797314466283485046990416664109452710889864979796415458062710264510208573326535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (464561317323561160073450511254144106122035487156143797724484570302198922938999898450721107939510575602506893779753306340053643289683518554112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (25550872452795863804039778118977925836711951793587908874846651366620940761644994414789660936673081658137879157886431848702950380932593520476160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((35325336381119947824465606432640319036462541262690627079518680053443073323088906699856579163688514089221595672198964392 : Int) * 464561317323561160073450511254144106122035487156143797724484570302198922938999898450721107939510575602506893779753306340053643289683518554112 - (2041795143793063934849459207622594083078182797138475414187847220698833426387424853536607629346148874362748115356674441 : Int) * 1166491603980200800587744113999642080307648797314466283485046990416664109452710889864979796415458062710264510208573326535) * (25550872452795863804039778118977925836711951793587908874846651366620940761644994414789660936673081658137879157886431848702950380932593520476160 : Int) = (773767390306415938186491269051083942762950915710905728272809903744968169571657771390117929269418030323959866692244774958514646236002916225937 : Int) * 1166491603980200800587744113999642080307648797314466283485046990416664109452710889864979796415458062710264510208573326535 * 464561317323561160073450511254144106122035487156143797724484570302198922938999898450721107939510575602506893779753306340053643289683518554112 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G034082P01LogY * q11EdgeS000G034082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G034082P01LogY * q11EdgeS000G034082P01LogP6) / ((1 : Rat) - (q11EdgeS000G034082P01LogY ^ 2))))) = N3.frac (773767390306415938186491269051083942762950915710905728272809903744968169571657771390117929269418030323959866692244774958514646236002916225937) (25550872452795863804039778118977925836711951793587908874846651366620940761644994414789660936673081658137879157886431848702950380932593520476160) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G034082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (25550872452795863804039778118977925836711951793587908874846651366620940761644994414789660936673081658137879157886431848702950380932593520476160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2436721082000337963489511310479919990225978068693915259823479782735914302982806626776662915866192022146022716320651230688376463025340416000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((773767390306415938186491269051083942762950915710905728272809903744968169571657771390117929269418030323959866692244774958514646236002916225937 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 25550872452795863804039778118977925836711951793587908874846651366620940761644994414789660936673081658137879157886431848702950380932593520476160) * (2436721082000337963489511310479919990225978068693915259823479782735914302982806626776662915866192022146022716320651230688376463025340416000000000000000000000 : Int) = (3451804904299819042583956171037986747885632751142007150229626470681179777255248547735823970707788025392132124797210606533196928903467427842977553762838885569 : Int) * 25550872452795863804039778118977925836711951793587908874846651366620940761644994414789660936673081658137879157886431848702950380932593520476160 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G034082P01LogY * q11EdgeS000G034082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G034082P01LogY * q11EdgeS000G034082P01LogP6) / ((1 : Rat) - (q11EdgeS000G034082P01LogY ^ 2))))) + ((q11EdgeS000G034082P01LogK : Rat) * L2.lo)) = N3.frac (3451804904299819042583956171037986747885632751142007150229626470681179777255248547735823970707788025392132124797210606533196928903467427842977553762838885569) (2436721082000337963489511310479919990225978068693915259823479782735914302982806626776662915866192022146022716320651230688376463025340416000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1166491603980200800587744113999642080307648797314466283485046990416664109452710889864979796415458062710264510208573326535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (464561317323561160073450511254144106122035487156143797724484570302198922938999898450721107939510575602506893779753306340053643289683518554112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (25550872452795863804039778118977925836711951793587908874846651366620940761644994414789660936673081658137879157886431848702950380932593520476160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((35325336381119947824465606432640319036462541262690627079518680053443073323088906699856579163688514089221595672198964392 : Int) * 464561317323561160073450511254144106122035487156143797724484570302198922938999898450721107939510575602506893779753306340053643289683518554112 + (2041795143793063934849459207622594083078182797138475414187847220698833426387424853536607629346148874362748115356674441 : Int) * 1166491603980200800587744113999642080307648797314466283485046990416664109452710889864979796415458062710264510208573326535) * (25550872452795863804039778118977925836711951793587908874846651366620940761644994414789660936673081658137879157886431848702950380932593520476160 : Int) = (773767390306415938186715866516901179795784356223744213621948503852653401867218434584394800946320647057848893531472851334694548528692150414447 : Int) * 1166491603980200800587744113999642080307648797314466283485046990416664109452710889864979796415458062710264510208573326535 * 464561317323561160073450511254144106122035487156143797724484570302198922938999898450721107939510575602506893779753306340053643289683518554112 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G034082P01LogY * q11EdgeS000G034082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G034082P01LogY * q11EdgeS000G034082P01LogP6) / ((1 : Rat) - (q11EdgeS000G034082P01LogY ^ 2))))) = N3.frac (773767390306415938186715866516901179795784356223744213621948503852653401867218434584394800946320647057848893531472851334694548528692150414447) (25550872452795863804039778118977925836711951793587908874846651366620940761644994414789660936673081658137879157886431848702950380932593520476160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (25550872452795863804039778118977925836711951793587908874846651366620940761644994414789660936673081658137879157886431848702950380932593520476160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1133317883168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (25550872452795863804039778118977925836711951793587908874846651366620940761644994414789660936673081658137879157886431848702950380932593520476160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((773767390306415938186715866516901179795784356223744213621948503852653401867218434584394800946320647057848893531472851334694548528692150414447 : Int) * 1133317883168 + (1 : Int) * 25550872452795863804039778118977925836711951793587908874846651366620940761644994414789660936673081658137879157886431848702950380932593520476160) * (25550872452795863804039778118977925836711951793587908874846651366620940761644994414789660936673081658137879157886431848702950380932593520476160 : Int) = (773767390328961132992406822932069383261986669431564621035985647771336639647101024520218410733629804423721980368373315711543311121978043411567 : Int) * 25550872452795863804039778118977925836711951793587908874846651366620940761644994414789660936673081658137879157886431848702950380932593520476160 * 1133317883168 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G034082P01LogY * q11EdgeS000G034082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G034082P01LogY * q11EdgeS000G034082P01LogP6) / ((1 : Rat) - (q11EdgeS000G034082P01LogY ^ 2))))) + ((q11EdgeS000G034082P01LogUp - q11EdgeS000G034082P01LogDown) / q11EdgeS000G034082P01LogDown)) = N3.frac (773767390328961132992406822932069383261986669431564621035985647771336639647101024520218410733629804423721980368373315711543311121978043411567) (25550872452795863804039778118977925836711951793587908874846651366620940761644994414789660936673081658137879157886431848702950380932593520476160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G034082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (25550872452795863804039778118977925836711951793587908874846651366620940761644994414789660936673081658137879157886431848702950380932593520476160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (2436721082000337963489511310479919990225978068693915259823479782735914302982806626776662915866192022146022716320651230688376463025340416000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((773767390328961132992406822932069383261986669431564621035985647771336639647101024520218410733629804423721980368373315711543311121978043411567 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 25550872452795863804039778118977925836711951793587908874846651366620940761644994414789660936673081658137879157886431848702950380932593520476160) * (2436721082000337963489511310479919990225978068693915259823479782735914302982806626776662915866192022146022716320651230688376463025340416000000000000000000000 : Int) = (3451804904301969119913307338601098736726414469392149700167504092104285426042283207680677025039329254919542768904025439608653969995553074556523915758713785151 : Int) * 25550872452795863804039778118977925836711951793587908874846651366620940761644994414789660936673081658137879157886431848702950380932593520476160 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G034082P01LogY * q11EdgeS000G034082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G034082P01LogY * q11EdgeS000G034082P01LogP6) / ((1 : Rat) - (q11EdgeS000G034082P01LogY ^ 2))))) + ((q11EdgeS000G034082P01LogUp - q11EdgeS000G034082P01LogDown) / q11EdgeS000G034082P01LogDown)) + ((q11EdgeS000G034082P01LogK : Rat) * L2.hi)) = N3.frac (3451804904301969119913307338601098736726414469392149700167504092104285426042283207680677025039329254919542768904025439608653969995553074556523915758713785151) (2436721082000337963489511310479919990225978068693915259823479782735914302982806626776662915866192022146022716320651230688376463025340416000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (2436721082000337963489511310479919990225978068693915259823479782735914302982806626776662915866192022146022716320651230688376463025340416000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1557543724280 : Int) * 2436721082000337963489511310479919990225978068693915259823479782735914302982806626776662915866192022146022716320651230688376463025340416000000000000000000000 ≤ (3451804904299819042583956171037986747885632751142007150229626470681179777255248547735823970707788025392132124797210606533196928903467427842977553762838885569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1476273181603399517739100964657512572762955520621016767340705239250485883688323493126730324323553671493551372268311152633186806783574188409536930800985964544 rfl
  have hInt114 : (3451804904299819042583956171037986747885632751142007150229626470681179777255248547735823970707788025392132124797210606533196928903467427842977553762838885569 : Int) * 1099511627776 < ((1557543724280 : Int)+1) * 2436721082000337963489511310479919990225978068693915259823479782735914302982806626776662915866192022146022716320651230688376463025340416000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 960447900396938445750410345822407417463022548072898492482774543485428419294483133649932591542638350652471344052340078055189656241766227590463069199014035455 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G034082P01LogY * q11EdgeS000G034082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G034082P01LogY * q11EdgeS000G034082P01LogP6) / ((1 : Rat) - (q11EdgeS000G034082P01LogY ^ 2))))) + ((q11EdgeS000G034082P01LogK : Rat) * L2.lo))) = N3.frac (1557543724280) 1099511627776 := root129_rdn_cert (1557543724280 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (2436721082000337963489511310479919990225978068693915259823479782735914302982806626776662915866192022146022716320651230688376463025340416000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1557543724282 : Int)-1) * 2436721082000337963489511310479919990225978068693915259823479782735914302982806626776662915866192022146022716320651230688376463025340416000000000000000000000 < (3451804904301969119913307338601098736726414469392149700167504092104285426042283207680677025039329254919542768904025439608653969995553074556523915758713785151 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1403587123842238663492983716686246908053418878162292717119206971567610500801525027548332264997074161620127385365155408264420472575259040136891967466347954175 rfl
  have hInt118 : (3451804904301969119913307338601098736726414469392149700167504092104285426042283207680677025039329254919542768904025439608653969995553074556523915758713785151 : Int) * 1099511627776 ≤ (1557543724282 : Int) * 2436721082000337963489511310479919990225978068693915259823479782735914302982806626776662915866192022146022716320651230688376463025340416000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1033133958158099299996527593793673082172559190531622542704272811168303802181281599228330650869117860525895330955495822423955990450081375863108032533652045824 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G034082P01LogY * q11EdgeS000G034082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G034082P01LogY * q11EdgeS000G034082P01LogP6) / ((1 : Rat) - (q11EdgeS000G034082P01LogY ^ 2))))) + ((q11EdgeS000G034082P01LogUp - q11EdgeS000G034082P01LogDown) / q11EdgeS000G034082P01LogDown)) + ((q11EdgeS000G034082P01LogK : Rat) * L2.hi))) = N3.frac (1557543724282) 1099511627776 := root129_rup_cert (1557543724282 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G034082P01LogPositive.lo = N3.frac (194692965535) (137438953472) := rfl
  have hBridge121 : q11EdgeS000G034082P01LogPositive.hi = N3.frac (778771862141) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1557543724280 : Int) * 137438953472 = (194692965535 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G034082P01LogY * q11EdgeS000G034082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G034082P01LogY * q11EdgeS000G034082P01LogP6) / ((1 : Rat) - (q11EdgeS000G034082P01LogY ^ 2))))) + ((q11EdgeS000G034082P01LogK : Rat) * L2.lo))) = q11EdgeS000G034082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1557543724282 : Int) * 549755813888 = (778771862141 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G034082P01LogY * q11EdgeS000G034082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G034082P01LogY * q11EdgeS000G034082P01LogP6) / ((1 : Rat) - (q11EdgeS000G034082P01LogY ^ 2))))) + ((q11EdgeS000G034082P01LogUp - q11EdgeS000G034082P01LogDown) / q11EdgeS000G034082P01LogDown)) + ((q11EdgeS000G034082P01LogK : Rat) * L2.hi))) = q11EdgeS000G034082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G034082P01LogValue : QI := ⟨((194692965535 : Rat) / 137438953472), ((778771862141 : Rat) / 549755813888)⟩
theorem q11EdgeS000G034082P01LogValue_exact : logI q11EdgeS000G034082P01LogArgument = q11EdgeS000G034082P01LogValue := by
  refine q11LogI082_exact q11EdgeS000G034082P01LogArgument q11EdgeS000G034082P01LogK q11EdgeS000G034082P01LogPositive q11EdgeS000G034082P01LogValue q11EdgeS000G034082P01LogK_exact q11EdgeS000G034082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082P01LogArgument = N3.frac (1612798803199503056789027520502649966069729) (391172473256798535086292954305769006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (391172473256798535086292954305769006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 391172473256798535086292954305769006249999 rfl
  have hInt7 : (0 : Int) * 391172473256798535086292954305769006250000 < (1612798803199503056789027520502649966069729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1612798803199503056789027520502649966069728 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G034082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G034082P01LogPositive.lo = N3.frac (194692965535) (137438953472) := rfl
  have hBridge10 : q11EdgeS000G034082P01LogPositive.hi = N3.frac (778771862141) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G034082P01LogValue.lo = N3.frac (194692965535) (137438953472) := rfl
  have hBridge12 : q11EdgeS000G034082P01LogValue.hi = N3.frac (778771862141) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (194692965535 : Int) * 137438953472 = (194692965535 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS000G034082P01LogPositive.lo = q11EdgeS000G034082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (778771862141 : Int) * 549755813888 = (778771862141 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G034082P01LogPositive.hi = q11EdgeS000G034082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G034082P01AtanMagnitude : Rat := ((1269395054177293870223 : Rat) / 37881388962500000000)
def q11EdgeS000G034082P01AtanReduced : Rat := ((37881388962500000000 : Rat) / 1269395054177293870223)
def q11EdgeS000G034082P01AtanRatio : Rat := ((37881388962500000000 : Rat) / 1269395054177293870223)
def q11EdgeS000G034082P01AtanDown : Rat := ((32811714133 : Rat) / 1099511627776)
def q11EdgeS000G034082P01AtanUp : Rat := ((16405857067 : Rat) / 549755813888)
def q11EdgeS000G034082P01AtanIndex : Nat := 0
theorem q11EdgeS000G034082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G034082P01AtanArgument = q11EdgeS000G034082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS000G034082P01AtanArgument = N3.frac (1269395054177293870223) (37881388962500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (37881388962500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37881388962499999999 rfl
  have hInt5 : (0 : Int) * 37881388962500000000 ≤ (1269395054177293870223 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1269395054177293870223 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G034082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G034082P01AtanMagnitude = N3.frac (1269395054177293870223) (37881388962500000000) := rfl
  have hInt8 : (37881388962500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (37881388962500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1269395054177293870223 : Int) * 37881388962500000000 = (1269395054177293870223 : Int) * 37881388962500000000 := rfl
  have hBridge11 : q11EdgeS000G034082P01AtanArgument = q11EdgeS000G034082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G034082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS000G034082P01AtanMagnitude = q11EdgeS000G034082P01AtanReduced := by
  have hBridge1 : q11EdgeS000G034082P01AtanMagnitude = N3.frac (1269395054177293870223) (37881388962500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (37881388962500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37881388962499999999 rfl
  have hInt5 : (1 : Int) * 37881388962500000000 < (1269395054177293870223 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1231513665214793870222 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G034082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (37881388962500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1269395054177293870223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1269395054177293870223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 37881388962500000000 * (1269395054177293870223 : Int) = (37881388962500000000 : Int) * 1 * (1269395054177293870223 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G034082P01AtanMagnitude) = N3.frac (37881388962500000000) (1269395054177293870223) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G034082P01AtanReduced = N3.frac (37881388962500000000) (1269395054177293870223) := rfl
  have hInt14 : (1269395054177293870223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1269395054177293870223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (37881388962500000000 : Int) * 1269395054177293870223 = (37881388962500000000 : Int) * 1269395054177293870223 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G034082P01AtanMagnitude) = q11EdgeS000G034082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G034082P01AtanIndex_exact : atIdx q11EdgeS000G034082P01AtanReduced = q11EdgeS000G034082P01AtanIndex := by
  have hBridge1 : q11EdgeS000G034082P01AtanReduced = N3.frac (37881388962500000000) (1269395054177293870223) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1269395054177293870223 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1269395054177293870222 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (37881388962500000000 : Int) * 8 < (1 : Int) * 1269395054177293870223 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 966343942477293870222 rfl
  have hBridge13 : q11EdgeS000G034082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G034082P01AtanIndex]
theorem q11EdgeS000G034082P01AtanRatio_exact : (q11EdgeS000G034082P01AtanReduced - (q11EdgeS000G034082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS000G034082P01AtanReduced * ((q11EdgeS000G034082P01AtanIndex : Rat) / 4)) = q11EdgeS000G034082P01AtanRatio := by
  have hBridge1 : q11EdgeS000G034082P01AtanReduced = N3.frac (37881388962500000000) (1269395054177293870223) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G034082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G034082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G034082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G034082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1269395054177293870223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1269395054177293870223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((37881388962500000000 : Int) * 1 - (0 : Int) * 1269395054177293870223) * (1269395054177293870223 : Int) = (37881388962500000000 : Int) * 1269395054177293870223 * 1 := rfl
  have hBridge16 : (q11EdgeS000G034082P01AtanReduced - ((q11EdgeS000G034082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (37881388962500000000) (1269395054177293870223) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1269395054177293870223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37881388962500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1269395054177293870223 * 1 := rfl
  have hBridge22 : (q11EdgeS000G034082P01AtanReduced * ((q11EdgeS000G034082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G034082P01AtanReduced * ((q11EdgeS000G034082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1269395054177293870223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1269395054177293870223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (37881388962500000000 : Int) * 1 * (1269395054177293870223 : Int) = (37881388962500000000 : Int) * 1269395054177293870223 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G034082P01AtanReduced - ((q11EdgeS000G034082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G034082P01AtanReduced * ((q11EdgeS000G034082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (37881388962500000000) (1269395054177293870223) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G034082P01AtanRatio = N3.frac (37881388962500000000) (1269395054177293870223) := rfl
  have hInt35 : (1269395054177293870223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1269395054177293870223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (37881388962500000000 : Int) * 1269395054177293870223 = (37881388962500000000 : Int) * 1269395054177293870223 := rfl
  have hBridge38 : ((q11EdgeS000G034082P01AtanReduced - ((q11EdgeS000G034082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G034082P01AtanReduced * ((q11EdgeS000G034082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G034082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G034082P01AtanDown_exact : rdn q11EdgeS000G034082P01AtanRatio = q11EdgeS000G034082P01AtanDown := by
  have hBridge1 : q11EdgeS000G034082P01AtanRatio = N3.frac (37881388962500000000) (1269395054177293870223) := rfl
  have hInt2 : 0 < (1269395054177293870223 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (32811714133 : Int) * 1269395054177293870223 ≤ (37881388962500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1064760853109723038341 rfl
  have hInt4 : (37881388962500000000 : Int) * 1099511627776 < ((32811714133 : Int)+1) * 1269395054177293870223 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 204634201067570831881 rfl
  have hBridge5 : (rdn q11EdgeS000G034082P01AtanRatio) = N3.frac (32811714133) 1099511627776 := root129_rdn_cert (32811714133 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G034082P01AtanDown = N3.frac (32811714133) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32811714133 : Int) * 1099511627776 = (32811714133 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G034082P01AtanRatio) = q11EdgeS000G034082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G034082P01AtanUp_exact : rup q11EdgeS000G034082P01AtanRatio = q11EdgeS000G034082P01AtanUp := by
  have hBridge1 : q11EdgeS000G034082P01AtanRatio = N3.frac (37881388962500000000) (1269395054177293870223) := rfl
  have hInt2 : 0 < (1269395054177293870223 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((32811714134 : Int)-1) * 1269395054177293870223 < (37881388962500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1064760853109723038340 rfl
  have hInt4 : (37881388962500000000 : Int) * 1099511627776 ≤ (32811714134 : Int) * 1269395054177293870223 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 204634201067570831882 rfl
  have hBridge5 : (rup q11EdgeS000G034082P01AtanRatio) = N3.frac (32811714134) 1099511627776 := root129_rup_cert (32811714134 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G034082P01AtanUp = N3.frac (16405857067) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32811714134 : Int) * 549755813888 = (16405857067 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G034082P01AtanRatio) = q11EdgeS000G034082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G034082P01AtanH0 : Rat := ((813167380227025652797503191366036119666174375951187483903195637819548264510767099498768555116954176817997841027506373509463 : Rat) / (315 * 2 ^ 400))
def q11EdgeS000G034082P01AtanH1 : Rat := ((224158876178028452150087511730193270641276171115207804396378084406150384529035324541369603685022193 : Rat) / (315 * 2 ^ 320))
def q11EdgeS000G034082P01AtanH2 : Rat := ((111240608154624647456802112579508504009201430374651165185348009579323342983 : Rat) / (315 * 2 ^ 240))
def q11EdgeS000G034082P01AtanH3 : Rat := ((13144410594973373981551204682439052288912413404429 : Rat) / (63 * 2 ^ 160))
def q11EdgeS000G034082P01AtanH4 : Rat := ((1208044958045619046753885 : Rat) / (9 * 2 ^ 80))
def q11EdgeS000G034082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G034082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G034082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G034082P01AtanP1 : Rat := ((1076608584345711941689 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G034082P01AtanP2 : Rat := ((1159086043886877944146886463378378536172721 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G034082P01AtanP3 : Rat := ((1247881984843923406445564566085732583923275369677776899584465769 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G034082P01AtanP4 : Rat := ((1343480457133333543596931771029226243803614030418998597581475406187857134262744543841 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G034082P01AtanP5 : Rat := ((1446402593050448163028385050874557704702415038084554518091853177091593509363515342678489516889462696087449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G034082P01AtanP6 : Rat := ((1557209448098009886270865713401011750445741587194265300737436656734593967524083360264533857689331338693018516310540897132761361 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G034082P01AtanH6_exact : hsum (-q11EdgeS000G034082P01AtanDown ^ 2) 6 0 = q11EdgeS000G034082P01AtanH6 := by
  have hBridge1 : q11EdgeS000G034082P01AtanDown = N3.frac (32811714133) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32811714133 : Int) * (32811714133 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1076608584345711941689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G034082P01AtanDown * q11EdgeS000G034082P01AtanDown) = N3.frac (1076608584345711941689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P01AtanDown ^ 2) = (q11EdgeS000G034082P01AtanDown * q11EdgeS000G034082P01AtanDown) := pow_two q11EdgeS000G034082P01AtanDown
  have hBridge8 : (q11EdgeS000G034082P01AtanDown ^ 2) = N3.frac (1076608584345711941689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082P01AtanDown ^ 2)) = N3.frac (-1076608584345711941689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1076608584345711941689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G034082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G034082P01AtanH5_exact : hsum (-q11EdgeS000G034082P01AtanDown ^ 2) 5 1 = q11EdgeS000G034082P01AtanH5 := by
  have hBridge1 : q11EdgeS000G034082P01AtanDown = N3.frac (32811714133) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32811714133 : Int) * (32811714133 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1076608584345711941689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G034082P01AtanDown * q11EdgeS000G034082P01AtanDown) = N3.frac (1076608584345711941689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P01AtanDown ^ 2) = (q11EdgeS000G034082P01AtanDown * q11EdgeS000G034082P01AtanDown) := pow_two q11EdgeS000G034082P01AtanDown
  have hBridge8 : (q11EdgeS000G034082P01AtanDown ^ 2) = N3.frac (1076608584345711941689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082P01AtanDown ^ 2)) = N3.frac (-1076608584345711941689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1076608584345711941689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1076608584345711941689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G034082P01AtanDown ^ 2)) * q11EdgeS000G034082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G034082P01AtanDown ^ 2)) * q11EdgeS000G034082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G034082P01AtanDown ^ 2)) * q11EdgeS000G034082P01AtanH6)) = q11EdgeS000G034082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082P01AtanDown ^ 2) 5 0 q11EdgeS000G034082P01AtanH6 q11EdgeS000G034082P01AtanH5 q11EdgeS000G034082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b06099392442205f : q11EdgeS000G034082P01AtanH4 = N3.frac (1208044958045619046753885) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G034082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P01AtanH4_exact : hsum (-q11EdgeS000G034082P01AtanDown ^ 2) 4 2 = q11EdgeS000G034082P01AtanH4 := by
  have hBridge1 : q11EdgeS000G034082P01AtanDown = N3.frac (32811714133) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32811714133 : Int) * (32811714133 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1076608584345711941689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G034082P01AtanDown * q11EdgeS000G034082P01AtanDown) = N3.frac (1076608584345711941689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P01AtanDown ^ 2) = (q11EdgeS000G034082P01AtanDown * q11EdgeS000G034082P01AtanDown) := pow_two q11EdgeS000G034082P01AtanDown
  have hBridge8 : (q11EdgeS000G034082P01AtanDown ^ 2) = N3.frac (1076608584345711941689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082P01AtanDown ^ 2)) = N3.frac (-1076608584345711941689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1076608584345711941689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082P01AtanH4 = N3.frac (1208044958045619046753885) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b06099392442205f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-1076608584345711941689 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-97873507667791994699 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G034082P01AtanDown ^ 2)) * q11EdgeS000G034082P01AtanH5) = N3.frac (-97873507667791994699) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-97873507667791994699 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1208044958045619046753885 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G034082P01AtanDown ^ 2)) * q11EdgeS000G034082P01AtanH5)) = N3.frac (1208044958045619046753885) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1208044958045619046753885 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1208044958045619046753885 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G034082P01AtanDown ^ 2)) * q11EdgeS000G034082P01AtanH5)) = q11EdgeS000G034082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082P01AtanDown ^ 2) 4 1 q11EdgeS000G034082P01AtanH5 q11EdgeS000G034082P01AtanH4 q11EdgeS000G034082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5549037346727da7 : q11EdgeS000G034082P01AtanH3 = N3.frac (13144410594973373981551204682439052288912413404429) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G034082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P01AtanH3_exact : hsum (-q11EdgeS000G034082P01AtanDown ^ 2) 3 3 = q11EdgeS000G034082P01AtanH3 := by
  have hBridge1 : q11EdgeS000G034082P01AtanDown = N3.frac (32811714133) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32811714133 : Int) * (32811714133 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1076608584345711941689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G034082P01AtanDown * q11EdgeS000G034082P01AtanDown) = N3.frac (1076608584345711941689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P01AtanDown ^ 2) = (q11EdgeS000G034082P01AtanDown * q11EdgeS000G034082P01AtanDown) := pow_two q11EdgeS000G034082P01AtanDown
  have hBridge8 : (q11EdgeS000G034082P01AtanDown ^ 2) = N3.frac (1076608584345711941689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082P01AtanDown ^ 2)) = N3.frac (-1076608584345711941689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1076608584345711941689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082P01AtanH3 = N3.frac (13144410594973373981551204682439052288912413404429) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5549037346727da7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082P01AtanH4 = N3.frac (1208044958045619046753885) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b06099392442205f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-1076608584345711941689 : Int) * (1208044958045619046753885 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-1300591572107468897422687429642126855854211765 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G034082P01AtanDown ^ 2)) * q11EdgeS000G034082P01AtanH4) = N3.frac (-1300591572107468897422687429642126855854211765) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-1300591572107468897422687429642126855854211765 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13144410594973373981551204682439052288912413404429 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G034082P01AtanDown ^ 2)) * q11EdgeS000G034082P01AtanH4)) = N3.frac (13144410594973373981551204682439052288912413404429) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13144410594973373981551204682439052288912413404429 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13144410594973373981551204682439052288912413404429 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G034082P01AtanDown ^ 2)) * q11EdgeS000G034082P01AtanH4)) = q11EdgeS000G034082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082P01AtanDown ^ 2) 3 2 q11EdgeS000G034082P01AtanH4 q11EdgeS000G034082P01AtanH3 q11EdgeS000G034082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5670d9aa079492cf : q11EdgeS000G034082P01AtanH2 = N3.frac (111240608154624647456802112579508504009201430374651165185348009579323342983) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G034082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P01AtanH2_exact : hsum (-q11EdgeS000G034082P01AtanDown ^ 2) 2 4 = q11EdgeS000G034082P01AtanH2 := by
  have hBridge1 : q11EdgeS000G034082P01AtanDown = N3.frac (32811714133) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32811714133 : Int) * (32811714133 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1076608584345711941689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G034082P01AtanDown * q11EdgeS000G034082P01AtanDown) = N3.frac (1076608584345711941689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P01AtanDown ^ 2) = (q11EdgeS000G034082P01AtanDown * q11EdgeS000G034082P01AtanDown) := pow_two q11EdgeS000G034082P01AtanDown
  have hBridge8 : (q11EdgeS000G034082P01AtanDown ^ 2) = N3.frac (1076608584345711941689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082P01AtanDown ^ 2)) = N3.frac (-1076608584345711941689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1076608584345711941689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082P01AtanH2 = N3.frac (111240608154624647456802112579508504009201430374651165185348009579323342983) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5670d9aa079492cf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082P01AtanH3 = N3.frac (13144410594973373981551204682439052288912413404429) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5549037346727da7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-1076608584345711941689 : Int) * (13144410594973373981551204682439052288912413404429 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-14151385282713061389125993459072497586011025702565835262636220422340581 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G034082P01AtanDown ^ 2)) * q11EdgeS000G034082P01AtanH3) = N3.frac (-14151385282713061389125993459072497586011025702565835262636220422340581) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-14151385282713061389125993459072497586011025702565835262636220422340581 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (111240608154624647456802112579508504009201430374651165185348009579323342983 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G034082P01AtanDown ^ 2)) * q11EdgeS000G034082P01AtanH3)) = N3.frac (111240608154624647456802112579508504009201430374651165185348009579323342983) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (111240608154624647456802112579508504009201430374651165185348009579323342983 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (111240608154624647456802112579508504009201430374651165185348009579323342983 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G034082P01AtanDown ^ 2)) * q11EdgeS000G034082P01AtanH3)) = q11EdgeS000G034082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082P01AtanDown ^ 2) 2 3 q11EdgeS000G034082P01AtanH3 q11EdgeS000G034082P01AtanH2 q11EdgeS000G034082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9c799227a3910df7 : q11EdgeS000G034082P01AtanH1 = N3.frac (224158876178028452150087511730193270641276171115207804396378084406150384529035324541369603685022193) (((315 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G034082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P01AtanH1_exact : hsum (-q11EdgeS000G034082P01AtanDown ^ 2) 1 5 = q11EdgeS000G034082P01AtanH1 := by
  have hBridge1 : q11EdgeS000G034082P01AtanDown = N3.frac (32811714133) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32811714133 : Int) * (32811714133 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1076608584345711941689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G034082P01AtanDown * q11EdgeS000G034082P01AtanDown) = N3.frac (1076608584345711941689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P01AtanDown ^ 2) = (q11EdgeS000G034082P01AtanDown * q11EdgeS000G034082P01AtanDown) := pow_two q11EdgeS000G034082P01AtanDown
  have hBridge8 : (q11EdgeS000G034082P01AtanDown ^ 2) = N3.frac (1076608584345711941689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082P01AtanDown ^ 2)) = N3.frac (-1076608584345711941689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1076608584345711941689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082P01AtanH1 = N3.frac (224158876178028452150087511730193270641276171115207804396378084406150384529035324541369603685022193) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9c799227a3910df7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082P01AtanH2 = N3.frac (111240608154624647456802112579508504009201430374651165185348009579323342983) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5670d9aa079492cf
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-1076608584345711941689 : Int) * (111240608154624647456802112579508504009201430374651165185348009579323342983 : Int) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (-119762593667106501389767417609701392007803732240736448061284415182686677931933211041415443318287 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G034082P01AtanDown ^ 2)) * q11EdgeS000G034082P01AtanH2) = N3.frac (-119762593667106501389767417609701392007803732240736448061284415182686677931933211041415443318287) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 320 : Nat) : Int) + (-119762593667106501389767417609701392007803732240736448061284415182686677931933211041415443318287 : Int) * 3) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (224158876178028452150087511730193270641276171115207804396378084406150384529035324541369603685022193 : Int) * 3 * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G034082P01AtanDown ^ 2)) * q11EdgeS000G034082P01AtanH2)) = N3.frac (224158876178028452150087511730193270641276171115207804396378084406150384529035324541369603685022193) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (224158876178028452150087511730193270641276171115207804396378084406150384529035324541369603685022193 : Int) * ((315 * 2 ^ 320 : Nat) : Int) = (224158876178028452150087511730193270641276171115207804396378084406150384529035324541369603685022193 : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G034082P01AtanDown ^ 2)) * q11EdgeS000G034082P01AtanH2)) = q11EdgeS000G034082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082P01AtanDown ^ 2) 1 4 q11EdgeS000G034082P01AtanH2 q11EdgeS000G034082P01AtanH1 q11EdgeS000G034082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ca9b0dc65f2d700d : q11EdgeS000G034082P01AtanH0 = N3.frac (813167380227025652797503191366036119666174375951187483903195637819548264510767099498768555116954176817997841027506373509463) (((315 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G034082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P01AtanH0_exact : hsum (-q11EdgeS000G034082P01AtanDown ^ 2) 0 6 = q11EdgeS000G034082P01AtanH0 := by
  have hBridge1 : q11EdgeS000G034082P01AtanDown = N3.frac (32811714133) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32811714133 : Int) * (32811714133 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1076608584345711941689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G034082P01AtanDown * q11EdgeS000G034082P01AtanDown) = N3.frac (1076608584345711941689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P01AtanDown ^ 2) = (q11EdgeS000G034082P01AtanDown * q11EdgeS000G034082P01AtanDown) := pow_two q11EdgeS000G034082P01AtanDown
  have hBridge8 : (q11EdgeS000G034082P01AtanDown ^ 2) = N3.frac (1076608584345711941689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082P01AtanDown ^ 2)) = N3.frac (-1076608584345711941689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1076608584345711941689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082P01AtanH0 = N3.frac (813167380227025652797503191366036119666174375951187483903195637819548264510767099498768555116954176817997841027506373509463) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ca9b0dc65f2d700d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082P01AtanH1 = N3.frac (224158876178028452150087511730193270641276171115207804396378084406150384529035324541369603685022193) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9c799227a3910df7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-1076608584345711941689 : Int) * (224158876178028452150087511730193270641276171115207804396378084406150384529035324541369603685022193 : Int) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (-241331370350552944111347814912620747682948790017922638462059490755736424537876809569731166289240084311658143909086903977 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G034082P01AtanDown ^ 2)) * q11EdgeS000G034082P01AtanH1) = N3.frac (-241331370350552944111347814912620747682948790017922638462059490755736424537876809569731166289240084311658143909086903977) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 400 : Nat) : Int) + (-241331370350552944111347814912620747682948790017922638462059490755736424537876809569731166289240084311658143909086903977 : Int) * 1) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (813167380227025652797503191366036119666174375951187483903195637819548264510767099498768555116954176817997841027506373509463 : Int) * 1 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G034082P01AtanDown ^ 2)) * q11EdgeS000G034082P01AtanH1)) = N3.frac (813167380227025652797503191366036119666174375951187483903195637819548264510767099498768555116954176817997841027506373509463) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (813167380227025652797503191366036119666174375951187483903195637819548264510767099498768555116954176817997841027506373509463 : Int) * ((315 * 2 ^ 400 : Nat) : Int) = (813167380227025652797503191366036119666174375951187483903195637819548264510767099498768555116954176817997841027506373509463 : Int) * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G034082P01AtanDown ^ 2)) * q11EdgeS000G034082P01AtanH1)) = q11EdgeS000G034082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082P01AtanDown ^ 2) 0 5 q11EdgeS000G034082P01AtanH1 q11EdgeS000G034082P01AtanH0 q11EdgeS000G034082P01AtanH1_exact hBridge33
theorem q11EdgeS000G034082P01AtanP0_exact : (q11EdgeS000G034082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G034082P01AtanP0 := by
  have hBridge1 : q11EdgeS000G034082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G034082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_be7b247adc32d5a8 : q11EdgeS000G034082P01AtanP1 = N3.frac (1076608584345711941689) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G034082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P01AtanP1_exact : (q11EdgeS000G034082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G034082P01AtanP1 := by
  have hBridge1 : q11EdgeS000G034082P01AtanP1 = N3.frac (1076608584345711941689) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_be7b247adc32d5a8
  have hBridge2 : q11EdgeS000G034082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G034082P01AtanDown = N3.frac (32811714133) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32811714133 : Int) * (32811714133 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1076608584345711941689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G034082P01AtanDown * q11EdgeS000G034082P01AtanDown) = N3.frac (1076608584345711941689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P01AtanDown ^ 2) = (q11EdgeS000G034082P01AtanDown * q11EdgeS000G034082P01AtanDown) := pow_two q11EdgeS000G034082P01AtanDown
  have hBridge10 : (q11EdgeS000G034082P01AtanDown ^ 2) = N3.frac (1076608584345711941689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1076608584345711941689 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1076608584345711941689 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082P01AtanP0 * (q11EdgeS000G034082P01AtanDown ^ 2)) = N3.frac (1076608584345711941689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1076608584345711941689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1076608584345711941689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082P01AtanP0 * (q11EdgeS000G034082P01AtanDown ^ 2)) = q11EdgeS000G034082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P01AtanDown ^ 2) 0 q11EdgeS000G034082P01AtanP0 q11EdgeS000G034082P01AtanP1 q11EdgeS000G034082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8d0f4089db5bf262 : q11EdgeS000G034082P01AtanP2 = N3.frac (1159086043886877944146886463378378536172721) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G034082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P01AtanP2_exact : (q11EdgeS000G034082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G034082P01AtanP2 := by
  have hBridge1 : q11EdgeS000G034082P01AtanP2 = N3.frac (1159086043886877944146886463378378536172721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8d0f4089db5bf262
  have hBridge2 : q11EdgeS000G034082P01AtanP1 = N3.frac (1076608584345711941689) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_be7b247adc32d5a8
  have hBridge3 : q11EdgeS000G034082P01AtanDown = N3.frac (32811714133) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32811714133 : Int) * (32811714133 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1076608584345711941689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G034082P01AtanDown * q11EdgeS000G034082P01AtanDown) = N3.frac (1076608584345711941689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P01AtanDown ^ 2) = (q11EdgeS000G034082P01AtanDown * q11EdgeS000G034082P01AtanDown) := pow_two q11EdgeS000G034082P01AtanDown
  have hBridge10 : (q11EdgeS000G034082P01AtanDown ^ 2) = N3.frac (1076608584345711941689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1076608584345711941689 : Int) * (1076608584345711941689 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1159086043886877944146886463378378536172721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082P01AtanP1 * (q11EdgeS000G034082P01AtanDown ^ 2)) = N3.frac (1159086043886877944146886463378378536172721) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1159086043886877944146886463378378536172721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1159086043886877944146886463378378536172721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082P01AtanP1 * (q11EdgeS000G034082P01AtanDown ^ 2)) = q11EdgeS000G034082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P01AtanDown ^ 2) 1 q11EdgeS000G034082P01AtanP1 q11EdgeS000G034082P01AtanP2 q11EdgeS000G034082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_089c8d5ae2573404 : q11EdgeS000G034082P01AtanP3 = N3.frac (1247881984843923406445564566085732583923275369677776899584465769) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G034082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P01AtanP3_exact : (q11EdgeS000G034082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G034082P01AtanP3 := by
  have hBridge1 : q11EdgeS000G034082P01AtanP3 = N3.frac (1247881984843923406445564566085732583923275369677776899584465769) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_089c8d5ae2573404
  have hBridge2 : q11EdgeS000G034082P01AtanP2 = N3.frac (1159086043886877944146886463378378536172721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8d0f4089db5bf262
  have hBridge3 : q11EdgeS000G034082P01AtanDown = N3.frac (32811714133) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32811714133 : Int) * (32811714133 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1076608584345711941689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G034082P01AtanDown * q11EdgeS000G034082P01AtanDown) = N3.frac (1076608584345711941689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P01AtanDown ^ 2) = (q11EdgeS000G034082P01AtanDown * q11EdgeS000G034082P01AtanDown) := pow_two q11EdgeS000G034082P01AtanDown
  have hBridge10 : (q11EdgeS000G034082P01AtanDown ^ 2) = N3.frac (1076608584345711941689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1159086043886877944146886463378378536172721 : Int) * (1076608584345711941689 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1247881984843923406445564566085732583923275369677776899584465769 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082P01AtanP2 * (q11EdgeS000G034082P01AtanDown ^ 2)) = N3.frac (1247881984843923406445564566085732583923275369677776899584465769) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1247881984843923406445564566085732583923275369677776899584465769 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1247881984843923406445564566085732583923275369677776899584465769 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082P01AtanP2 * (q11EdgeS000G034082P01AtanDown ^ 2)) = q11EdgeS000G034082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P01AtanDown ^ 2) 2 q11EdgeS000G034082P01AtanP2 q11EdgeS000G034082P01AtanP3 q11EdgeS000G034082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7649e67c26a65653 : q11EdgeS000G034082P01AtanP4 = N3.frac (1343480457133333543596931771029226243803614030418998597581475406187857134262744543841) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G034082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P01AtanP4_exact : (q11EdgeS000G034082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G034082P01AtanP4 := by
  have hBridge1 : q11EdgeS000G034082P01AtanP4 = N3.frac (1343480457133333543596931771029226243803614030418998597581475406187857134262744543841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7649e67c26a65653
  have hBridge2 : q11EdgeS000G034082P01AtanP3 = N3.frac (1247881984843923406445564566085732583923275369677776899584465769) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_089c8d5ae2573404
  have hBridge3 : q11EdgeS000G034082P01AtanDown = N3.frac (32811714133) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32811714133 : Int) * (32811714133 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1076608584345711941689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G034082P01AtanDown * q11EdgeS000G034082P01AtanDown) = N3.frac (1076608584345711941689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P01AtanDown ^ 2) = (q11EdgeS000G034082P01AtanDown * q11EdgeS000G034082P01AtanDown) := pow_two q11EdgeS000G034082P01AtanDown
  have hBridge10 : (q11EdgeS000G034082P01AtanDown ^ 2) = N3.frac (1076608584345711941689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1247881984843923406445564566085732583923275369677776899584465769 : Int) * (1076608584345711941689 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1343480457133333543596931771029226243803614030418998597581475406187857134262744543841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082P01AtanP3 * (q11EdgeS000G034082P01AtanDown ^ 2)) = N3.frac (1343480457133333543596931771029226243803614030418998597581475406187857134262744543841) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1343480457133333543596931771029226243803614030418998597581475406187857134262744543841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1343480457133333543596931771029226243803614030418998597581475406187857134262744543841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082P01AtanP3 * (q11EdgeS000G034082P01AtanDown ^ 2)) = q11EdgeS000G034082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P01AtanDown ^ 2) 3 q11EdgeS000G034082P01AtanP3 q11EdgeS000G034082P01AtanP4 q11EdgeS000G034082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8117d0534e838ab3 : q11EdgeS000G034082P01AtanP5 = N3.frac (1446402593050448163028385050874557704702415038084554518091853177091593509363515342678489516889462696087449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G034082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P01AtanP5_exact : (q11EdgeS000G034082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G034082P01AtanP5 := by
  have hBridge1 : q11EdgeS000G034082P01AtanP5 = N3.frac (1446402593050448163028385050874557704702415038084554518091853177091593509363515342678489516889462696087449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8117d0534e838ab3
  have hBridge2 : q11EdgeS000G034082P01AtanP4 = N3.frac (1343480457133333543596931771029226243803614030418998597581475406187857134262744543841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7649e67c26a65653
  have hBridge3 : q11EdgeS000G034082P01AtanDown = N3.frac (32811714133) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32811714133 : Int) * (32811714133 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1076608584345711941689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G034082P01AtanDown * q11EdgeS000G034082P01AtanDown) = N3.frac (1076608584345711941689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P01AtanDown ^ 2) = (q11EdgeS000G034082P01AtanDown * q11EdgeS000G034082P01AtanDown) := pow_two q11EdgeS000G034082P01AtanDown
  have hBridge10 : (q11EdgeS000G034082P01AtanDown ^ 2) = N3.frac (1076608584345711941689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1343480457133333543596931771029226243803614030418998597581475406187857134262744543841 : Int) * (1076608584345711941689 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1446402593050448163028385050874557704702415038084554518091853177091593509363515342678489516889462696087449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082P01AtanP4 * (q11EdgeS000G034082P01AtanDown ^ 2)) = N3.frac (1446402593050448163028385050874557704702415038084554518091853177091593509363515342678489516889462696087449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1446402593050448163028385050874557704702415038084554518091853177091593509363515342678489516889462696087449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1446402593050448163028385050874557704702415038084554518091853177091593509363515342678489516889462696087449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082P01AtanP4 * (q11EdgeS000G034082P01AtanDown ^ 2)) = q11EdgeS000G034082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P01AtanDown ^ 2) 4 q11EdgeS000G034082P01AtanP4 q11EdgeS000G034082P01AtanP5 q11EdgeS000G034082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_26620a3aa2727efb : q11EdgeS000G034082P01AtanP6 = N3.frac (1557209448098009886270865713401011750445741587194265300737436656734593967524083360264533857689331338693018516310540897132761361) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G034082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P01AtanP6_exact : (q11EdgeS000G034082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G034082P01AtanP6 := by
  have hBridge1 : q11EdgeS000G034082P01AtanP6 = N3.frac (1557209448098009886270865713401011750445741587194265300737436656734593967524083360264533857689331338693018516310540897132761361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_26620a3aa2727efb
  have hBridge2 : q11EdgeS000G034082P01AtanP5 = N3.frac (1446402593050448163028385050874557704702415038084554518091853177091593509363515342678489516889462696087449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8117d0534e838ab3
  have hBridge3 : q11EdgeS000G034082P01AtanDown = N3.frac (32811714133) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32811714133 : Int) * (32811714133 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1076608584345711941689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G034082P01AtanDown * q11EdgeS000G034082P01AtanDown) = N3.frac (1076608584345711941689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P01AtanDown ^ 2) = (q11EdgeS000G034082P01AtanDown * q11EdgeS000G034082P01AtanDown) := pow_two q11EdgeS000G034082P01AtanDown
  have hBridge10 : (q11EdgeS000G034082P01AtanDown ^ 2) = N3.frac (1076608584345711941689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1446402593050448163028385050874557704702415038084554518091853177091593509363515342678489516889462696087449 : Int) * (1076608584345711941689 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1557209448098009886270865713401011750445741587194265300737436656734593967524083360264533857689331338693018516310540897132761361 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082P01AtanP5 * (q11EdgeS000G034082P01AtanDown ^ 2)) = N3.frac (1557209448098009886270865713401011750445741587194265300737436656734593967524083360264533857689331338693018516310540897132761361) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1557209448098009886270865713401011750445741587194265300737436656734593967524083360264533857689331338693018516310540897132761361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1557209448098009886270865713401011750445741587194265300737436656734593967524083360264533857689331338693018516310540897132761361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082P01AtanP5 * (q11EdgeS000G034082P01AtanDown ^ 2)) = q11EdgeS000G034082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P01AtanDown ^ 2) 5 q11EdgeS000G034082P01AtanP5 q11EdgeS000G034082P01AtanP6 q11EdgeS000G034082P01AtanP5_exact hBridge19
def q11EdgeS000G034082P01AtanSeries : QI := ⟨((419326079245516629751999750974888653437916943487086277156549288698308716100741420488429722160214853167682380331419946935693982004368984227345461374867394577657 : Rat) / (4095 * 2 ^ 520)), ((419326079258300190097733407253801412695272276441690202542380098781387957598804886532238232678570207335940399757430725818377663127161921123687227732601862306567 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS000G034082P01AtanShifted : QI := ⟨((419326079245516629751999750974888653437916943487086277156549288698308716100741420488429722160214853167682380331419946935693982004368984227345461374867394577657 : Rat) / (4095 * 2 ^ 520)), ((419326079258300190097733407253801412695272276441690202542380098781387957598804886532238232678570207335940399757430725818377663127161921123687227732601862306567 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS000G034082P01AtanPositive : QI := ⟨((413117862095885949910525041128564427088103510045409195632364466100407330802704071476680747539675103125190027406247763337639636653380410080607037878910170384025142725043812437 : Rat) / (78105926513671875 * 2 ^ 520)), ((413117862096129776975344606373706407759308697697714792717318282589975971142111787955166246136980188460003388073424628341020674405735284160893002896417371900556919660900255659 : Rat) / (78105926513671875 * 2 ^ 520))⟩
def q11EdgeS000G034082P01AtanValue : QI := ⟨((847153423499 : Rat) / 549755813888), ((211788355875 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_2950d4fb0a7ce2a3 : q11EdgeS000G034082P01AtanSeries.lo = N3.frac (419326079245516629751999750974888653437916943487086277156549288698308716100741420488429722160214853167682380331419946935693982004368984227345461374867394577657) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G034082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4b8ed93c1c9802ea : q11EdgeS000G034082P01AtanSeries.hi = N3.frac (419326079258300190097733407253801412695272276441690202542380098781387957598804886532238232678570207335940399757430725818377663127161921123687227732601862306567) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G034082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P01AtanSeries_exact : atser q11EdgeS000G034082P01AtanRatio = q11EdgeS000G034082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G034082P01AtanRatio q11EdgeS000G034082P01AtanDown q11EdgeS000G034082P01AtanUp q11EdgeS000G034082P01AtanH0 q11EdgeS000G034082P01AtanP6 q11EdgeS000G034082P01AtanSeries
    q11EdgeS000G034082P01AtanDown_exact q11EdgeS000G034082P01AtanUp_exact q11EdgeS000G034082P01AtanH0_exact q11EdgeS000G034082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082P01AtanDown = N3.frac (32811714133) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G034082P01AtanUp = N3.frac (16405857067) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G034082P01AtanH0 = N3.frac (813167380227025652797503191366036119666174375951187483903195637819548264510767099498768555116954176817997841027506373509463) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ca9b0dc65f2d700d
  have hBridge7 : q11EdgeS000G034082P01AtanP6 = N3.frac (1557209448098009886270865713401011750445741587194265300737436656734593967524083360264533857689331338693018516310540897132761361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_26620a3aa2727efb
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (32811714133 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32811714133 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G034082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (32811714133 : Int) * (813167380227025652797503191366036119666174375951187483903195637819548264510767099498768555116954176817997841027506373509463 : Int) * (((315 * 2 ^ 440 : Nat) : Int) : Int) = (26681415622289682360449386451257570923839093013440033683719194313307621094323559169295161416026954831412480729205718117428023926340579 : Int) * 1099511627776 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G034082P01AtanDown * q11EdgeS000G034082P01AtanH0) = N3.frac (26681415622289682360449386451257570923839093013440033683719194313307621094323559169295161416026954831412480729205718117428023926340579) (((315 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (32811714133 : Int) * (1557209448098009886270865713401011750445741587194265300737436656734593967524083360264533857689331338693018516310540897132761361 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (51094711256198600954527487194545104748599608286207926584758045671970746514226509009861936197002043809113525400057265771325525126040015013 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G034082P01AtanDown * q11EdgeS000G034082P01AtanP6) = N3.frac (51094711256198600954527487194545104748599608286207926584758045671970746514226509009861936197002043809113525400057265771325525126040015013) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (51094711256198600954527487194545104748599608286207926584758045671970746514226509009861936197002043809113525400057265771325525126040015013 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (51094711256198600954527487194545104748599608286207926584758045671970746514226509009861936197002043809113525400057265771325525126040015013 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G034082P01AtanDown * q11EdgeS000G034082P01AtanP6) / (13 : Rat)) = N3.frac (51094711256198600954527487194545104748599608286207926584758045671970746514226509009861936197002043809113525400057265771325525126040015013) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((26681415622289682360449386451257570923839093013440033683719194313307621094323559169295161416026954831412480729205718117428023926340579 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (51094711256198600954527487194545104748599608286207926584758045671970746514226509009861936197002043809113525400057265771325525126040015013 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (419326079245516629751999750974888653437916943487086277156549288698308716100741420488429722160214853167682380331419946935693982004368984227345461374867394577657 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G034082P01AtanDown * q11EdgeS000G034082P01AtanH0) - ((q11EdgeS000G034082P01AtanDown * q11EdgeS000G034082P01AtanP6) / (13 : Rat))) = N3.frac (419326079245516629751999750974888653437916943487086277156549288698308716100741420488429722160214853167682380331419946935693982004368984227345461374867394577657) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((26681415622289682360449386451257570923839093013440033683719194313307621094323559169295161416026954831412480729205718117428023926340579 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (51094711256198600954527487194545104748599608286207926584758045671970746514226509009861936197002043809113525400057265771325525126040015013 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (419326079245516629784189419066293772039269260419649693148167041918619709849138989261771292464177553843895400135531234535435503006405061663280542204272604035847 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G034082P01AtanDown * q11EdgeS000G034082P01AtanH0) + ((q11EdgeS000G034082P01AtanDown * q11EdgeS000G034082P01AtanP6) / (13 : Rat))) = N3.frac (419326079245516629784189419066293772039269260419649693148167041918619709849138989261771292464177553843895400135531234535435503006405061663280542204272604035847) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((16405857067 : Int) * 1099511627776 - (32811714133 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G034082P01AtanUp - q11EdgeS000G034082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((419326079245516629784189419066293772039269260419649693148167041918619709849138989261771292464177553843895400135531234535435503006405061663280542204272604035847 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 520 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (419326079258300190097733407253801412695272276441690202542380098781387957598804886532238232678570207335940399757430725818377663127161921123687227732601862306567 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G034082P01AtanDown * q11EdgeS000G034082P01AtanH0) + ((q11EdgeS000G034082P01AtanDown * q11EdgeS000G034082P01AtanP6) / (13 : Rat))) + (q11EdgeS000G034082P01AtanUp - q11EdgeS000G034082P01AtanDown)) = N3.frac (419326079258300190097733407253801412695272276441690202542380098781387957598804886532238232678570207335940399757430725818377663127161921123687227732601862306567) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G034082P01AtanSeries.lo = N3.frac (419326079245516629751999750974888653437916943487086277156549288698308716100741420488429722160214853167682380331419946935693982004368984227345461374867394577657) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2950d4fb0a7ce2a3
  have hBridge52 : q11EdgeS000G034082P01AtanSeries.hi = N3.frac (419326079258300190097733407253801412695272276441690202542380098781387957598804886532238232678570207335940399757430725818377663127161921123687227732601862306567) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4b8ed93c1c9802ea
  have hInt53 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (419326079245516629751999750974888653437916943487086277156549288698308716100741420488429722160214853167682380331419946935693982004368984227345461374867394577657 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (419326079245516629751999750974888653437916943487086277156549288698308716100741420488429722160214853167682380331419946935693982004368984227345461374867394577657 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G034082P01AtanDown * q11EdgeS000G034082P01AtanH0) - ((q11EdgeS000G034082P01AtanDown * q11EdgeS000G034082P01AtanP6) / (13 : Rat))) = q11EdgeS000G034082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (419326079258300190097733407253801412695272276441690202542380098781387957598804886532238232678570207335940399757430725818377663127161921123687227732601862306567 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (419326079258300190097733407253801412695272276441690202542380098781387957598804886532238232678570207335940399757430725818377663127161921123687227732601862306567 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G034082P01AtanDown * q11EdgeS000G034082P01AtanH0) + ((q11EdgeS000G034082P01AtanDown * q11EdgeS000G034082P01AtanP6) / (13 : Rat))) + (q11EdgeS000G034082P01AtanUp - q11EdgeS000G034082P01AtanDown)) = q11EdgeS000G034082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_54c868219607011c : q11EdgeS000G034082P01AtanShifted.lo = N3.frac (419326079245516629751999750974888653437916943487086277156549288698308716100741420488429722160214853167682380331419946935693982004368984227345461374867394577657) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G034082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ea3d5a8a5c7ce94c : q11EdgeS000G034082P01AtanShifted.hi = N3.frac (419326079258300190097733407253801412695272276441690202542380098781387957598804886532238232678570207335940399757430725818377663127161921123687227732601862306567) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G034082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P01AtanShifted_exact : atanS q11EdgeS000G034082P01AtanReduced = q11EdgeS000G034082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G034082P01AtanReduced q11EdgeS000G034082P01AtanRatio q11EdgeS000G034082P01AtanIndex q11EdgeS000G034082P01AtanSeries q11EdgeS000G034082P01AtanShifted
    q11EdgeS000G034082P01AtanIndex_exact q11EdgeS000G034082P01AtanRatio_exact q11EdgeS000G034082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082P01AtanSeries.lo = N3.frac (419326079245516629751999750974888653437916943487086277156549288698308716100741420488429722160214853167682380331419946935693982004368984227345461374867394577657) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2950d4fb0a7ce2a3
  have hBridge5 : q11EdgeS000G034082P01AtanSeries.hi = N3.frac (419326079258300190097733407253801412695272276441690202542380098781387957598804886532238232678570207335940399757430725818377663127161921123687227732601862306567) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4b8ed93c1c9802ea
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt8 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt9 : ((0 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (419326079245516629751999750974888653437916943487086277156549288698308716100741420488429722160214853167682380331419946935693982004368984227345461374867394577657 : Int) * 1) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (419326079245516629751999750974888653437916943487086277156549288698308716100741420488429722160214853167682380331419946935693982004368984227345461374867394577657 : Int) * 1 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G034082P01AtanSeries.lo) = N3.frac (419326079245516629751999750974888653437916943487086277156549288698308716100741420488429722160214853167682380331419946935693982004368984227345461374867394577657) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt13 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt14 : ((0 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (419326079258300190097733407253801412695272276441690202542380098781387957598804886532238232678570207335940399757430725818377663127161921123687227732601862306567 : Int) * 1) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (419326079258300190097733407253801412695272276441690202542380098781387957598804886532238232678570207335940399757430725818377663127161921123687227732601862306567 : Int) * 1 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G034082P01AtanSeries.hi) = N3.frac (419326079258300190097733407253801412695272276441690202542380098781387957598804886532238232678570207335940399757430725818377663127161921123687227732601862306567) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G034082P01AtanShifted.lo = N3.frac (419326079245516629751999750974888653437916943487086277156549288698308716100741420488429722160214853167682380331419946935693982004368984227345461374867394577657) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_54c868219607011c
  have hBridge17 : q11EdgeS000G034082P01AtanShifted.hi = N3.frac (419326079258300190097733407253801412695272276441690202542380098781387957598804886532238232678570207335940399757430725818377663127161921123687227732601862306567) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ea3d5a8a5c7ce94c
  have hInt18 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt19 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt20 : (419326079245516629751999750974888653437916943487086277156549288698308716100741420488429722160214853167682380331419946935693982004368984227345461374867394577657 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (419326079245516629751999750974888653437916943487086277156549288698308716100741420488429722160214853167682380331419946935693982004368984227345461374867394577657 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G034082P01AtanSeries.lo) = q11EdgeS000G034082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt23 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt24 : (419326079258300190097733407253801412695272276441690202542380098781387957598804886532238232678570207335940399757430725818377663127161921123687227732601862306567 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (419326079258300190097733407253801412695272276441690202542380098781387957598804886532238232678570207335940399757430725818377663127161921123687227732601862306567 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G034082P01AtanSeries.hi) = q11EdgeS000G034082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G034082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_b21f5c34c8e5feaa : q11EdgeS000G034082P01AtanPositive.lo = N3.frac (413117862095885949910525041128564427088103510045409195632364466100407330802704071476680747539675103125190027406247763337639636653380410080607037878910170384025142725043812437) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G034082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b6c0f5fb1562ba69 : q11EdgeS000G034082P01AtanPositive.hi = N3.frac (413117862096129776975344606373706407759308697697714792717318282589975971142111787955166246136980188460003388073424628341020674405735284160893002896417371900556919660900255659) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G034082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P01AtanPositive_exact : atanP q11EdgeS000G034082P01AtanMagnitude = q11EdgeS000G034082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G034082P01AtanMagnitude q11EdgeS000G034082P01AtanReduced q11EdgeS000G034082P01AtanShifted q11EdgeS000G034082P01AtanPositive
    q11EdgeS000G034082P01AtanReduced_exact q11EdgeS000G034082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082P01AtanMagnitude = N3.frac (1269395054177293870223) (37881388962500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (37881388962500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37881388962499999999 rfl
  have hInt7 : (1 : Int) * 37881388962500000000 < (1269395054177293870223 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1231513665214793870222 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G034082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G034082P01AtanShifted.lo = N3.frac (419326079245516629751999750974888653437916943487086277156549288698308716100741420488429722160214853167682380331419946935693982004368984227345461374867394577657) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_54c868219607011c
  have hBridge24 : q11EdgeS000G034082P01AtanShifted.hi = N3.frac (419326079258300190097733407253801412695272276441690202542380098781387957598804886532238232678570207335940399757430725818377663127161921123687227732601862306567) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ea3d5a8a5c7ce94c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) - (419326079258300190097733407253801412695272276441690202542380098781387957598804886532238232678570207335940399757430725818377663127161921123687227732601862306567 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (413117862095885949910525041128564427088103510045409195632364466100407330802704071476680747539675103125190027406247763337639636653380410080607037878910170384025142725043812437 : Int) * 100000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G034082P01AtanShifted.hi) = N3.frac (413117862095885949910525041128564427088103510045409195632364466100407330802704071476680747539675103125190027406247763337639636653380410080607037878910170384025142725043812437) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt42 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) - (419326079245516629751999750974888653437916943487086277156549288698308716100741420488429722160214853167682380331419946935693982004368984227345461374867394577657 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (413117862096129776975344606373706407759308697697714792717318282589975971142111787955166246136980188460003388073424628341020674405735284160893002896417371900556919660900255659 : Int) * 200000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G034082P01AtanShifted.lo) = N3.frac (413117862096129776975344606373706407759308697697714792717318282589975971142111787955166246136980188460003388073424628341020674405735284160893002896417371900556919660900255659) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G034082P01AtanPositive.lo = N3.frac (413117862095885949910525041128564427088103510045409195632364466100407330802704071476680747539675103125190027406247763337639636653380410080607037878910170384025142725043812437) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b21f5c34c8e5feaa
  have hBridge46 : q11EdgeS000G034082P01AtanPositive.hi = N3.frac (413117862096129776975344606373706407759308697697714792717318282589975971142111787955166246136980188460003388073424628341020674405735284160893002896417371900556919660900255659) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b6c0f5fb1562ba69
  have hInt47 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (413117862095885949910525041128564427088103510045409195632364466100407330802704071476680747539675103125190027406247763337639636653380410080607037878910170384025142725043812437 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (413117862095885949910525041128564427088103510045409195632364466100407330802704071476680747539675103125190027406247763337639636653380410080607037878910170384025142725043812437 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G034082P01AtanShifted.hi) = q11EdgeS000G034082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (413117862096129776975344606373706407759308697697714792717318282589975971142111787955166246136980188460003388073424628341020674405735284160893002896417371900556919660900255659 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (413117862096129776975344606373706407759308697697714792717318282589975971142111787955166246136980188460003388073424628341020674405735284160893002896417371900556919660900255659 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G034082P01AtanShifted.lo) = q11EdgeS000G034082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G034082P01AtanValue_exact : atanI q11EdgeS000G034082P01AtanArgument = q11EdgeS000G034082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G034082P01AtanArgument q11EdgeS000G034082P01AtanMagnitude q11EdgeS000G034082P01AtanPositive q11EdgeS000G034082P01AtanValue
    q11EdgeS000G034082P01AtanMagnitude_exact q11EdgeS000G034082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082P01AtanArgument = N3.frac (1269395054177293870223) (37881388962500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (37881388962500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37881388962499999999 rfl
  have hInt7 : (0 : Int) * 37881388962500000000 ≤ (1269395054177293870223 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1269395054177293870223 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G034082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G034082P01AtanPositive.lo = N3.frac (413117862095885949910525041128564427088103510045409195632364466100407330802704071476680747539675103125190027406247763337639636653380410080607037878910170384025142725043812437) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b21f5c34c8e5feaa
  have hBridge10 : q11EdgeS000G034082P01AtanPositive.hi = N3.frac (413117862096129776975344606373706407759308697697714792717318282589975971142111787955166246136980188460003388073424628341020674405735284160893002896417371900556919660900255659) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b6c0f5fb1562ba69
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1694306846998 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) ≤ (413117862095885949910525041128564427088103510045409195632364466100407330802704071476680747539675103125190027406247763337639636653380410080607037878910170384025142725043812437 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 69340013835485433871722714178872651909981491585712338958824829089644801790578764632040925400057650657687386951652400021988813955271336188988625653174693323646613522703450112 rfl
  have hInt13 : (413117862095885949910525041128564427088103510045409195632364466100407330802704071476680747539675103125190027406247763337639636653380410080607037878910170384025142725043812437 : Int) * 1099511627776 < ((1694306846998 : Int)+1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 198750676951208585282357521991307718656561491985214667299856733957428556134964081412898895161433899812970232478394769793666079355836677502078980756395201076353386477296549887 rfl
  have hBridge14 : (rdn q11EdgeS000G034082P01AtanPositive.lo) = N3.frac (1694306846998) 1099511627776 := root129_rdn_cert (1694306846998 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1694306847000 : Int)-1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) < (413117862096129776975344606373706407759308697697714792717318282589975971142111787955166246136980188460003388073424628341020674405735284160893002896417371900556919660900255659 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 69340015984395861136338122038237208625501478287956658929349129707846908859724964520980208201790248507637981877697792870149897866895630464256496487914631696898041201645584383 rfl
  have hInt17 : (413117862096129776975344606373706407759308697697714792717318282589975971142111787955166246136980188460003388073424628341020674405735284160893002896417371900556919660900255659 : Int) * 1099511627776 ≤ (1694306847000 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 198750674802298158017742114131943161941041505282970347329332433339226449065817881523959612359701301963019637552349376945504995444212383226811109921655262703101958798354415616 rfl
  have hBridge18 : (rup q11EdgeS000G034082P01AtanPositive.hi) = N3.frac (1694306847000) 1099511627776 := root129_rup_cert (1694306847000 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G034082P01AtanValue.lo = N3.frac (847153423499) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G034082P01AtanValue.hi = N3.frac (211788355875) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1694306846998 : Int) * 549755813888 = (847153423499 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G034082P01AtanPositive.lo) = q11EdgeS000G034082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1694306847000 : Int) * 137438953472 = (211788355875 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G034082P01AtanPositive.hi) = q11EdgeS000G034082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G034082P01 : EV := ⟨⟨((-548356305993 : Rat) / 1099511627776), ((-274178152995 : Rat) / 549755813888)⟩, ⟨((194692965535 : Rat) / 274877906944), ((778771862141 : Rat) / 1099511627776)⟩, ⟨((847153423499 : Rat) / 549755813888), ((211788355875 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS000G034082P01AtU_exact : edge q11EdgeS000G034082P01U q11EdgeS000G034082Y = q11EdgeS000G034082P01 := by
  refine q11Edge082_exact q11EdgeS000G034082P01U q11EdgeS000G034082Y q11EdgeS000G034082P01LogArgument q11EdgeS000G034082P01AtanArgument q11EdgeS000G034082P01LogValue q11EdgeS000G034082P01AtanValue q11EdgeS000G034082P01
    q11EdgeS000G034082P01LogArgument_exact q11EdgeS000G034082P01AtanArgument_exact q11EdgeS000G034082P01LogValue_exact q11EdgeS000G034082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082P01U = N3.frac (1269395054177293870223) (625437825252677322500) := rfl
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
  have hInt18 : (0 : Int) * 625437825252677322500 ≤ (1269395054177293870223 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1269395054177293870223 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G034082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250175130101070929 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250175130101070928 rfl
  have hInt22 : (0 : Int) * 250175130101070929 ≤ (15152555585000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15152555585000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G034082P01LogValue.lo = N3.frac (194692965535) (137438953472) := rfl
  have hBridge25 : q11EdgeS000G034082P01LogValue.hi = N3.frac (778771862141) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (194692965535 : Int) * (274877906944 : Int) = (194692965535 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P01LogValue.lo) = N3.frac (194692965535) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (778771862141 : Int) * (1099511627776 : Int) = (778771862141 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P01LogValue.hi) = N3.frac (778771862141) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G034082P01AtanValue.lo = N3.frac (847153423499) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G034082P01AtanValue.hi = N3.frac (211788355875) (137438953472) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((194692965535 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-80184941409 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P01LogValue.lo) - (1 : Rat)) = N3.frac (-80184941409) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (625437825252677322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (171919040329063170341014077440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1269395054177293870223 : Int) * (-80184941409 : Int) * (171919040329063170341014077440000 : Int) = (-101786368044080689682006104764207 : Int) * 625437825252677322500 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS000G034082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P01LogValue.lo) - (1 : Rat))) = N3.frac (-101786368044080689682006104764207) (171919040329063170341014077440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250175130101070929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2148988004113289629262675968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (15152555585000000 : Int) * (847153423499 : Int) * (2148988004113289629262675968 : Int) = (200570927165494417061171875 : Int) * 250175130101070929 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G034082Y * q11EdgeS000G034082P01AtanValue.lo) = N3.frac (200570927165494417061171875) (2148988004113289629262675968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (171919040329063170341014077440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2148988004113289629262675968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (171919040329063170341014077440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-101786368044080689682006104764207 : Int) * 2148988004113289629262675968 + (200570927165494417061171875 : Int) * 171919040329063170341014077440000) * (171919040329063170341014077440000 : Int) = (-85740693870841136317112354764207 : Int) * 171919040329063170341014077440000 * 2148988004113289629262675968 := rfl
  have hBridge57 : ((q11EdgeS000G034082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082P01AtanValue.lo)) = N3.frac (-85740693870841136317112354764207) (171919040329063170341014077440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((778771862141 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-320739765635 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P01LogValue.hi) - (1 : Rat)) = N3.frac (-320739765635) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (625437825252677322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (137535232263250536272811261952000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1269395054177293870223 : Int) * (-320739765635 : Int) * (137535232263250536272811261952000 : Int) = (-81429094435010672734769425037321 : Int) * 625437825252677322500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G034082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P01LogValue.hi) - (1 : Rat))) = N3.frac (-81429094435010672734769425037321) (137535232263250536272811261952000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250175130101070929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (537247001028322407315668992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (15152555585000000 : Int) * (211788355875 : Int) * (537247001028322407315668992 : Int) = (50142731791432793935546875 : Int) * 250175130101070929 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS000G034082Y * q11EdgeS000G034082P01AtanValue.hi) = N3.frac (50142731791432793935546875) (537247001028322407315668992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (137535232263250536272811261952000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (537247001028322407315668992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (137535232263250536272811261952000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-81429094435010672734769425037321 : Int) * 537247001028322407315668992 + (50142731791432793935546875 : Int) * 137535232263250536272811261952000) * (137535232263250536272811261952000 : Int) = (-68592555096403877487269425037321 : Int) * 137535232263250536272811261952000 * 537247001028322407315668992 := rfl
  have hBridge77 : ((q11EdgeS000G034082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082P01AtanValue.hi)) = N3.frac (-68592555096403877487269425037321) (137535232263250536272811261952000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (171919040329063170341014077440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-548356305993 : Int) * 171919040329063170341014077440000 ≤ (-85740693870841136317112354764207 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 134427152214082695935610866106368 rfl
  have hInt80 : (-85740693870841136317112354764207 : Int) * 1099511627776 < ((-548356305993 : Int)+1) * 171919040329063170341014077440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37491888114980474405403211333631 rfl
  have hBridge81 : (rdn ((q11EdgeS000G034082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082P01AtanValue.lo))) = N3.frac (-548356305993) 1099511627776 := root129_rdn_cert (-548356305993 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (137535232263250536272811261952000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-548356305990 : Int)-1) * 137535232263250536272811261952000 < (-68592555096403877487269425037321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 128274592762850772481345694203903 rfl
  have hInt84 : (-68592555096403877487269425037321 : Int) * 1099511627776 ≤ (-548356305990 : Int) * 137535232263250536272811261952000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9260639500399763791465567748096 rfl
  have hBridge85 : (rup ((q11EdgeS000G034082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082P01AtanValue.hi))) = N3.frac (-548356305990) 1099511627776 := root129_rup_cert (-548356305990 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G034082P01.g.lo = N3.frac (-548356305993) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-548356305993 : Int) * 1099511627776 = (-548356305993 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G034082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082P01AtanValue.lo))) = q11EdgeS000G034082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G034082P01.g.hi = N3.frac (-274178152995) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-548356305990 : Int) * 549755813888 = (-274178152995 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G034082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082P01AtanValue.hi))) = q11EdgeS000G034082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G034082P01.l.lo = N3.frac (194692965535) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (194692965535 : Int) * 274877906944 = (194692965535 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P01LogValue.lo) = q11EdgeS000G034082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G034082P01.l.hi = N3.frac (778771862141) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (778771862141 : Int) * 1099511627776 = (778771862141 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P01LogValue.hi) = q11EdgeS000G034082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G034082P01.a.lo = N3.frac (847153423499) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (847153423499 : Int) * 549755813888 = (847153423499 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G034082P01AtanValue.lo = q11EdgeS000G034082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G034082P01.a.hi = N3.frac (211788355875) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (211788355875 : Int) * 137438953472 = (211788355875 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS000G034082P01AtanValue.hi = q11EdgeS000G034082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G034082P01_exact : edge (q11EdgeS000G034082X - pinnedEdge 1) q11EdgeS000G034082Y = q11EdgeS000G034082P01 := by
  rw [q11EdgeS000G034082P01U_exact]
  exact q11EdgeS000G034082P01AtU_exact

end Li2Lean.P0.Q11Data
end
