/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G038.Coordinates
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
def q11EdgeS002G038082P00U : Rat := ((2691344722997531984559 : Rat) / 1260383001005667205000)
def q11EdgeS002G038082P00LogArgument : Rat := ((7311398287473936405508795355414217014424481 : Rat) / 1588565309224051698690396527212512025000000)
def q11EdgeS002G038082P00AtanArgument : Rat := ((2691344722997531984559 : Rat) / 260886698525000000000)
theorem q11EdgeS002G038082P00U_exact : q11EdgeS002G038082X - pinnedEdge 0 = q11EdgeS002G038082P00U := by
  have hBridge1 : q11EdgeS002G038082X = N3.frac (3006440473248948785809) (1260383001005667205000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3006440473248948785809 : Int) * 32 - (8 : Int) * 1260383001005667205000) * (1260383001005667205000 : Int) = (2691344722997531984559 : Int) * 1260383001005667205000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G038082X - pinnedEdge 0) = N3.frac (2691344722997531984559) (1260383001005667205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G038082P00U = N3.frac (2691344722997531984559) (1260383001005667205000) := rfl
  have hInt9 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2691344722997531984559 : Int) * 1260383001005667205000 = (2691344722997531984559 : Int) * 1260383001005667205000 := rfl
  have hBridge12 : (q11EdgeS002G038082X - pinnedEdge 0) = q11EdgeS002G038082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G038082P00LogArgument_exact : q11EdgeS002G038082P00U ^ 2 + q11EdgeS002G038082Y ^ 2 = q11EdgeS002G038082P00LogArgument := by
  have hBridge1 : q11EdgeS002G038082P00U = N3.frac (2691344722997531984559) (1260383001005667205000) := rfl
  have hInt2 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2691344722997531984559 : Int) * (2691344722997531984559 : Int) * (1588565309224051698690396527212512025000000 : Int) = (7243336418006662168333170355414217014424481 : Int) * 1260383001005667205000 * 1260383001005667205000 := rfl
  have hBridge6 : (q11EdgeS002G038082P00U * q11EdgeS002G038082P00U) = N3.frac (7243336418006662168333170355414217014424481) (1588565309224051698690396527212512025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P00U ^ 2) = (q11EdgeS002G038082P00U * q11EdgeS002G038082P00U) := pow_two q11EdgeS002G038082P00U
  have hBridge8 : (q11EdgeS002G038082P00U ^ 2) = N3.frac (7243336418006662168333170355414217014424481) (1588565309224051698690396527212512025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082Y = N3.frac (52177339705000000) (252076600201133441) := rfl
  have hInt10 : (252076600201133441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (252076600201133441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63542612368962067947615861088500481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (52177339705000000 : Int) * (52177339705000000 : Int) * (63542612368962067947615861088500481 : Int) = (2722474778690969487025000000000000 : Int) * 252076600201133441 * 252076600201133441 := rfl
  have hBridge14 : (q11EdgeS002G038082Y * q11EdgeS002G038082Y) = N3.frac (2722474778690969487025000000000000) (63542612368962067947615861088500481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G038082Y ^ 2) = (q11EdgeS002G038082Y * q11EdgeS002G038082Y) := pow_two q11EdgeS002G038082Y
  have hBridge16 : (q11EdgeS002G038082Y ^ 2) = N3.frac (2722474778690969487025000000000000) (63542612368962067947615861088500481) := hBridge15.trans hBridge14
  have hInt17 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63542612368962067947615861088500481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((7243336418006662168333170355414217014424481 : Int) * 63542612368962067947615861088500481 + (2722474778690969487025000000000000 : Int) * 1588565309224051698690396527212512025000000) * (1588565309224051698690396527212512025000000 : Int) = (7311398287473936405508795355414217014424481 : Int) * 1588565309224051698690396527212512025000000 * 63542612368962067947615861088500481 := rfl
  have hBridge21 : ((q11EdgeS002G038082P00U ^ 2) + (q11EdgeS002G038082Y ^ 2)) = N3.frac (7311398287473936405508795355414217014424481) (1588565309224051698690396527212512025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G038082P00LogArgument = N3.frac (7311398287473936405508795355414217014424481) (1588565309224051698690396527212512025000000) := rfl
  have hInt23 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7311398287473936405508795355414217014424481 : Int) * 1588565309224051698690396527212512025000000 = (7311398287473936405508795355414217014424481 : Int) * 1588565309224051698690396527212512025000000 := rfl
  have hBridge26 : ((q11EdgeS002G038082P00U ^ 2) + (q11EdgeS002G038082Y ^ 2)) = q11EdgeS002G038082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G038082P00AtanArgument_exact : q11EdgeS002G038082P00U / q11EdgeS002G038082Y = q11EdgeS002G038082P00AtanArgument := by
  have hBridge1 : q11EdgeS002G038082P00U = N3.frac (2691344722997531984559) (1260383001005667205000) := rfl
  have hBridge2 : q11EdgeS002G038082Y = N3.frac (52177339705000000) (252076600201133441) := rfl
  have hInt3 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (252076600201133441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (260886698525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52177339705000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2691344722997531984559 : Int) * 252076600201133441 * (260886698525000000000 : Int) = (2691344722997531984559 : Int) * 1260383001005667205000 * (52177339705000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G038082P00U / q11EdgeS002G038082Y) = N3.frac (2691344722997531984559) (260886698525000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G038082P00AtanArgument = N3.frac (2691344722997531984559) (260886698525000000000) := rfl
  have hInt10 : (260886698525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (260886698525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2691344722997531984559 : Int) * 260886698525000000000 = (2691344722997531984559 : Int) * 260886698525000000000 := rfl
  have hBridge13 : (q11EdgeS002G038082P00U / q11EdgeS002G038082Y) = q11EdgeS002G038082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G038082P00LogK : Int := 2
def q11EdgeS002G038082P00LogDown : Rat := ((158141267975 : Rat) / 137438953472)
def q11EdgeS002G038082P00LogUp : Rat := ((1265130143801 : Rat) / 1099511627776)
def q11EdgeS002G038082P00LogY : Rat := ((20702314503 : Rat) / 295580221447)
theorem q11EdgeS002G038082P00LogK_exact : logRed q11EdgeS002G038082P00LogArgument = q11EdgeS002G038082P00LogK := by
  have hBridge1 : q11EdgeS002G038082P00LogArgument = N3.frac (7311398287473936405508795355414217014424481) (1588565309224051698690396527212512025000000) := rfl
  have hInt2 : (1588565309224051698690396527212512025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-139177237577403577388232331506275522186079 : Int) * 7311398287473936405508795355414217014424481 + (640565553440058097705363590900855788253487 : Int) * 1588565309224051698690396527212512025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G038082P00LogArgument.num = (7311398287473936405508795355414217014424481 : Int) ∧ q11EdgeS002G038082P00LogArgument.den = (1588565309224051698690396527212512025000000 : Nat) := N3.canonical hInt2 (-139177237577403577388232331506275522186079) (640565553440058097705363590900855788253487) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 7311398287473936405508795355414217014424481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (7311398287473936405508795355414217014424481 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 7311398287473936405508795355414217014424481 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1588565309224051698690396527212512025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1588565309224051698690396527212512025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1588565309224051698690396527212512025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6354261236896206794761586108850048100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7311398287473936405508795355414217014424481 : Int) * 1 * (6354261236896206794761586108850048100000000 : Int) = (7311398287473936405508795355414217014424481 : Int) * 1588565309224051698690396527212512025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G038082P00LogArgument / pow2z (2 : Int)) = N3.frac (7311398287473936405508795355414217014424481) (6354261236896206794761586108850048100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (6354261236896206794761586108850048100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6354261236896206794761586108850048099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (7311398287473936405508795355414217014424481 : Int) * 3 ≤ (4 : Int) * 6354261236896206794761586108850048100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3482850085163017962519958369157541356726557 rfl
  have hBridge42 : (q11EdgeS002G038082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (6354261236896206794761586108850048100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6354261236896206794761586108850048099999999 rfl
  have hInt45 : (2 : Int) * 6354261236896206794761586108850048100000000 ≤ (7311398287473936405508795355414217014424481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9225672388629395627003213848542554843273443 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G038082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G038082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G038082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 7311398287473936405508795355414217014424481 : Int) - (Nat.log2 1588565309224051698690396527212512025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G038082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G038082P00LogDown_exact : rdn (q11EdgeS002G038082P00LogArgument / pow2z q11EdgeS002G038082P00LogK) = q11EdgeS002G038082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G038082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G038082P00LogK]
  have hBridge8 : pow2z q11EdgeS002G038082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082P00LogArgument = N3.frac (7311398287473936405508795355414217014424481) (1588565309224051698690396527212512025000000) := rfl
  have hInt10 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6354261236896206794761586108850048100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7311398287473936405508795355414217014424481 : Int) * 1 * (6354261236896206794761586108850048100000000 : Int) = (7311398287473936405508795355414217014424481 : Int) * 1588565309224051698690396527212512025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082P00LogArgument / pow2z q11EdgeS002G038082P00LogK) = N3.frac (7311398287473936405508795355414217014424481) (6354261236896206794761586108850048100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6354261236896206794761586108850048100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1265130143800 : Int) * 6354261236896206794761586108850048100000000 ≤ (7311398287473936405508795355414217014424481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1862640464019474110810398872459196133984256 rfl
  have hInt18 : (7311398287473936405508795355414217014424481 : Int) * 1099511627776 < ((1265130143800 : Int)+1) * 6354261236896206794761586108850048100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4491620772876732683951187236390851966015743 rfl
  have hBridge19 : (rdn (q11EdgeS002G038082P00LogArgument / pow2z q11EdgeS002G038082P00LogK)) = N3.frac (1265130143800) 1099511627776 := root129_rdn_cert (1265130143800 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G038082P00LogDown = N3.frac (158141267975) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1265130143800 : Int) * 137438953472 = (158141267975 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G038082P00LogArgument / pow2z q11EdgeS002G038082P00LogK)) = q11EdgeS002G038082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G038082P00LogUp_exact : rup (q11EdgeS002G038082P00LogArgument / pow2z q11EdgeS002G038082P00LogK) = q11EdgeS002G038082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G038082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G038082P00LogK]
  have hBridge8 : pow2z q11EdgeS002G038082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082P00LogArgument = N3.frac (7311398287473936405508795355414217014424481) (1588565309224051698690396527212512025000000) := rfl
  have hInt10 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6354261236896206794761586108850048100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7311398287473936405508795355414217014424481 : Int) * 1 * (6354261236896206794761586108850048100000000 : Int) = (7311398287473936405508795355414217014424481 : Int) * 1588565309224051698690396527212512025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082P00LogArgument / pow2z q11EdgeS002G038082P00LogK) = N3.frac (7311398287473936405508795355414217014424481) (6354261236896206794761586108850048100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6354261236896206794761586108850048100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1265130143801 : Int)-1) * 6354261236896206794761586108850048100000000 < (7311398287473936405508795355414217014424481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1862640464019474110810398872459196133984255 rfl
  have hInt18 : (7311398287473936405508795355414217014424481 : Int) * 1099511627776 ≤ (1265130143801 : Int) * 6354261236896206794761586108850048100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4491620772876732683951187236390851966015744 rfl
  have hBridge19 : (rup (q11EdgeS002G038082P00LogArgument / pow2z q11EdgeS002G038082P00LogK)) = N3.frac (1265130143801) 1099511627776 := root129_rup_cert (1265130143801 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G038082P00LogUp = N3.frac (1265130143801) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1265130143801 : Int) * 1099511627776 = (1265130143801 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G038082P00LogArgument / pow2z q11EdgeS002G038082P00LogK)) = q11EdgeS002G038082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G038082P00LogY_exact : logCoordinate q11EdgeS002G038082P00LogDown = q11EdgeS002G038082P00LogY := by
  have hBridge1 : q11EdgeS002G038082P00LogDown = N3.frac (158141267975) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((158141267975 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (20702314503 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS002G038082P00LogDown - (1 : Rat)) = N3.frac (20702314503) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((158141267975 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (295580221447 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS002G038082P00LogDown + (1 : Rat)) = N3.frac (295580221447) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (295580221447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (295580221447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20702314503 : Int) * 137438953472 * (295580221447 : Int) = (20702314503 : Int) * 137438953472 * (295580221447 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G038082P00LogDown - (1 : Rat)) / (q11EdgeS002G038082P00LogDown + (1 : Rat))) = N3.frac (20702314503) (295580221447) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G038082P00LogDown = ((q11EdgeS002G038082P00LogDown - (1 : Rat)) / (q11EdgeS002G038082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G038082P00LogDown = N3.frac (20702314503) (295580221447) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G038082P00LogY = N3.frac (20702314503) (295580221447) := rfl
  have hInt23 : (295580221447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (295580221447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20702314503 : Int) * 295580221447 = (20702314503 : Int) * 295580221447 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G038082P00LogDown = q11EdgeS002G038082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G038082P00LogH0 : Rat := ((280432313864100021213700940194293480059818992474356686710591445795877038842998316058135810427973047437496004035161684 : Rat) / 279973154891348110460851118104104949616018758936773909416727233654352937393249797703428576181049054879947748319242695)
def q11EdgeS002G038082P00LogH1 : Rat := ((3214004839626218393605731084853663449900279365032314018957019040739880710670808422442253880663 : Rat) / 9613618979747976195272453880988277617909072245353354384826717366271949768890321582360930814565)
def q11EdgeS002G038082P00LogH2 : Rat := ((7361559140828991814456174435613344844766953450619999127959224273427104 : Rat) / 36678782420977900890888197245848233016700728484852272919188949135277095)
def q11EdgeS002G038082P00LogH3 : Rat := ((12040835268588129804954617127113808510896892593 : Rat) / 83964202204363155273216913795594525151868053291)
def q11EdgeS002G038082P00LogH4 : Rat := ((964901612849263263744980 : Rat) / 8649399063755098318607091)
def q11EdgeS002G038082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G038082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G038082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G038082P00LogP1 : Rat := ((428585825781124137009 : Rat) / 87367667310657558773809)
def q11EdgeS002G038082P00LogP2 : Rat := ((183685810060488090984985512268055003466081 : Rat) / 7633109291305741388474264890508593195624368481)
def q11EdgeS002G038082P00LogP3 : Rat := ((78725134589049008241772928548420655852640431763212024928291729 : Rat) / 666886953108689107107058131742695145758195063360950416712526347914129)
def q11EdgeS002G038082P00LogP4 : Rat := ((33740476817577707979520332469453126472168681748395972688832621720144696923717498561 : Rat) / 58264357453018037547105781096898652229751953002141541726222529492557271326608009590066247361)
def q11EdgeS002G038082P00LogP5 : Rat := ((14460690119110417312414362662993888253874089276048424568913770903416648983221401682849185992573324344049 : Rat) / 5090420998024511099288202147347362720291250162486798353031404248260962498059087230971428657837255543271777242168049)
def q11EdgeS002G038082P00LogP6 : Rat := ((6197646816063880559780090505709954744592288061047646670517325071588621968676619824481801439500392811733793566824526129809441 : Rat) / 444738208226590903937646606547246646009012383072474713874900147479353988466368725838646774035352508224182331379078986127174403949157828641)
theorem q11EdgeS002G038082P00LogH6_exact : hsum (q11EdgeS002G038082P00LogY ^ 2) 6 0 = q11EdgeS002G038082P00LogH6 := by
  have hBridge1 : q11EdgeS002G038082P00LogY = N3.frac (20702314503) (295580221447) := rfl
  have hInt2 : (295580221447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (295580221447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (87367667310657558773809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (20702314503 : Int) * (20702314503 : Int) * (87367667310657558773809 : Int) = (428585825781124137009 : Int) * 295580221447 * 295580221447 := rfl
  have hBridge6 : (q11EdgeS002G038082P00LogY * q11EdgeS002G038082P00LogY) = N3.frac (428585825781124137009) (87367667310657558773809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P00LogY ^ 2) = (q11EdgeS002G038082P00LogY * q11EdgeS002G038082P00LogY) := pow_two q11EdgeS002G038082P00LogY
  have hBridge8 : (q11EdgeS002G038082P00LogY ^ 2) = N3.frac (428585825781124137009) (87367667310657558773809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G038082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G038082P00LogH5_exact : hsum (q11EdgeS002G038082P00LogY ^ 2) 5 1 = q11EdgeS002G038082P00LogH5 := by
  have hBridge1 : q11EdgeS002G038082P00LogY = N3.frac (20702314503) (295580221447) := rfl
  have hInt2 : (295580221447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (295580221447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (87367667310657558773809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (20702314503 : Int) * (20702314503 : Int) * (87367667310657558773809 : Int) = (428585825781124137009 : Int) * 295580221447 * 295580221447 := rfl
  have hBridge6 : (q11EdgeS002G038082P00LogY * q11EdgeS002G038082P00LogY) = N3.frac (428585825781124137009) (87367667310657558773809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P00LogY ^ 2) = (q11EdgeS002G038082P00LogY * q11EdgeS002G038082P00LogY) := pow_two q11EdgeS002G038082P00LogY
  have hBridge8 : (q11EdgeS002G038082P00LogY ^ 2) = N3.frac (428585825781124137009) (87367667310657558773809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (87367667310657558773809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (428585825781124137009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 87367667310657558773809 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G038082P00LogY ^ 2) * q11EdgeS002G038082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G038082P00LogY ^ 2) * q11EdgeS002G038082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G038082P00LogY ^ 2) * q11EdgeS002G038082P00LogH6)) = q11EdgeS002G038082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082P00LogY ^ 2) 5 0 q11EdgeS002G038082P00LogH6 q11EdgeS002G038082P00LogH5 q11EdgeS002G038082P00LogH6_exact hBridge32
theorem q11EdgeS002G038082P00LogH4_exact : hsum (q11EdgeS002G038082P00LogY ^ 2) 4 2 = q11EdgeS002G038082P00LogH4 := by
  have hBridge1 : q11EdgeS002G038082P00LogY = N3.frac (20702314503) (295580221447) := rfl
  have hInt2 : (295580221447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (295580221447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (87367667310657558773809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (20702314503 : Int) * (20702314503 : Int) * (87367667310657558773809 : Int) = (428585825781124137009 : Int) * 295580221447 * 295580221447 := rfl
  have hBridge6 : (q11EdgeS002G038082P00LogY * q11EdgeS002G038082P00LogY) = N3.frac (428585825781124137009) (87367667310657558773809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P00LogY ^ 2) = (q11EdgeS002G038082P00LogY * q11EdgeS002G038082P00LogY) := pow_two q11EdgeS002G038082P00LogY
  have hBridge8 : (q11EdgeS002G038082P00LogY ^ 2) = N3.frac (428585825781124137009) (87367667310657558773809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082P00LogH4 = N3.frac (964901612849263263744980) (8649399063755098318607091) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (87367667310657558773809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (961044340417233146511899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (428585825781124137009 : Int) * (1 : Int) * (961044340417233146511899 : Int) = (428585825781124137009 : Int) * 87367667310657558773809 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G038082P00LogY ^ 2) * q11EdgeS002G038082P00LogH5) = N3.frac (428585825781124137009) (961044340417233146511899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (961044340417233146511899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8649399063755098318607091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 961044340417233146511899 + (428585825781124137009 : Int) * 9) * (8649399063755098318607091 : Int) = (964901612849263263744980 : Int) * 9 * 961044340417233146511899 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G038082P00LogY ^ 2) * q11EdgeS002G038082P00LogH5)) = N3.frac (964901612849263263744980) (8649399063755098318607091) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8649399063755098318607091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8649399063755098318607091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (964901612849263263744980 : Int) * 8649399063755098318607091 = (964901612849263263744980 : Int) * 8649399063755098318607091 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G038082P00LogY ^ 2) * q11EdgeS002G038082P00LogH5)) = q11EdgeS002G038082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082P00LogY ^ 2) 4 1 q11EdgeS002G038082P00LogH5 q11EdgeS002G038082P00LogH4 q11EdgeS002G038082P00LogH5_exact hBridge32
theorem q11EdgeS002G038082P00LogH3_exact : hsum (q11EdgeS002G038082P00LogY ^ 2) 3 3 = q11EdgeS002G038082P00LogH3 := by
  have hBridge1 : q11EdgeS002G038082P00LogY = N3.frac (20702314503) (295580221447) := rfl
  have hInt2 : (295580221447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (295580221447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (87367667310657558773809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (20702314503 : Int) * (20702314503 : Int) * (87367667310657558773809 : Int) = (428585825781124137009 : Int) * 295580221447 * 295580221447 := rfl
  have hBridge6 : (q11EdgeS002G038082P00LogY * q11EdgeS002G038082P00LogY) = N3.frac (428585825781124137009) (87367667310657558773809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P00LogY ^ 2) = (q11EdgeS002G038082P00LogY * q11EdgeS002G038082P00LogY) := pow_two q11EdgeS002G038082P00LogY
  have hBridge8 : (q11EdgeS002G038082P00LogY ^ 2) = N3.frac (428585825781124137009) (87367667310657558773809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082P00LogH3 = N3.frac (12040835268588129804954617127113808510896892593) (83964202204363155273216913795594525151868053291) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082P00LogH4 = N3.frac (964901612849263263744980) (8649399063755098318607091) := rfl
  have hInt19 : (87367667310657558773809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8649399063755098318607091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (83964202204363155273216913795594525151868053291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (428585825781124137009 : Int) * (964901612849263263744980 : Int) * (83964202204363155273216913795594525151868053291 : Int) = (45949239393393337352200870600304917772884980 : Int) * 87367667310657558773809 * 8649399063755098318607091 := rfl
  have hBridge23 : ((q11EdgeS002G038082P00LogY ^ 2) * q11EdgeS002G038082P00LogH4) = N3.frac (45949239393393337352200870600304917772884980) (83964202204363155273216913795594525151868053291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (83964202204363155273216913795594525151868053291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (83964202204363155273216913795594525151868053291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 83964202204363155273216913795594525151868053291 + (45949239393393337352200870600304917772884980 : Int) * 7) * (83964202204363155273216913795594525151868053291 : Int) = (12040835268588129804954617127113808510896892593 : Int) * 7 * 83964202204363155273216913795594525151868053291 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G038082P00LogY ^ 2) * q11EdgeS002G038082P00LogH4)) = N3.frac (12040835268588129804954617127113808510896892593) (83964202204363155273216913795594525151868053291) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (83964202204363155273216913795594525151868053291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (83964202204363155273216913795594525151868053291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12040835268588129804954617127113808510896892593 : Int) * 83964202204363155273216913795594525151868053291 = (12040835268588129804954617127113808510896892593 : Int) * 83964202204363155273216913795594525151868053291 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G038082P00LogY ^ 2) * q11EdgeS002G038082P00LogH4)) = q11EdgeS002G038082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082P00LogY ^ 2) 3 2 q11EdgeS002G038082P00LogH4 q11EdgeS002G038082P00LogH3 q11EdgeS002G038082P00LogH4_exact hBridge32
theorem q11EdgeS002G038082P00LogH2_exact : hsum (q11EdgeS002G038082P00LogY ^ 2) 2 4 = q11EdgeS002G038082P00LogH2 := by
  have hBridge1 : q11EdgeS002G038082P00LogY = N3.frac (20702314503) (295580221447) := rfl
  have hInt2 : (295580221447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (295580221447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (87367667310657558773809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (20702314503 : Int) * (20702314503 : Int) * (87367667310657558773809 : Int) = (428585825781124137009 : Int) * 295580221447 * 295580221447 := rfl
  have hBridge6 : (q11EdgeS002G038082P00LogY * q11EdgeS002G038082P00LogY) = N3.frac (428585825781124137009) (87367667310657558773809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P00LogY ^ 2) = (q11EdgeS002G038082P00LogY * q11EdgeS002G038082P00LogY) := pow_two q11EdgeS002G038082P00LogY
  have hBridge8 : (q11EdgeS002G038082P00LogY ^ 2) = N3.frac (428585825781124137009) (87367667310657558773809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082P00LogH2 = N3.frac (7361559140828991814456174435613344844766953450619999127959224273427104) (36678782420977900890888197245848233016700728484852272919188949135277095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082P00LogH3 = N3.frac (12040835268588129804954617127113808510896892593) (83964202204363155273216913795594525151868053291) := rfl
  have hInt19 : (87367667310657558773809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (83964202204363155273216913795594525151868053291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7335756484195580178177639449169646603340145696970454583837789827055419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (428585825781124137009 : Int) * (12040835268588129804954617127113808510896892593 : Int) * (7335756484195580178177639449169646603340145696970454583837789827055419 : Int) = (5160531326682327255706997288739648285361550729908908824286889274337 : Int) * 87367667310657558773809 * 83964202204363155273216913795594525151868053291 := rfl
  have hBridge23 : ((q11EdgeS002G038082P00LogY ^ 2) * q11EdgeS002G038082P00LogH3) = N3.frac (5160531326682327255706997288739648285361550729908908824286889274337) (7335756484195580178177639449169646603340145696970454583837789827055419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7335756484195580178177639449169646603340145696970454583837789827055419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (36678782420977900890888197245848233016700728484852272919188949135277095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7335756484195580178177639449169646603340145696970454583837789827055419 + (5160531326682327255706997288739648285361550729908908824286889274337 : Int) * 5) * (36678782420977900890888197245848233016700728484852272919188949135277095 : Int) = (7361559140828991814456174435613344844766953450619999127959224273427104 : Int) * 5 * 7335756484195580178177639449169646603340145696970454583837789827055419 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G038082P00LogY ^ 2) * q11EdgeS002G038082P00LogH3)) = N3.frac (7361559140828991814456174435613344844766953450619999127959224273427104) (36678782420977900890888197245848233016700728484852272919188949135277095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (36678782420977900890888197245848233016700728484852272919188949135277095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (36678782420977900890888197245848233016700728484852272919188949135277095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7361559140828991814456174435613344844766953450619999127959224273427104 : Int) * 36678782420977900890888197245848233016700728484852272919188949135277095 = (7361559140828991814456174435613344844766953450619999127959224273427104 : Int) * 36678782420977900890888197245848233016700728484852272919188949135277095 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G038082P00LogY ^ 2) * q11EdgeS002G038082P00LogH3)) = q11EdgeS002G038082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082P00LogY ^ 2) 2 3 q11EdgeS002G038082P00LogH3 q11EdgeS002G038082P00LogH2 q11EdgeS002G038082P00LogH3_exact hBridge32
theorem q11EdgeS002G038082P00LogH1_exact : hsum (q11EdgeS002G038082P00LogY ^ 2) 1 5 = q11EdgeS002G038082P00LogH1 := by
  have hBridge1 : q11EdgeS002G038082P00LogY = N3.frac (20702314503) (295580221447) := rfl
  have hInt2 : (295580221447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (295580221447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (87367667310657558773809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (20702314503 : Int) * (20702314503 : Int) * (87367667310657558773809 : Int) = (428585825781124137009 : Int) * 295580221447 * 295580221447 := rfl
  have hBridge6 : (q11EdgeS002G038082P00LogY * q11EdgeS002G038082P00LogY) = N3.frac (428585825781124137009) (87367667310657558773809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P00LogY ^ 2) = (q11EdgeS002G038082P00LogY * q11EdgeS002G038082P00LogY) := pow_two q11EdgeS002G038082P00LogY
  have hBridge8 : (q11EdgeS002G038082P00LogY ^ 2) = N3.frac (428585825781124137009) (87367667310657558773809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082P00LogH1 = N3.frac (3214004839626218393605731084853663449900279365032314018957019040739880710670808422442253880663) (9613618979747976195272453880988277617909072245353354384826717366271949768890321582360930814565) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082P00LogH2 = N3.frac (7361559140828991814456174435613344844766953450619999127959224273427104) (36678782420977900890888197245848233016700728484852272919188949135277095) := rfl
  have hInt19 : (87367667310657558773809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (36678782420977900890888197245848233016700728484852272919188949135277095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3204539659915992065090817960329425872636357415117784794942239122090649922963440527453643604855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (428585825781124137009 : Int) * (7361559140828991814456174435613344844766953450619999127959224273427104 : Int) * (3204539659915992065090817960329425872636357415117784794942239122090649922963440527453643604855 : Int) = (3155059903408776171637708174745859087973983304843074671593306216410262569122631662870091936 : Int) * 87367667310657558773809 * 36678782420977900890888197245848233016700728484852272919188949135277095 := rfl
  have hBridge23 : ((q11EdgeS002G038082P00LogY ^ 2) * q11EdgeS002G038082P00LogH2) = N3.frac (3155059903408776171637708174745859087973983304843074671593306216410262569122631662870091936) (3204539659915992065090817960329425872636357415117784794942239122090649922963440527453643604855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3204539659915992065090817960329425872636357415117784794942239122090649922963440527453643604855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9613618979747976195272453880988277617909072245353354384826717366271949768890321582360930814565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3204539659915992065090817960329425872636357415117784794942239122090649922963440527453643604855 + (3155059903408776171637708174745859087973983304843074671593306216410262569122631662870091936 : Int) * 3) * (9613618979747976195272453880988277617909072245353354384826717366271949768890321582360930814565 : Int) = (3214004839626218393605731084853663449900279365032314018957019040739880710670808422442253880663 : Int) * 3 * 3204539659915992065090817960329425872636357415117784794942239122090649922963440527453643604855 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G038082P00LogY ^ 2) * q11EdgeS002G038082P00LogH2)) = N3.frac (3214004839626218393605731084853663449900279365032314018957019040739880710670808422442253880663) (9613618979747976195272453880988277617909072245353354384826717366271949768890321582360930814565) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9613618979747976195272453880988277617909072245353354384826717366271949768890321582360930814565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9613618979747976195272453880988277617909072245353354384826717366271949768890321582360930814565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3214004839626218393605731084853663449900279365032314018957019040739880710670808422442253880663 : Int) * 9613618979747976195272453880988277617909072245353354384826717366271949768890321582360930814565 = (3214004839626218393605731084853663449900279365032314018957019040739880710670808422442253880663 : Int) * 9613618979747976195272453880988277617909072245353354384826717366271949768890321582360930814565 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G038082P00LogY ^ 2) * q11EdgeS002G038082P00LogH2)) = q11EdgeS002G038082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082P00LogY ^ 2) 1 4 q11EdgeS002G038082P00LogH2 q11EdgeS002G038082P00LogH1 q11EdgeS002G038082P00LogH2_exact hBridge32
theorem q11EdgeS002G038082P00LogH0_exact : hsum (q11EdgeS002G038082P00LogY ^ 2) 0 6 = q11EdgeS002G038082P00LogH0 := by
  have hBridge1 : q11EdgeS002G038082P00LogY = N3.frac (20702314503) (295580221447) := rfl
  have hInt2 : (295580221447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (295580221447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (87367667310657558773809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (20702314503 : Int) * (20702314503 : Int) * (87367667310657558773809 : Int) = (428585825781124137009 : Int) * 295580221447 * 295580221447 := rfl
  have hBridge6 : (q11EdgeS002G038082P00LogY * q11EdgeS002G038082P00LogY) = N3.frac (428585825781124137009) (87367667310657558773809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P00LogY ^ 2) = (q11EdgeS002G038082P00LogY * q11EdgeS002G038082P00LogY) := pow_two q11EdgeS002G038082P00LogY
  have hBridge8 : (q11EdgeS002G038082P00LogY ^ 2) = N3.frac (428585825781124137009) (87367667310657558773809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082P00LogH0 = N3.frac (280432313864100021213700940194293480059818992474356686710591445795877038842998316058135810427973047437496004035161684) (279973154891348110460851118104104949616018758936773909416727233654352937393249797703428576181049054879947748319242695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082P00LogH1 = N3.frac (3214004839626218393605731084853663449900279365032314018957019040739880710670808422442253880663) (9613618979747976195272453880988277617909072245353354384826717366271949768890321582360930814565) := rfl
  have hInt19 : (87367667310657558773809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9613618979747976195272453880988277617909072245353354384826717366271949768890321582360930814565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (279973154891348110460851118104104949616018758936773909416727233654352937393249797703428576181049054879947748319242695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (428585825781124137009 : Int) * (3214004839626218393605731084853663449900279365032314018957019040739880710670808422442253880663 : Int) * (279973154891348110460851118104104949616018758936773909416727233654352937393249797703428576181049054879947748319242695 : Int) = (459158972751910752849822090188530443800233537582777293864212141524101449748518354707234246923992557548255715918989 : Int) * 87367667310657558773809 * 9613618979747976195272453880988277617909072245353354384826717366271949768890321582360930814565 := rfl
  have hBridge23 : ((q11EdgeS002G038082P00LogY ^ 2) * q11EdgeS002G038082P00LogH1) = N3.frac (459158972751910752849822090188530443800233537582777293864212141524101449748518354707234246923992557548255715918989) (279973154891348110460851118104104949616018758936773909416727233654352937393249797703428576181049054879947748319242695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (279973154891348110460851118104104949616018758936773909416727233654352937393249797703428576181049054879947748319242695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (279973154891348110460851118104104949616018758936773909416727233654352937393249797703428576181049054879947748319242695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 279973154891348110460851118104104949616018758936773909416727233654352937393249797703428576181049054879947748319242695 + (459158972751910752849822090188530443800233537582777293864212141524101449748518354707234246923992557548255715918989 : Int) * 1) * (279973154891348110460851118104104949616018758936773909416727233654352937393249797703428576181049054879947748319242695 : Int) = (280432313864100021213700940194293480059818992474356686710591445795877038842998316058135810427973047437496004035161684 : Int) * 1 * 279973154891348110460851118104104949616018758936773909416727233654352937393249797703428576181049054879947748319242695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G038082P00LogY ^ 2) * q11EdgeS002G038082P00LogH1)) = N3.frac (280432313864100021213700940194293480059818992474356686710591445795877038842998316058135810427973047437496004035161684) (279973154891348110460851118104104949616018758936773909416727233654352937393249797703428576181049054879947748319242695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (279973154891348110460851118104104949616018758936773909416727233654352937393249797703428576181049054879947748319242695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (279973154891348110460851118104104949616018758936773909416727233654352937393249797703428576181049054879947748319242695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (280432313864100021213700940194293480059818992474356686710591445795877038842998316058135810427973047437496004035161684 : Int) * 279973154891348110460851118104104949616018758936773909416727233654352937393249797703428576181049054879947748319242695 = (280432313864100021213700940194293480059818992474356686710591445795877038842998316058135810427973047437496004035161684 : Int) * 279973154891348110460851118104104949616018758936773909416727233654352937393249797703428576181049054879947748319242695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G038082P00LogY ^ 2) * q11EdgeS002G038082P00LogH1)) = q11EdgeS002G038082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082P00LogY ^ 2) 0 5 q11EdgeS002G038082P00LogH1 q11EdgeS002G038082P00LogH0 q11EdgeS002G038082P00LogH1_exact hBridge32
theorem q11EdgeS002G038082P00LogP0_exact : (q11EdgeS002G038082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G038082P00LogP0 := by
  have hBridge1 : q11EdgeS002G038082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G038082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G038082P00LogP1_exact : (q11EdgeS002G038082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G038082P00LogP1 := by
  have hBridge1 : q11EdgeS002G038082P00LogP1 = N3.frac (428585825781124137009) (87367667310657558773809) := rfl
  have hBridge2 : q11EdgeS002G038082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G038082P00LogY = N3.frac (20702314503) (295580221447) := rfl
  have hInt4 : (295580221447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (295580221447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (87367667310657558773809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (20702314503 : Int) * (20702314503 : Int) * (87367667310657558773809 : Int) = (428585825781124137009 : Int) * 295580221447 * 295580221447 := rfl
  have hBridge8 : (q11EdgeS002G038082P00LogY * q11EdgeS002G038082P00LogY) = N3.frac (428585825781124137009) (87367667310657558773809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P00LogY ^ 2) = (q11EdgeS002G038082P00LogY * q11EdgeS002G038082P00LogY) := pow_two q11EdgeS002G038082P00LogY
  have hBridge10 : (q11EdgeS002G038082P00LogY ^ 2) = N3.frac (428585825781124137009) (87367667310657558773809) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (87367667310657558773809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (87367667310657558773809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (428585825781124137009 : Int) * (87367667310657558773809 : Int) = (428585825781124137009 : Int) * 1 * 87367667310657558773809 := rfl
  have hBridge15 : (q11EdgeS002G038082P00LogP0 * (q11EdgeS002G038082P00LogY ^ 2)) = N3.frac (428585825781124137009) (87367667310657558773809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (87367667310657558773809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (87367667310657558773809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (428585825781124137009 : Int) * 87367667310657558773809 = (428585825781124137009 : Int) * 87367667310657558773809 := rfl
  have hBridge19 : (q11EdgeS002G038082P00LogP0 * (q11EdgeS002G038082P00LogY ^ 2)) = q11EdgeS002G038082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P00LogY ^ 2) 0 q11EdgeS002G038082P00LogP0 q11EdgeS002G038082P00LogP1 q11EdgeS002G038082P00LogP0_exact hBridge19
theorem q11EdgeS002G038082P00LogP2_exact : (q11EdgeS002G038082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G038082P00LogP2 := by
  have hBridge1 : q11EdgeS002G038082P00LogP2 = N3.frac (183685810060488090984985512268055003466081) (7633109291305741388474264890508593195624368481) := rfl
  have hBridge2 : q11EdgeS002G038082P00LogP1 = N3.frac (428585825781124137009) (87367667310657558773809) := rfl
  have hBridge3 : q11EdgeS002G038082P00LogY = N3.frac (20702314503) (295580221447) := rfl
  have hInt4 : (295580221447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (295580221447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (87367667310657558773809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (20702314503 : Int) * (20702314503 : Int) * (87367667310657558773809 : Int) = (428585825781124137009 : Int) * 295580221447 * 295580221447 := rfl
  have hBridge8 : (q11EdgeS002G038082P00LogY * q11EdgeS002G038082P00LogY) = N3.frac (428585825781124137009) (87367667310657558773809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P00LogY ^ 2) = (q11EdgeS002G038082P00LogY * q11EdgeS002G038082P00LogY) := pow_two q11EdgeS002G038082P00LogY
  have hBridge10 : (q11EdgeS002G038082P00LogY ^ 2) = N3.frac (428585825781124137009) (87367667310657558773809) := hBridge9.trans hBridge8
  have hInt11 : (87367667310657558773809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (87367667310657558773809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7633109291305741388474264890508593195624368481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (428585825781124137009 : Int) * (428585825781124137009 : Int) * (7633109291305741388474264890508593195624368481 : Int) = (183685810060488090984985512268055003466081 : Int) * 87367667310657558773809 * 87367667310657558773809 := rfl
  have hBridge15 : (q11EdgeS002G038082P00LogP1 * (q11EdgeS002G038082P00LogY ^ 2)) = N3.frac (183685810060488090984985512268055003466081) (7633109291305741388474264890508593195624368481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7633109291305741388474264890508593195624368481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7633109291305741388474264890508593195624368481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (183685810060488090984985512268055003466081 : Int) * 7633109291305741388474264890508593195624368481 = (183685810060488090984985512268055003466081 : Int) * 7633109291305741388474264890508593195624368481 := rfl
  have hBridge19 : (q11EdgeS002G038082P00LogP1 * (q11EdgeS002G038082P00LogY ^ 2)) = q11EdgeS002G038082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P00LogY ^ 2) 1 q11EdgeS002G038082P00LogP1 q11EdgeS002G038082P00LogP2 q11EdgeS002G038082P00LogP1_exact hBridge19
theorem q11EdgeS002G038082P00LogP3_exact : (q11EdgeS002G038082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G038082P00LogP3 := by
  have hBridge1 : q11EdgeS002G038082P00LogP3 = N3.frac (78725134589049008241772928548420655852640431763212024928291729) (666886953108689107107058131742695145758195063360950416712526347914129) := rfl
  have hBridge2 : q11EdgeS002G038082P00LogP2 = N3.frac (183685810060488090984985512268055003466081) (7633109291305741388474264890508593195624368481) := rfl
  have hBridge3 : q11EdgeS002G038082P00LogY = N3.frac (20702314503) (295580221447) := rfl
  have hInt4 : (295580221447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (295580221447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (87367667310657558773809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (20702314503 : Int) * (20702314503 : Int) * (87367667310657558773809 : Int) = (428585825781124137009 : Int) * 295580221447 * 295580221447 := rfl
  have hBridge8 : (q11EdgeS002G038082P00LogY * q11EdgeS002G038082P00LogY) = N3.frac (428585825781124137009) (87367667310657558773809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P00LogY ^ 2) = (q11EdgeS002G038082P00LogY * q11EdgeS002G038082P00LogY) := pow_two q11EdgeS002G038082P00LogY
  have hBridge10 : (q11EdgeS002G038082P00LogY ^ 2) = N3.frac (428585825781124137009) (87367667310657558773809) := hBridge9.trans hBridge8
  have hInt11 : (7633109291305741388474264890508593195624368481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (87367667310657558773809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (666886953108689107107058131742695145758195063360950416712526347914129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (183685810060488090984985512268055003466081 : Int) * (428585825781124137009 : Int) * (666886953108689107107058131742695145758195063360950416712526347914129 : Int) = (78725134589049008241772928548420655852640431763212024928291729 : Int) * 7633109291305741388474264890508593195624368481 * 87367667310657558773809 := rfl
  have hBridge15 : (q11EdgeS002G038082P00LogP2 * (q11EdgeS002G038082P00LogY ^ 2)) = N3.frac (78725134589049008241772928548420655852640431763212024928291729) (666886953108689107107058131742695145758195063360950416712526347914129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (666886953108689107107058131742695145758195063360950416712526347914129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (666886953108689107107058131742695145758195063360950416712526347914129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (78725134589049008241772928548420655852640431763212024928291729 : Int) * 666886953108689107107058131742695145758195063360950416712526347914129 = (78725134589049008241772928548420655852640431763212024928291729 : Int) * 666886953108689107107058131742695145758195063360950416712526347914129 := rfl
  have hBridge19 : (q11EdgeS002G038082P00LogP2 * (q11EdgeS002G038082P00LogY ^ 2)) = q11EdgeS002G038082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P00LogY ^ 2) 2 q11EdgeS002G038082P00LogP2 q11EdgeS002G038082P00LogP3 q11EdgeS002G038082P00LogP2_exact hBridge19
theorem q11EdgeS002G038082P00LogP4_exact : (q11EdgeS002G038082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G038082P00LogP4 := by
  have hBridge1 : q11EdgeS002G038082P00LogP4 = N3.frac (33740476817577707979520332469453126472168681748395972688832621720144696923717498561) (58264357453018037547105781096898652229751953002141541726222529492557271326608009590066247361) := rfl
  have hBridge2 : q11EdgeS002G038082P00LogP3 = N3.frac (78725134589049008241772928548420655852640431763212024928291729) (666886953108689107107058131742695145758195063360950416712526347914129) := rfl
  have hBridge3 : q11EdgeS002G038082P00LogY = N3.frac (20702314503) (295580221447) := rfl
  have hInt4 : (295580221447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (295580221447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (87367667310657558773809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (20702314503 : Int) * (20702314503 : Int) * (87367667310657558773809 : Int) = (428585825781124137009 : Int) * 295580221447 * 295580221447 := rfl
  have hBridge8 : (q11EdgeS002G038082P00LogY * q11EdgeS002G038082P00LogY) = N3.frac (428585825781124137009) (87367667310657558773809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P00LogY ^ 2) = (q11EdgeS002G038082P00LogY * q11EdgeS002G038082P00LogY) := pow_two q11EdgeS002G038082P00LogY
  have hBridge10 : (q11EdgeS002G038082P00LogY ^ 2) = N3.frac (428585825781124137009) (87367667310657558773809) := hBridge9.trans hBridge8
  have hInt11 : (666886953108689107107058131742695145758195063360950416712526347914129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (87367667310657558773809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58264357453018037547105781096898652229751953002141541726222529492557271326608009590066247361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (78725134589049008241772928548420655852640431763212024928291729 : Int) * (428585825781124137009 : Int) * (58264357453018037547105781096898652229751953002141541726222529492557271326608009590066247361 : Int) = (33740476817577707979520332469453126472168681748395972688832621720144696923717498561 : Int) * 666886953108689107107058131742695145758195063360950416712526347914129 * 87367667310657558773809 := rfl
  have hBridge15 : (q11EdgeS002G038082P00LogP3 * (q11EdgeS002G038082P00LogY ^ 2)) = N3.frac (33740476817577707979520332469453126472168681748395972688832621720144696923717498561) (58264357453018037547105781096898652229751953002141541726222529492557271326608009590066247361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (58264357453018037547105781096898652229751953002141541726222529492557271326608009590066247361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (58264357453018037547105781096898652229751953002141541726222529492557271326608009590066247361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33740476817577707979520332469453126472168681748395972688832621720144696923717498561 : Int) * 58264357453018037547105781096898652229751953002141541726222529492557271326608009590066247361 = (33740476817577707979520332469453126472168681748395972688832621720144696923717498561 : Int) * 58264357453018037547105781096898652229751953002141541726222529492557271326608009590066247361 := rfl
  have hBridge19 : (q11EdgeS002G038082P00LogP3 * (q11EdgeS002G038082P00LogY ^ 2)) = q11EdgeS002G038082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P00LogY ^ 2) 3 q11EdgeS002G038082P00LogP3 q11EdgeS002G038082P00LogP4 q11EdgeS002G038082P00LogP3_exact hBridge19
theorem q11EdgeS002G038082P00LogP5_exact : (q11EdgeS002G038082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G038082P00LogP5 := by
  have hBridge1 : q11EdgeS002G038082P00LogP5 = N3.frac (14460690119110417312414362662993888253874089276048424568913770903416648983221401682849185992573324344049) (5090420998024511099288202147347362720291250162486798353031404248260962498059087230971428657837255543271777242168049) := rfl
  have hBridge2 : q11EdgeS002G038082P00LogP4 = N3.frac (33740476817577707979520332469453126472168681748395972688832621720144696923717498561) (58264357453018037547105781096898652229751953002141541726222529492557271326608009590066247361) := rfl
  have hBridge3 : q11EdgeS002G038082P00LogY = N3.frac (20702314503) (295580221447) := rfl
  have hInt4 : (295580221447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (295580221447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (87367667310657558773809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (20702314503 : Int) * (20702314503 : Int) * (87367667310657558773809 : Int) = (428585825781124137009 : Int) * 295580221447 * 295580221447 := rfl
  have hBridge8 : (q11EdgeS002G038082P00LogY * q11EdgeS002G038082P00LogY) = N3.frac (428585825781124137009) (87367667310657558773809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P00LogY ^ 2) = (q11EdgeS002G038082P00LogY * q11EdgeS002G038082P00LogY) := pow_two q11EdgeS002G038082P00LogY
  have hBridge10 : (q11EdgeS002G038082P00LogY ^ 2) = N3.frac (428585825781124137009) (87367667310657558773809) := hBridge9.trans hBridge8
  have hInt11 : (58264357453018037547105781096898652229751953002141541726222529492557271326608009590066247361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (87367667310657558773809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5090420998024511099288202147347362720291250162486798353031404248260962498059087230971428657837255543271777242168049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33740476817577707979520332469453126472168681748395972688832621720144696923717498561 : Int) * (428585825781124137009 : Int) * (5090420998024511099288202147347362720291250162486798353031404248260962498059087230971428657837255543271777242168049 : Int) = (14460690119110417312414362662993888253874089276048424568913770903416648983221401682849185992573324344049 : Int) * 58264357453018037547105781096898652229751953002141541726222529492557271326608009590066247361 * 87367667310657558773809 := rfl
  have hBridge15 : (q11EdgeS002G038082P00LogP4 * (q11EdgeS002G038082P00LogY ^ 2)) = N3.frac (14460690119110417312414362662993888253874089276048424568913770903416648983221401682849185992573324344049) (5090420998024511099288202147347362720291250162486798353031404248260962498059087230971428657837255543271777242168049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5090420998024511099288202147347362720291250162486798353031404248260962498059087230971428657837255543271777242168049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5090420998024511099288202147347362720291250162486798353031404248260962498059087230971428657837255543271777242168049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14460690119110417312414362662993888253874089276048424568913770903416648983221401682849185992573324344049 : Int) * 5090420998024511099288202147347362720291250162486798353031404248260962498059087230971428657837255543271777242168049 = (14460690119110417312414362662993888253874089276048424568913770903416648983221401682849185992573324344049 : Int) * 5090420998024511099288202147347362720291250162486798353031404248260962498059087230971428657837255543271777242168049 := rfl
  have hBridge19 : (q11EdgeS002G038082P00LogP4 * (q11EdgeS002G038082P00LogY ^ 2)) = q11EdgeS002G038082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P00LogY ^ 2) 4 q11EdgeS002G038082P00LogP4 q11EdgeS002G038082P00LogP5 q11EdgeS002G038082P00LogP4_exact hBridge19
theorem q11EdgeS002G038082P00LogP6_exact : (q11EdgeS002G038082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G038082P00LogP6 := by
  have hBridge1 : q11EdgeS002G038082P00LogP6 = N3.frac (6197646816063880559780090505709954744592288061047646670517325071588621968676619824481801439500392811733793566824526129809441) (444738208226590903937646606547246646009012383072474713874900147479353988466368725838646774035352508224182331379078986127174403949157828641) := rfl
  have hBridge2 : q11EdgeS002G038082P00LogP5 = N3.frac (14460690119110417312414362662993888253874089276048424568913770903416648983221401682849185992573324344049) (5090420998024511099288202147347362720291250162486798353031404248260962498059087230971428657837255543271777242168049) := rfl
  have hBridge3 : q11EdgeS002G038082P00LogY = N3.frac (20702314503) (295580221447) := rfl
  have hInt4 : (295580221447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (295580221447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (87367667310657558773809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (20702314503 : Int) * (20702314503 : Int) * (87367667310657558773809 : Int) = (428585825781124137009 : Int) * 295580221447 * 295580221447 := rfl
  have hBridge8 : (q11EdgeS002G038082P00LogY * q11EdgeS002G038082P00LogY) = N3.frac (428585825781124137009) (87367667310657558773809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P00LogY ^ 2) = (q11EdgeS002G038082P00LogY * q11EdgeS002G038082P00LogY) := pow_two q11EdgeS002G038082P00LogY
  have hBridge10 : (q11EdgeS002G038082P00LogY ^ 2) = N3.frac (428585825781124137009) (87367667310657558773809) := hBridge9.trans hBridge8
  have hInt11 : (5090420998024511099288202147347362720291250162486798353031404248260962498059087230971428657837255543271777242168049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (87367667310657558773809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (444738208226590903937646606547246646009012383072474713874900147479353988466368725838646774035352508224182331379078986127174403949157828641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14460690119110417312414362662993888253874089276048424568913770903416648983221401682849185992573324344049 : Int) * (428585825781124137009 : Int) * (444738208226590903937646606547246646009012383072474713874900147479353988466368725838646774035352508224182331379078986127174403949157828641 : Int) = (6197646816063880559780090505709954744592288061047646670517325071588621968676619824481801439500392811733793566824526129809441 : Int) * 5090420998024511099288202147347362720291250162486798353031404248260962498059087230971428657837255543271777242168049 * 87367667310657558773809 := rfl
  have hBridge15 : (q11EdgeS002G038082P00LogP5 * (q11EdgeS002G038082P00LogY ^ 2)) = N3.frac (6197646816063880559780090505709954744592288061047646670517325071588621968676619824481801439500392811733793566824526129809441) (444738208226590903937646606547246646009012383072474713874900147479353988466368725838646774035352508224182331379078986127174403949157828641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (444738208226590903937646606547246646009012383072474713874900147479353988466368725838646774035352508224182331379078986127174403949157828641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (444738208226590903937646606547246646009012383072474713874900147479353988466368725838646774035352508224182331379078986127174403949157828641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6197646816063880559780090505709954744592288061047646670517325071588621968676619824481801439500392811733793566824526129809441 : Int) * 444738208226590903937646606547246646009012383072474713874900147479353988466368725838646774035352508224182331379078986127174403949157828641 = (6197646816063880559780090505709954744592288061047646670517325071588621968676619824481801439500392811733793566824526129809441 : Int) * 444738208226590903937646606547246646009012383072474713874900147479353988466368725838646774035352508224182331379078986127174403949157828641 := rfl
  have hBridge19 : (q11EdgeS002G038082P00LogP5 * (q11EdgeS002G038082P00LogY ^ 2)) = q11EdgeS002G038082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P00LogY ^ 2) 5 q11EdgeS002G038082P00LogP5 q11EdgeS002G038082P00LogP6 q11EdgeS002G038082P00LogP5_exact hBridge19
def q11EdgeS002G038082P00LogPositive : QI := ⟨((419629506647 : Rat) / 274877906944), ((839259013295 : Rat) / 549755813888)⟩
theorem q11EdgeS002G038082P00LogPositive_exact : logPos q11EdgeS002G038082P00LogArgument q11EdgeS002G038082P00LogK = q11EdgeS002G038082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G038082P00LogArgument q11EdgeS002G038082P00LogK q11EdgeS002G038082P00LogDown q11EdgeS002G038082P00LogUp q11EdgeS002G038082P00LogY q11EdgeS002G038082P00LogH0 q11EdgeS002G038082P00LogP6 q11EdgeS002G038082P00LogPositive
    q11EdgeS002G038082P00LogDown_exact q11EdgeS002G038082P00LogUp_exact q11EdgeS002G038082P00LogY_exact q11EdgeS002G038082P00LogH0_exact q11EdgeS002G038082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082P00LogDown = N3.frac (158141267975) (137438953472) := rfl
  have hBridge5 : q11EdgeS002G038082P00LogUp = N3.frac (1265130143801) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G038082P00LogY = N3.frac (20702314503) (295580221447) := rfl
  have hBridge7 : q11EdgeS002G038082P00LogH0 = N3.frac (280432313864100021213700940194293480059818992474356686710591445795877038842998316058135810427973047437496004035161684) (279973154891348110460851118104104949616018758936773909416727233654352937393249797703428576181049054879947748319242695) := rfl
  have hBridge8 : q11EdgeS002G038082P00LogP6 = N3.frac (6197646816063880559780090505709954744592288061047646670517325071588621968676619824481801439500392811733793566824526129809441) (444738208226590903937646606547246646009012383072474713874900147479353988466368725838646774035352508224182331379078986127174403949157828641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (158141267975 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 158141267974 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G038082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (295580221447 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 295580221446 rfl
  have hInt15 : (0 : Int) * 295580221447 ≤ (20702314503 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20702314503 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G038082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (295580221447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (279973154891348110460851118104104949616018758936773909416727233654352937393249797703428576181049054879947748319242695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (82754527121999905714383390713308891807231602385037742417168154329549352290191702128167370578742389206185011447990777839437079665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20702314503 : Int) * (280432313864100021213700940194293480059818992474356686710591445795877038842998316058135810427973047437496004035161684 : Int) * (82754527121999905714383390713308891807231602385037742417168154329549352290191702128167370578742389206185011447990777839437079665 : Int) = (5805597958418605840215008636489057550080732035456722290883704652007723598844098378534922779366685056858380510341674252623103052 : Int) * 295580221447 * 279973154891348110460851118104104949616018758936773909416727233654352937393249797703428576181049054879947748319242695 := rfl
  have hBridge21 : (q11EdgeS002G038082P00LogY * q11EdgeS002G038082P00LogH0) = N3.frac (5805597958418605840215008636489057550080732035456722290883704652007723598844098378534922779366685056858380510341674252623103052) (82754527121999905714383390713308891807231602385037742417168154329549352290191702128167370578742389206185011447990777839437079665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (82754527121999905714383390713308891807231602385037742417168154329549352290191702128167370578742389206185011447990777839437079665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (82754527121999905714383390713308891807231602385037742417168154329549352290191702128167370578742389206185011447990777839437079665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (5805597958418605840215008636489057550080732035456722290883704652007723598844098378534922779366685056858380510341674252623103052 : Int) * (82754527121999905714383390713308891807231602385037742417168154329549352290191702128167370578742389206185011447990777839437079665 : Int) = (11611195916837211680430017272978115100161464070913444581767409304015447197688196757069845558733370113716761020683348505246206104 : Int) * 1 * 82754527121999905714383390713308891807231602385037742417168154329549352290191702128167370578742389206185011447990777839437079665 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G038082P00LogY * q11EdgeS002G038082P00LogH0)) = N3.frac (11611195916837211680430017272978115100161464070913444581767409304015447197688196757069845558733370113716761020683348505246206104) (82754527121999905714383390713308891807231602385037742417168154329549352290191702128167370578742389206185011447990777839437079665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (295580221447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (444738208226590903937646606547246646009012383072474713874900147479353988466368725838646774035352508224182331379078986127174403949157828641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (131455818073557736539765488243263243695471898946327270177450949046960410771391951895342444260181664187610702229532903622374451223682302318860459063527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20702314503 : Int) * (6197646816063880559780090505709954744592288061047646670517325071588621968676619824481801439500392811733793566824526129809441 : Int) * (131455818073557736539765488243263243695471898946327270177450949046960410771391951895342444260181664187610702229532903622374451223682302318860459063527 : Int) = (128305633564671047887195126167011800420446585948180445041070481342314641831918398309386912400535259180553463133679486953256451040622823 : Int) * 295580221447 * 444738208226590903937646606547246646009012383072474713874900147479353988466368725838646774035352508224182331379078986127174403949157828641 := rfl
  have hBridge31 : (q11EdgeS002G038082P00LogY * q11EdgeS002G038082P00LogP6) = N3.frac (128305633564671047887195126167011800420446585948180445041070481342314641831918398309386912400535259180553463133679486953256451040622823) (131455818073557736539765488243263243695471898946327270177450949046960410771391951895342444260181664187610702229532903622374451223682302318860459063527) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (295580221447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (295580221447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (87367667310657558773809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (20702314503 : Int) * (20702314503 : Int) * (87367667310657558773809 : Int) = (428585825781124137009 : Int) * 295580221447 * 295580221447 := rfl
  have hBridge36 : (q11EdgeS002G038082P00LogY * q11EdgeS002G038082P00LogY) = N3.frac (428585825781124137009) (87367667310657558773809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G038082P00LogY ^ 2) = (q11EdgeS002G038082P00LogY * q11EdgeS002G038082P00LogY) := pow_two q11EdgeS002G038082P00LogY
  have hBridge38 : (q11EdgeS002G038082P00LogY ^ 2) = N3.frac (428585825781124137009) (87367667310657558773809) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (87367667310657558773809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (87367667310657558773809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 87367667310657558773809 - (428585825781124137009 : Int) * 1) * (87367667310657558773809 : Int) = (86939081484876434636800 : Int) * 1 * 87367667310657558773809 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G038082P00LogY ^ 2)) = N3.frac (86939081484876434636800) (87367667310657558773809) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (131455818073557736539765488243263243695471898946327270177450949046960410771391951895342444260181664187610702229532903622374451223682302318860459063527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (87367667310657558773809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (130810955940035759015724010412636190539389448576908482826752688314841113694195333443336884636225144907711852340746001154279734130034380881684489830400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (86939081484876434636800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (128305633564671047887195126167011800420446585948180445041070481342314641831918398309386912400535259180553463133679486953256451040622823 : Int) * 87367667310657558773809 * (130810955940035759015724010412636190539389448576908482826752688314841113694195333443336884636225144907711852340746001154279734130034380881684489830400 : Int) = (128305633564671047887195126167011800420446585948180445041070481342314641831918398309386912400535259180553463133679486953256451040622823 : Int) * 131455818073557736539765488243263243695471898946327270177450949046960410771391951895342444260181664187610702229532903622374451223682302318860459063527 * (86939081484876434636800 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G038082P00LogY * q11EdgeS002G038082P00LogP6) / ((1 : Rat) - (q11EdgeS002G038082P00LogY ^ 2))) = N3.frac (128305633564671047887195126167011800420446585948180445041070481342314641831918398309386912400535259180553463133679486953256451040622823) (130810955940035759015724010412636190539389448576908482826752688314841113694195333443336884636225144907711852340746001154279734130034380881684489830400) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (130810955940035759015724010412636190539389448576908482826752688314841113694195333443336884636225144907711852340746001154279734130034380881684489830400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (65405477970017879507862005206318095269694724288454241413376344157420556847097666721668442318112572453855926170373000577139867065017190440842244915200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (128305633564671047887195126167011800420446585948180445041070481342314641831918398309386912400535259180553463133679486953256451040622823 : Int) * (65405477970017879507862005206318095269694724288454241413376344157420556847097666721668442318112572453855926170373000577139867065017190440842244915200 : Int) = (128305633564671047887195126167011800420446585948180445041070481342314641831918398309386912400535259180553463133679486953256451040622823 : Int) * 1 * 130810955940035759015724010412636190539389448576908482826752688314841113694195333443336884636225144907711852340746001154279734130034380881684489830400 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G038082P00LogY * q11EdgeS002G038082P00LogP6) / ((1 : Rat) - (q11EdgeS002G038082P00LogY ^ 2)))) = N3.frac (128305633564671047887195126167011800420446585948180445041070481342314641831918398309386912400535259180553463133679486953256451040622823) (65405477970017879507862005206318095269694724288454241413376344157420556847097666721668442318112572453855926170373000577139867065017190440842244915200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS002G038082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G038082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G038082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G038082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1265130143801 : Int) * 137438953472 - (158141267975 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge70 : (q11EdgeS002G038082P00LogUp - q11EdgeS002G038082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1265130143800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (158141267975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 137438953472 * (1265130143800 : Int) = (1 : Int) * 1099511627776 * (158141267975 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G038082P00LogUp - q11EdgeS002G038082P00LogDown) / q11EdgeS002G038082P00LogDown) = N3.frac (1) (1265130143800) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (82754527121999905714383390713308891807231602385037742417168154329549352290191702128167370578742389206185011447990777839437079665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (65405477970017879507862005206318095269694724288454241413376344157420556847097666721668442318112572453855926170373000577139867065017190440842244915200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (719460257670196674586482057269499047966641967172996655547139785731626125318074333938352865499238296992415187874103006348538537715189094849264694067200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((11611195916837211680430017272978115100161464070913444581767409304015447197688196757069845558733370113716761020683348505246206104 : Int) * 65405477970017879507862005206318095269694724288454241413376344157420556847097666721668442318112572453855926170373000577139867065017190440842244915200 - (128305633564671047887195126167011800420446585948180445041070481342314641831918398309386912400535259180553463133679486953256451040622823 : Int) * 82754527121999905714383390713308891807231602385037742417168154329549352290191702128167370578742389206185011447990777839437079665) * (719460257670196674586482057269499047966641967172996655547139785731626125318074333938352865499238296992415187874103006348538537715189094849264694067200 : Int) = (100946670795076077450475659066356662843425027588199467206528807261468242183700765892361377761063138751048834789889010832185981704895260166772271451667 : Int) * 82754527121999905714383390713308891807231602385037742417168154329549352290191702128167370578742389206185011447990777839437079665 * 65405477970017879507862005206318095269694724288454241413376344157420556847097666721668442318112572453855926170373000577139867065017190440842244915200 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G038082P00LogY * q11EdgeS002G038082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G038082P00LogY * q11EdgeS002G038082P00LogP6) / ((1 : Rat) - (q11EdgeS002G038082P00LogY ^ 2))))) = N3.frac (100946670795076077450475659066356662843425027588199467206528807261468242183700765892361377761063138751048834789889010832185981704895260166772271451667) (719460257670196674586482057269499047966641967172996655547139785731626125318074333938352865499238296992415187874103006348538537715189094849264694067200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G038082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (719460257670196674586482057269499047966641967172996655547139785731626125318074333938352865499238296992415187874103006348538537715189094849264694067200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (13722615388301785938005105157270413359959449141941006766264720644600412851678358725325639066681638660286239392740306975336809877685338875756544000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((100946670795076077450475659066356662843425027588199467206528807261468242183700765892361377761063138751048834789889010832185981704895260166772271451667 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 719460257670196674586482057269499047966641967172996655547139785731626125318074333938352865499238296992415187874103006348538537715189094849264694067200) * (13722615388301785938005105157270413359959449141941006766264720644600412851678358725325639066681638660286239392740306975336809877685338875756544000000000000000000000 : Int) = (20948989277899422849830946279171075920706309737395599309857821359018873726701609917057732464064219152798426004268007742782568730248143050826521508335555671325384071 : Int) * 719460257670196674586482057269499047966641967172996655547139785731626125318074333938352865499238296992415187874103006348538537715189094849264694067200 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G038082P00LogY * q11EdgeS002G038082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G038082P00LogY * q11EdgeS002G038082P00LogP6) / ((1 : Rat) - (q11EdgeS002G038082P00LogY ^ 2))))) + ((q11EdgeS002G038082P00LogK : Rat) * L2.lo)) = N3.frac (20948989277899422849830946279171075920706309737395599309857821359018873726701609917057732464064219152798426004268007742782568730248143050826521508335555671325384071) (13722615388301785938005105157270413359959449141941006766264720644600412851678358725325639066681638660286239392740306975336809877685338875756544000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (82754527121999905714383390713308891807231602385037742417168154329549352290191702128167370578742389206185011447990777839437079665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (65405477970017879507862005206318095269694724288454241413376344157420556847097666721668442318112572453855926170373000577139867065017190440842244915200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (719460257670196674586482057269499047966641967172996655547139785731626125318074333938352865499238296992415187874103006348538537715189094849264694067200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((11611195916837211680430017272978115100161464070913444581767409304015447197688196757069845558733370113716761020683348505246206104 : Int) * 65405477970017879507862005206318095269694724288454241413376344157420556847097666721668442318112572453855926170373000577139867065017190440842244915200 + (128305633564671047887195126167011800420446585948180445041070481342314641831918398309386912400535259180553463133679486953256451040622823 : Int) * 82754527121999905714383390713308891807231602385037742417168154329549352290191702128167370578742389206185011447990777839437079665) * (719460257670196674586482057269499047966641967172996655547139785731626125318074333938352865499238296992415187874103006348538537715189094849264694067200 : Int) = (100946670795078900174414081829410181136200701847808717031419667231259145734290296814481679965825945263121646565590983008374922653608231808695165153773 : Int) * 82754527121999905714383390713308891807231602385037742417168154329549352290191702128167370578742389206185011447990777839437079665 * 65405477970017879507862005206318095269694724288454241413376344157420556847097666721668442318112572453855926170373000577139867065017190440842244915200 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G038082P00LogY * q11EdgeS002G038082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G038082P00LogY * q11EdgeS002G038082P00LogP6) / ((1 : Rat) - (q11EdgeS002G038082P00LogY ^ 2))))) = N3.frac (100946670795078900174414081829410181136200701847808717031419667231259145734290296814481679965825945263121646565590983008374922653608231808695165153773) (719460257670196674586482057269499047966641967172996655547139785731626125318074333938352865499238296992415187874103006348538537715189094849264694067200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (719460257670196674586482057269499047966641967172996655547139785731626125318074333938352865499238296992415187874103006348538537715189094849264694067200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1265130143800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (719460257670196674586482057269499047966641967172996655547139785731626125318074333938352865499238296992415187874103006348538537715189094849264694067200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((100946670795078900174414081829410181136200701847808717031419667231259145734290296814481679965825945263121646565590983008374922653608231808695165153773 : Int) * 1265130143800 + (1 : Int) * 719460257670196674586482057269499047966641967172996655547139785731626125318074333938352865499238296992415187874103006348538537715189094849264694067200) * (719460257670196674586482057269499047966641967172996655547139785731626125318074333938352865499238296992415187874103006348538537715189094849264694067200 : Int) = (100946670795647584954549977184863557424071504731421616341085927556711000473135249253688649665363629194401664412710131848526132246776205882632639771117 : Int) * 719460257670196674586482057269499047966641967172996655547139785731626125318074333938352865499238296992415187874103006348538537715189094849264694067200 * 1265130143800 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G038082P00LogY * q11EdgeS002G038082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G038082P00LogY * q11EdgeS002G038082P00LogP6) / ((1 : Rat) - (q11EdgeS002G038082P00LogY ^ 2))))) + ((q11EdgeS002G038082P00LogUp - q11EdgeS002G038082P00LogDown) / q11EdgeS002G038082P00LogDown)) = N3.frac (100946670795647584954549977184863557424071504731421616341085927556711000473135249253688649665363629194401664412710131848526132246776205882632639771117) (719460257670196674586482057269499047966641967172996655547139785731626125318074333938352865499238296992415187874103006348538537715189094849264694067200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G038082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (719460257670196674586482057269499047966641967172996655547139785731626125318074333938352865499238296992415187874103006348538537715189094849264694067200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (13722615388301785938005105157270413359959449141941006766264720644600412851678358725325639066681638660286239392740306975336809877685338875756544000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((100946670795647584954549977184863557424071504731421616341085927556711000473135249253688649665363629194401664412710131848526132246776205882632639771117 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 719460257670196674586482057269499047966641967172996655547139785731626125318074333938352865499238296992415187874103006348538537715189094849264694067200) * (13722615388301785938005105157270413359959449141941006766264720644600412851678358725325639066681638660286239392740306975336809877685338875756544000000000000000000000 : Int) = (20948989277910323490423773859314952719904831184725333105605395292230939453945581988377131804787955708112099697997782172300791175118694193110103154203482806596428409 : Int) * 719460257670196674586482057269499047966641967172996655547139785731626125318074333938352865499238296992415187874103006348538537715189094849264694067200 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G038082P00LogY * q11EdgeS002G038082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G038082P00LogY * q11EdgeS002G038082P00LogP6) / ((1 : Rat) - (q11EdgeS002G038082P00LogY ^ 2))))) + ((q11EdgeS002G038082P00LogUp - q11EdgeS002G038082P00LogDown) / q11EdgeS002G038082P00LogDown)) + ((q11EdgeS002G038082P00LogK : Rat) * L2.hi)) = N3.frac (20948989277910323490423773859314952719904831184725333105605395292230939453945581988377131804787955708112099697997782172300791175118694193110103154203482806596428409) (13722615388301785938005105157270413359959449141941006766264720644600412851678358725325639066681638660286239392740306975336809877685338875756544000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (13722615388301785938005105157270413359959449141941006766264720644600412851678358725325639066681638660286239392740306975336809877685338875756544000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1678518026588 : Int) * 13722615388301785938005105157270413359959449141941006766264720644600412851678358725325639066681638660286239392740306975336809877685338875756544000000000000000000000 ≤ (20948989277899422849830946279171075920706309737395599309857821359018873726701609917057732464064219152798426004268007742782568730248143050826521508335555671325384071 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6730166372214931778844595914907453563505914816221097200074071942654244003588946244346759574046368849197158819760357705992547260658615414909696596441487253591556096 rfl
  have hInt114 : (20948989277899422849830946279171075920706309737395599309857821359018873726701609917057732464064219152798426004268007742782568730248143050826521508335555671325384071 : Int) * 1099511627776 < ((1678518026588 : Int)+1) * 13722615388301785938005105157270413359959449141941006766264720644600412851678358725325639066681638660286239392740306975336809877685338875756544000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6992449016086854159160509242362959796453534325719909566190648701946168848089412480978879492635269811089080572979949269344262617026723460846847403558512746408443903 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G038082P00LogY * q11EdgeS002G038082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G038082P00LogY * q11EdgeS002G038082P00LogP6) / ((1 : Rat) - (q11EdgeS002G038082P00LogY ^ 2))))) + ((q11EdgeS002G038082P00LogK : Rat) * L2.lo))) = N3.frac (1678518026588) 1099511627776 := root129_rdn_cert (1678518026588 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (13722615388301785938005105157270413359959449141941006766264720644600412851678358725325639066681638660286239392740306975336809877685338875756544000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1678518026590 : Int)-1) * 13722615388301785938005105157270413359959449141941006766264720644600412851678358725325639066681638660286239392740306975336809877685338875756544000000000000000000000 < (20948989277910323490423773859314952719904831184725333105605395292230939453945581988377131804787955708112099697997782172300791175118694193110103154203482806596428409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4992932065934140115340566523604048929509520041454212542714447263574793572185720644757946361297155452245687103902594544333845441450313786794901409267990287439888383 rfl
  have hInt118 : (20948989277910323490423773859314952719904831184725333105605395292230939453945581988377131804787955708112099697997782172300791175118694193110103154203482806596428409 : Int) * 1099511627776 ≤ (1678518026590 : Int) * 13722615388301785938005105157270413359959449141941006766264720644600412851678358725325639066681638660286239392740306975336809877685338875756544000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8729683322367645822664538633666364430449929100486794223550273381025619279492638080567692705384483208040552288837712431002964436235025088961642590732009712560111616 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G038082P00LogY * q11EdgeS002G038082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G038082P00LogY * q11EdgeS002G038082P00LogP6) / ((1 : Rat) - (q11EdgeS002G038082P00LogY ^ 2))))) + ((q11EdgeS002G038082P00LogUp - q11EdgeS002G038082P00LogDown) / q11EdgeS002G038082P00LogDown)) + ((q11EdgeS002G038082P00LogK : Rat) * L2.hi))) = N3.frac (1678518026590) 1099511627776 := root129_rup_cert (1678518026590 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G038082P00LogPositive.lo = N3.frac (419629506647) (274877906944) := rfl
  have hBridge121 : q11EdgeS002G038082P00LogPositive.hi = N3.frac (839259013295) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1678518026588 : Int) * 274877906944 = (419629506647 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G038082P00LogY * q11EdgeS002G038082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G038082P00LogY * q11EdgeS002G038082P00LogP6) / ((1 : Rat) - (q11EdgeS002G038082P00LogY ^ 2))))) + ((q11EdgeS002G038082P00LogK : Rat) * L2.lo))) = q11EdgeS002G038082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1678518026590 : Int) * 549755813888 = (839259013295 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G038082P00LogY * q11EdgeS002G038082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G038082P00LogY * q11EdgeS002G038082P00LogP6) / ((1 : Rat) - (q11EdgeS002G038082P00LogY ^ 2))))) + ((q11EdgeS002G038082P00LogUp - q11EdgeS002G038082P00LogDown) / q11EdgeS002G038082P00LogDown)) + ((q11EdgeS002G038082P00LogK : Rat) * L2.hi))) = q11EdgeS002G038082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G038082P00LogValue : QI := ⟨((419629506647 : Rat) / 274877906944), ((839259013295 : Rat) / 549755813888)⟩
theorem q11EdgeS002G038082P00LogValue_exact : logI q11EdgeS002G038082P00LogArgument = q11EdgeS002G038082P00LogValue := by
  refine q11LogI082_exact q11EdgeS002G038082P00LogArgument q11EdgeS002G038082P00LogK q11EdgeS002G038082P00LogPositive q11EdgeS002G038082P00LogValue q11EdgeS002G038082P00LogK_exact q11EdgeS002G038082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082P00LogArgument = N3.frac (7311398287473936405508795355414217014424481) (1588565309224051698690396527212512025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1588565309224051698690396527212512025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1588565309224051698690396527212512024999999 rfl
  have hInt7 : (0 : Int) * 1588565309224051698690396527212512025000000 < (7311398287473936405508795355414217014424481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7311398287473936405508795355414217014424480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G038082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G038082P00LogPositive.lo = N3.frac (419629506647) (274877906944) := rfl
  have hBridge10 : q11EdgeS002G038082P00LogPositive.hi = N3.frac (839259013295) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G038082P00LogValue.lo = N3.frac (419629506647) (274877906944) := rfl
  have hBridge12 : q11EdgeS002G038082P00LogValue.hi = N3.frac (839259013295) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (419629506647 : Int) * 274877906944 = (419629506647 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS002G038082P00LogPositive.lo = q11EdgeS002G038082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (839259013295 : Int) * 549755813888 = (839259013295 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G038082P00LogPositive.hi = q11EdgeS002G038082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G038082P00AtanMagnitude : Rat := ((2691344722997531984559 : Rat) / 260886698525000000000)
def q11EdgeS002G038082P00AtanReduced : Rat := ((260886698525000000000 : Rat) / 2691344722997531984559)
def q11EdgeS002G038082P00AtanRatio : Rat := ((260886698525000000000 : Rat) / 2691344722997531984559)
def q11EdgeS002G038082P00AtanDown : Rat := ((106581648983 : Rat) / 1099511627776)
def q11EdgeS002G038082P00AtanUp : Rat := ((13322706123 : Rat) / 137438953472)
def q11EdgeS002G038082P00AtanIndex : Nat := 0
theorem q11EdgeS002G038082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G038082P00AtanArgument = q11EdgeS002G038082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS002G038082P00AtanArgument = N3.frac (2691344722997531984559) (260886698525000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (260886698525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260886698524999999999 rfl
  have hInt5 : (0 : Int) * 260886698525000000000 ≤ (2691344722997531984559 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2691344722997531984559 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G038082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G038082P00AtanMagnitude = N3.frac (2691344722997531984559) (260886698525000000000) := rfl
  have hInt8 : (260886698525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (260886698525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2691344722997531984559 : Int) * 260886698525000000000 = (2691344722997531984559 : Int) * 260886698525000000000 := rfl
  have hBridge11 : q11EdgeS002G038082P00AtanArgument = q11EdgeS002G038082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G038082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS002G038082P00AtanMagnitude = q11EdgeS002G038082P00AtanReduced := by
  have hBridge1 : q11EdgeS002G038082P00AtanMagnitude = N3.frac (2691344722997531984559) (260886698525000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (260886698525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260886698524999999999 rfl
  have hInt5 : (1 : Int) * 260886698525000000000 < (2691344722997531984559 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2430458024472531984558 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G038082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (260886698525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2691344722997531984559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2691344722997531984559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 260886698525000000000 * (2691344722997531984559 : Int) = (260886698525000000000 : Int) * 1 * (2691344722997531984559 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G038082P00AtanMagnitude) = N3.frac (260886698525000000000) (2691344722997531984559) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G038082P00AtanReduced = N3.frac (260886698525000000000) (2691344722997531984559) := rfl
  have hInt14 : (2691344722997531984559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2691344722997531984559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (260886698525000000000 : Int) * 2691344722997531984559 = (260886698525000000000 : Int) * 2691344722997531984559 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G038082P00AtanMagnitude) = q11EdgeS002G038082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G038082P00AtanIndex_exact : atIdx q11EdgeS002G038082P00AtanReduced = q11EdgeS002G038082P00AtanIndex := by
  have hBridge1 : q11EdgeS002G038082P00AtanReduced = N3.frac (260886698525000000000) (2691344722997531984559) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2691344722997531984559 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2691344722997531984558 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (260886698525000000000 : Int) * 8 < (1 : Int) * 2691344722997531984559 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 604251134797531984558 rfl
  have hBridge13 : q11EdgeS002G038082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G038082P00AtanIndex]
theorem q11EdgeS002G038082P00AtanRatio_exact : (q11EdgeS002G038082P00AtanReduced - (q11EdgeS002G038082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS002G038082P00AtanReduced * ((q11EdgeS002G038082P00AtanIndex : Rat) / 4)) = q11EdgeS002G038082P00AtanRatio := by
  have hBridge1 : q11EdgeS002G038082P00AtanReduced = N3.frac (260886698525000000000) (2691344722997531984559) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G038082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G038082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G038082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G038082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2691344722997531984559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2691344722997531984559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((260886698525000000000 : Int) * 1 - (0 : Int) * 2691344722997531984559) * (2691344722997531984559 : Int) = (260886698525000000000 : Int) * 2691344722997531984559 * 1 := rfl
  have hBridge16 : (q11EdgeS002G038082P00AtanReduced - ((q11EdgeS002G038082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (260886698525000000000) (2691344722997531984559) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2691344722997531984559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (260886698525000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2691344722997531984559 * 1 := rfl
  have hBridge22 : (q11EdgeS002G038082P00AtanReduced * ((q11EdgeS002G038082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G038082P00AtanReduced * ((q11EdgeS002G038082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2691344722997531984559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2691344722997531984559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (260886698525000000000 : Int) * 1 * (2691344722997531984559 : Int) = (260886698525000000000 : Int) * 2691344722997531984559 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G038082P00AtanReduced - ((q11EdgeS002G038082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G038082P00AtanReduced * ((q11EdgeS002G038082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (260886698525000000000) (2691344722997531984559) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G038082P00AtanRatio = N3.frac (260886698525000000000) (2691344722997531984559) := rfl
  have hInt35 : (2691344722997531984559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2691344722997531984559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (260886698525000000000 : Int) * 2691344722997531984559 = (260886698525000000000 : Int) * 2691344722997531984559 := rfl
  have hBridge38 : ((q11EdgeS002G038082P00AtanReduced - ((q11EdgeS002G038082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G038082P00AtanReduced * ((q11EdgeS002G038082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G038082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G038082P00AtanDown_exact : rdn q11EdgeS002G038082P00AtanRatio = q11EdgeS002G038082P00AtanDown := by
  have hBridge1 : q11EdgeS002G038082P00AtanRatio = N3.frac (260886698525000000000) (2691344722997531984559) := rfl
  have hInt2 : 0 < (2691344722997531984559 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (106581648983 : Int) * 2691344722997531984559 ≤ (260886698525000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1557006676817285946503 rfl
  have hInt4 : (260886698525000000000 : Int) * 1099511627776 < ((106581648983 : Int)+1) * 2691344722997531984559 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1134338046180246038055 rfl
  have hBridge5 : (rdn q11EdgeS002G038082P00AtanRatio) = N3.frac (106581648983) 1099511627776 := root129_rdn_cert (106581648983 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G038082P00AtanDown = N3.frac (106581648983) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (106581648983 : Int) * 1099511627776 = (106581648983 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G038082P00AtanRatio) = q11EdgeS002G038082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G038082P00AtanUp_exact : rup q11EdgeS002G038082P00AtanRatio = q11EdgeS002G038082P00AtanUp := by
  have hBridge1 : q11EdgeS002G038082P00AtanRatio = N3.frac (260886698525000000000) (2691344722997531984559) := rfl
  have hInt2 : 0 < (2691344722997531984559 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((106581648984 : Int)-1) * 2691344722997531984559 < (260886698525000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1557006676817285946502 rfl
  have hInt4 : (260886698525000000000 : Int) * 1099511627776 ≤ (106581648984 : Int) * 2691344722997531984559 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1134338046180246038056 rfl
  have hBridge5 : (rup q11EdgeS002G038082P00AtanRatio) = N3.frac (106581648984) 1099511627776 := root129_rup_cert (106581648984 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G038082P00AtanUp = N3.frac (13322706123) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (106581648984 : Int) * 137438953472 = (13322706123 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G038082P00AtanRatio) = q11EdgeS002G038082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G038082P00AtanH0 : Rat := ((8919627786506574812595292652400859425691836193723242832373525008134498077848365810182735372457789322255778796510497458881493 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G038082P00AtanH1 : Rat := ((2453248666688152302354731361105519087283464111126431482455487180905883065999646410913773654443619323 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G038082P00AtanH2 : Rat := ((1216266553523844986791765201537722066862881705709856742577286210766536341813 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G038082P00AtanH3 : Rat := ((143639352899692097194682982294909596049577751589919 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G038082P00AtanH4 : Rat := ((13195947184661502097359335 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G038082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G038082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G038082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G038082P00AtanP1 : Rat := ((11359647899935424934289 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G038082P00AtanP2 : Rat := ((129041600410507309980811523625311579967935521 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G038082P00AtanP3 : Rat := ((1465867145107525631932213550529214325941230284243777232458413979569 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G038082P00AtanP4 : Rat := ((16651734636505040351756028161778093916405103487903369609234809077612785950294490813541441 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G038082P00AtanP5 : Rat := ((189157842393856458112886178940186032750706822432391999085840904159270362744796931999861277494538175598803370449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G038082P00AtanP6 : Rat := ((2148766487105687607201151183211567148484971761556353373252006824471078013370394167634606892974905607273683741501014122680287549425761 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G038082P00AtanH6_exact : hsum (-q11EdgeS002G038082P00AtanDown ^ 2) 6 0 = q11EdgeS002G038082P00AtanH6 := by
  have hBridge1 : q11EdgeS002G038082P00AtanDown = N3.frac (106581648983) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (106581648983 : Int) * (106581648983 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11359647899935424934289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G038082P00AtanDown * q11EdgeS002G038082P00AtanDown) = N3.frac (11359647899935424934289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P00AtanDown ^ 2) = (q11EdgeS002G038082P00AtanDown * q11EdgeS002G038082P00AtanDown) := pow_two q11EdgeS002G038082P00AtanDown
  have hBridge8 : (q11EdgeS002G038082P00AtanDown ^ 2) = N3.frac (11359647899935424934289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082P00AtanDown ^ 2)) = N3.frac (-11359647899935424934289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11359647899935424934289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G038082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G038082P00AtanH5_exact : hsum (-q11EdgeS002G038082P00AtanDown ^ 2) 5 1 = q11EdgeS002G038082P00AtanH5 := by
  have hBridge1 : q11EdgeS002G038082P00AtanDown = N3.frac (106581648983) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (106581648983 : Int) * (106581648983 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11359647899935424934289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G038082P00AtanDown * q11EdgeS002G038082P00AtanDown) = N3.frac (11359647899935424934289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P00AtanDown ^ 2) = (q11EdgeS002G038082P00AtanDown * q11EdgeS002G038082P00AtanDown) := pow_two q11EdgeS002G038082P00AtanDown
  have hBridge8 : (q11EdgeS002G038082P00AtanDown ^ 2) = N3.frac (11359647899935424934289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082P00AtanDown ^ 2)) = N3.frac (-11359647899935424934289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11359647899935424934289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-11359647899935424934289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G038082P00AtanDown ^ 2)) * q11EdgeS002G038082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G038082P00AtanDown ^ 2)) * q11EdgeS002G038082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G038082P00AtanDown ^ 2)) * q11EdgeS002G038082P00AtanH6)) = q11EdgeS002G038082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082P00AtanDown ^ 2) 5 0 q11EdgeS002G038082P00AtanH6 q11EdgeS002G038082P00AtanH5 q11EdgeS002G038082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a14b3fabbc109db1 : q11EdgeS002G038082P00AtanH4 = N3.frac (13195947184661502097359335) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G038082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P00AtanH4_exact : hsum (-q11EdgeS002G038082P00AtanDown ^ 2) 4 2 = q11EdgeS002G038082P00AtanH4 := by
  have hBridge1 : q11EdgeS002G038082P00AtanDown = N3.frac (106581648983) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (106581648983 : Int) * (106581648983 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11359647899935424934289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G038082P00AtanDown * q11EdgeS002G038082P00AtanDown) = N3.frac (11359647899935424934289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P00AtanDown ^ 2) = (q11EdgeS002G038082P00AtanDown * q11EdgeS002G038082P00AtanDown) := pow_two q11EdgeS002G038082P00AtanDown
  have hBridge8 : (q11EdgeS002G038082P00AtanDown ^ 2) = N3.frac (11359647899935424934289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082P00AtanDown ^ 2)) = N3.frac (-11359647899935424934289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11359647899935424934289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082P00AtanH4 = N3.frac (13195947184661502097359335) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a14b3fabbc109db1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-11359647899935424934289 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-11359647899935424934289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G038082P00AtanDown ^ 2)) * q11EdgeS002G038082P00AtanH5) = N3.frac (-11359647899935424934289) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-11359647899935424934289 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13195947184661502097359335 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G038082P00AtanDown ^ 2)) * q11EdgeS002G038082P00AtanH5)) = N3.frac (13195947184661502097359335) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13195947184661502097359335 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13195947184661502097359335 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G038082P00AtanDown ^ 2)) * q11EdgeS002G038082P00AtanH5)) = q11EdgeS002G038082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082P00AtanDown ^ 2) 4 1 q11EdgeS002G038082P00AtanH5 q11EdgeS002G038082P00AtanH4 q11EdgeS002G038082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ae69227473b33ba9 : q11EdgeS002G038082P00AtanH3 = N3.frac (143639352899692097194682982294909596049577751589919) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G038082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P00AtanH3_exact : hsum (-q11EdgeS002G038082P00AtanDown ^ 2) 3 3 = q11EdgeS002G038082P00AtanH3 := by
  have hBridge1 : q11EdgeS002G038082P00AtanDown = N3.frac (106581648983) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (106581648983 : Int) * (106581648983 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11359647899935424934289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G038082P00AtanDown * q11EdgeS002G038082P00AtanDown) = N3.frac (11359647899935424934289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P00AtanDown ^ 2) = (q11EdgeS002G038082P00AtanDown * q11EdgeS002G038082P00AtanDown) := pow_two q11EdgeS002G038082P00AtanDown
  have hBridge8 : (q11EdgeS002G038082P00AtanDown ^ 2) = N3.frac (11359647899935424934289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082P00AtanDown ^ 2)) = N3.frac (-11359647899935424934289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11359647899935424934289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082P00AtanH3 = N3.frac (143639352899692097194682982294909596049577751589919) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ae69227473b33ba9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082P00AtanH4 = N3.frac (13195947184661502097359335) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a14b3fabbc109db1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-11359647899935424934289 : Int) * (13195947184661502097359335 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-149901313723898815354545163428917556622795737815 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G038082P00AtanDown ^ 2)) * q11EdgeS002G038082P00AtanH4) = N3.frac (-149901313723898815354545163428917556622795737815) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-149901313723898815354545163428917556622795737815 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143639352899692097194682982294909596049577751589919 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G038082P00AtanDown ^ 2)) * q11EdgeS002G038082P00AtanH4)) = N3.frac (143639352899692097194682982294909596049577751589919) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143639352899692097194682982294909596049577751589919 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143639352899692097194682982294909596049577751589919 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G038082P00AtanDown ^ 2)) * q11EdgeS002G038082P00AtanH4)) = q11EdgeS002G038082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082P00AtanDown ^ 2) 3 2 q11EdgeS002G038082P00AtanH4 q11EdgeS002G038082P00AtanH3 q11EdgeS002G038082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_42214ded70488c86 : q11EdgeS002G038082P00AtanH2 = N3.frac (1216266553523844986791765201537722066862881705709856742577286210766536341813) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G038082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P00AtanH2_exact : hsum (-q11EdgeS002G038082P00AtanDown ^ 2) 2 4 = q11EdgeS002G038082P00AtanH2 := by
  have hBridge1 : q11EdgeS002G038082P00AtanDown = N3.frac (106581648983) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (106581648983 : Int) * (106581648983 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11359647899935424934289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G038082P00AtanDown * q11EdgeS002G038082P00AtanDown) = N3.frac (11359647899935424934289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P00AtanDown ^ 2) = (q11EdgeS002G038082P00AtanDown * q11EdgeS002G038082P00AtanDown) := pow_two q11EdgeS002G038082P00AtanDown
  have hBridge8 : (q11EdgeS002G038082P00AtanDown ^ 2) = N3.frac (11359647899935424934289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082P00AtanDown ^ 2)) = N3.frac (-11359647899935424934289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11359647899935424934289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082P00AtanH2 = N3.frac (1216266553523844986791765201537722066862881705709856742577286210766536341813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_42214ded70488c86
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082P00AtanH3 = N3.frac (143639352899692097194682982294909596049577751589919) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ae69227473b33ba9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-11359647899935424934289 : Int) * (143639352899692097194682982294909596049577751589919 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1631692473515070721891993295424092921112926964989439080197377345849832591 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G038082P00AtanDown ^ 2)) * q11EdgeS002G038082P00AtanH3) = N3.frac (-1631692473515070721891993295424092921112926964989439080197377345849832591) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1631692473515070721891993295424092921112926964989439080197377345849832591 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1216266553523844986791765201537722066862881705709856742577286210766536341813 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G038082P00AtanDown ^ 2)) * q11EdgeS002G038082P00AtanH3)) = N3.frac (1216266553523844986791765201537722066862881705709856742577286210766536341813) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1216266553523844986791765201537722066862881705709856742577286210766536341813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1216266553523844986791765201537722066862881705709856742577286210766536341813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G038082P00AtanDown ^ 2)) * q11EdgeS002G038082P00AtanH3)) = q11EdgeS002G038082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082P00AtanDown ^ 2) 2 3 q11EdgeS002G038082P00AtanH3 q11EdgeS002G038082P00AtanH2 q11EdgeS002G038082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b0dea874b9f8c918 : q11EdgeS002G038082P00AtanH1 = N3.frac (2453248666688152302354731361105519087283464111126431482455487180905883065999646410913773654443619323) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G038082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P00AtanH1_exact : hsum (-q11EdgeS002G038082P00AtanDown ^ 2) 1 5 = q11EdgeS002G038082P00AtanH1 := by
  have hBridge1 : q11EdgeS002G038082P00AtanDown = N3.frac (106581648983) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (106581648983 : Int) * (106581648983 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11359647899935424934289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G038082P00AtanDown * q11EdgeS002G038082P00AtanDown) = N3.frac (11359647899935424934289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P00AtanDown ^ 2) = (q11EdgeS002G038082P00AtanDown * q11EdgeS002G038082P00AtanDown) := pow_two q11EdgeS002G038082P00AtanDown
  have hBridge8 : (q11EdgeS002G038082P00AtanDown ^ 2) = N3.frac (11359647899935424934289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082P00AtanDown ^ 2)) = N3.frac (-11359647899935424934289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11359647899935424934289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082P00AtanH1 = N3.frac (2453248666688152302354731361105519087283464111126431482455487180905883065999646410913773654443619323) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b0dea874b9f8c918
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082P00AtanH2 = N3.frac (1216266553523844986791765201537722066862881705709856742577286210766536341813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_42214ded70488c86
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-11359647899935424934289 : Int) * (1216266553523844986791765201537722066862881705709856742577286210766536341813 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-13816359800498842811518709520313605082659612195502466833345876128780717276993424362747555968125957 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G038082P00AtanDown ^ 2)) * q11EdgeS002G038082P00AtanH2) = N3.frac (-13816359800498842811518709520313605082659612195502466833345876128780717276993424362747555968125957) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-13816359800498842811518709520313605082659612195502466833345876128780717276993424362747555968125957 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2453248666688152302354731361105519087283464111126431482455487180905883065999646410913773654443619323 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G038082P00AtanDown ^ 2)) * q11EdgeS002G038082P00AtanH2)) = N3.frac (2453248666688152302354731361105519087283464111126431482455487180905883065999646410913773654443619323) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2453248666688152302354731361105519087283464111126431482455487180905883065999646410913773654443619323 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2453248666688152302354731361105519087283464111126431482455487180905883065999646410913773654443619323 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G038082P00AtanDown ^ 2)) * q11EdgeS002G038082P00AtanH2)) = q11EdgeS002G038082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082P00AtanDown ^ 2) 1 4 q11EdgeS002G038082P00AtanH2 q11EdgeS002G038082P00AtanH1 q11EdgeS002G038082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a0a5c37123391c76 : q11EdgeS002G038082P00AtanH0 = N3.frac (8919627786506574812595292652400859425691836193723242832373525008134498077848365810182735372457789322255778796510497458881493) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G038082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P00AtanH0_exact : hsum (-q11EdgeS002G038082P00AtanDown ^ 2) 0 6 = q11EdgeS002G038082P00AtanH0 := by
  have hBridge1 : q11EdgeS002G038082P00AtanDown = N3.frac (106581648983) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (106581648983 : Int) * (106581648983 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11359647899935424934289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G038082P00AtanDown * q11EdgeS002G038082P00AtanDown) = N3.frac (11359647899935424934289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P00AtanDown ^ 2) = (q11EdgeS002G038082P00AtanDown * q11EdgeS002G038082P00AtanDown) := pow_two q11EdgeS002G038082P00AtanDown
  have hBridge8 : (q11EdgeS002G038082P00AtanDown ^ 2) = N3.frac (11359647899935424934289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082P00AtanDown ^ 2)) = N3.frac (-11359647899935424934289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11359647899935424934289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082P00AtanH0 = N3.frac (8919627786506574812595292652400859425691836193723242832373525008134498077848365810182735372457789322255778796510497458881493) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a0a5c37123391c76
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082P00AtanH1 = N3.frac (2453248666688152302354731361105519087283464111126431482455487180905883065999646410913773654443619323) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b0dea874b9f8c918
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-11359647899935424934289 : Int) * (2453248666688152302354731361105519087283464111126431482455487180905883065999646410913773654443619323 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-27868041064563450562467278589576718860594378430016639584709662278845932439988929208985776657888263669625694375072605666347 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G038082P00AtanDown ^ 2)) * q11EdgeS002G038082P00AtanH1) = N3.frac (-27868041064563450562467278589576718860594378430016639584709662278845932439988929208985776657888263669625694375072605666347) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-27868041064563450562467278589576718860594378430016639584709662278845932439988929208985776657888263669625694375072605666347 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8919627786506574812595292652400859425691836193723242832373525008134498077848365810182735372457789322255778796510497458881493 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G038082P00AtanDown ^ 2)) * q11EdgeS002G038082P00AtanH1)) = N3.frac (8919627786506574812595292652400859425691836193723242832373525008134498077848365810182735372457789322255778796510497458881493) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8919627786506574812595292652400859425691836193723242832373525008134498077848365810182735372457789322255778796510497458881493 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8919627786506574812595292652400859425691836193723242832373525008134498077848365810182735372457789322255778796510497458881493 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G038082P00AtanDown ^ 2)) * q11EdgeS002G038082P00AtanH1)) = q11EdgeS002G038082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082P00AtanDown ^ 2) 0 5 q11EdgeS002G038082P00AtanH1 q11EdgeS002G038082P00AtanH0 q11EdgeS002G038082P00AtanH1_exact hBridge33
theorem q11EdgeS002G038082P00AtanP0_exact : (q11EdgeS002G038082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G038082P00AtanP0 := by
  have hBridge1 : q11EdgeS002G038082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G038082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9941cb5309f76cde : q11EdgeS002G038082P00AtanP1 = N3.frac (11359647899935424934289) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G038082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P00AtanP1_exact : (q11EdgeS002G038082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G038082P00AtanP1 := by
  have hBridge1 : q11EdgeS002G038082P00AtanP1 = N3.frac (11359647899935424934289) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9941cb5309f76cde
  have hBridge2 : q11EdgeS002G038082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G038082P00AtanDown = N3.frac (106581648983) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (106581648983 : Int) * (106581648983 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11359647899935424934289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G038082P00AtanDown * q11EdgeS002G038082P00AtanDown) = N3.frac (11359647899935424934289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P00AtanDown ^ 2) = (q11EdgeS002G038082P00AtanDown * q11EdgeS002G038082P00AtanDown) := pow_two q11EdgeS002G038082P00AtanDown
  have hBridge10 : (q11EdgeS002G038082P00AtanDown ^ 2) = N3.frac (11359647899935424934289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (11359647899935424934289 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11359647899935424934289 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082P00AtanP0 * (q11EdgeS002G038082P00AtanDown ^ 2)) = N3.frac (11359647899935424934289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11359647899935424934289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (11359647899935424934289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082P00AtanP0 * (q11EdgeS002G038082P00AtanDown ^ 2)) = q11EdgeS002G038082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P00AtanDown ^ 2) 0 q11EdgeS002G038082P00AtanP0 q11EdgeS002G038082P00AtanP1 q11EdgeS002G038082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5c4b534dbad1a4ac : q11EdgeS002G038082P00AtanP2 = N3.frac (129041600410507309980811523625311579967935521) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G038082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P00AtanP2_exact : (q11EdgeS002G038082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G038082P00AtanP2 := by
  have hBridge1 : q11EdgeS002G038082P00AtanP2 = N3.frac (129041600410507309980811523625311579967935521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5c4b534dbad1a4ac
  have hBridge2 : q11EdgeS002G038082P00AtanP1 = N3.frac (11359647899935424934289) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9941cb5309f76cde
  have hBridge3 : q11EdgeS002G038082P00AtanDown = N3.frac (106581648983) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (106581648983 : Int) * (106581648983 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11359647899935424934289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G038082P00AtanDown * q11EdgeS002G038082P00AtanDown) = N3.frac (11359647899935424934289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P00AtanDown ^ 2) = (q11EdgeS002G038082P00AtanDown * q11EdgeS002G038082P00AtanDown) := pow_two q11EdgeS002G038082P00AtanDown
  have hBridge10 : (q11EdgeS002G038082P00AtanDown ^ 2) = N3.frac (11359647899935424934289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11359647899935424934289 : Int) * (11359647899935424934289 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (129041600410507309980811523625311579967935521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082P00AtanP1 * (q11EdgeS002G038082P00AtanDown ^ 2)) = N3.frac (129041600410507309980811523625311579967935521) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (129041600410507309980811523625311579967935521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (129041600410507309980811523625311579967935521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082P00AtanP1 * (q11EdgeS002G038082P00AtanDown ^ 2)) = q11EdgeS002G038082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P00AtanDown ^ 2) 1 q11EdgeS002G038082P00AtanP1 q11EdgeS002G038082P00AtanP2 q11EdgeS002G038082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e63d08dec0a7ff29 : q11EdgeS002G038082P00AtanP3 = N3.frac (1465867145107525631932213550529214325941230284243777232458413979569) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G038082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P00AtanP3_exact : (q11EdgeS002G038082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G038082P00AtanP3 := by
  have hBridge1 : q11EdgeS002G038082P00AtanP3 = N3.frac (1465867145107525631932213550529214325941230284243777232458413979569) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e63d08dec0a7ff29
  have hBridge2 : q11EdgeS002G038082P00AtanP2 = N3.frac (129041600410507309980811523625311579967935521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5c4b534dbad1a4ac
  have hBridge3 : q11EdgeS002G038082P00AtanDown = N3.frac (106581648983) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (106581648983 : Int) * (106581648983 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11359647899935424934289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G038082P00AtanDown * q11EdgeS002G038082P00AtanDown) = N3.frac (11359647899935424934289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P00AtanDown ^ 2) = (q11EdgeS002G038082P00AtanDown * q11EdgeS002G038082P00AtanDown) := pow_two q11EdgeS002G038082P00AtanDown
  have hBridge10 : (q11EdgeS002G038082P00AtanDown ^ 2) = N3.frac (11359647899935424934289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (129041600410507309980811523625311579967935521 : Int) * (11359647899935424934289 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1465867145107525631932213550529214325941230284243777232458413979569 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082P00AtanP2 * (q11EdgeS002G038082P00AtanDown ^ 2)) = N3.frac (1465867145107525631932213550529214325941230284243777232458413979569) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1465867145107525631932213550529214325941230284243777232458413979569 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1465867145107525631932213550529214325941230284243777232458413979569 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082P00AtanP2 * (q11EdgeS002G038082P00AtanDown ^ 2)) = q11EdgeS002G038082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P00AtanDown ^ 2) 2 q11EdgeS002G038082P00AtanP2 q11EdgeS002G038082P00AtanP3 q11EdgeS002G038082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_bc68065c1e3ceff3 : q11EdgeS002G038082P00AtanP4 = N3.frac (16651734636505040351756028161778093916405103487903369609234809077612785950294490813541441) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G038082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P00AtanP4_exact : (q11EdgeS002G038082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G038082P00AtanP4 := by
  have hBridge1 : q11EdgeS002G038082P00AtanP4 = N3.frac (16651734636505040351756028161778093916405103487903369609234809077612785950294490813541441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bc68065c1e3ceff3
  have hBridge2 : q11EdgeS002G038082P00AtanP3 = N3.frac (1465867145107525631932213550529214325941230284243777232458413979569) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e63d08dec0a7ff29
  have hBridge3 : q11EdgeS002G038082P00AtanDown = N3.frac (106581648983) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (106581648983 : Int) * (106581648983 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11359647899935424934289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G038082P00AtanDown * q11EdgeS002G038082P00AtanDown) = N3.frac (11359647899935424934289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P00AtanDown ^ 2) = (q11EdgeS002G038082P00AtanDown * q11EdgeS002G038082P00AtanDown) := pow_two q11EdgeS002G038082P00AtanDown
  have hBridge10 : (q11EdgeS002G038082P00AtanDown ^ 2) = N3.frac (11359647899935424934289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1465867145107525631932213550529214325941230284243777232458413979569 : Int) * (11359647899935424934289 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (16651734636505040351756028161778093916405103487903369609234809077612785950294490813541441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082P00AtanP3 * (q11EdgeS002G038082P00AtanDown ^ 2)) = N3.frac (16651734636505040351756028161778093916405103487903369609234809077612785950294490813541441) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16651734636505040351756028161778093916405103487903369609234809077612785950294490813541441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (16651734636505040351756028161778093916405103487903369609234809077612785950294490813541441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082P00AtanP3 * (q11EdgeS002G038082P00AtanDown ^ 2)) = q11EdgeS002G038082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P00AtanDown ^ 2) 3 q11EdgeS002G038082P00AtanP3 q11EdgeS002G038082P00AtanP4 q11EdgeS002G038082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9ab319b38f51d8f5 : q11EdgeS002G038082P00AtanP5 = N3.frac (189157842393856458112886178940186032750706822432391999085840904159270362744796931999861277494538175598803370449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G038082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P00AtanP5_exact : (q11EdgeS002G038082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G038082P00AtanP5 := by
  have hBridge1 : q11EdgeS002G038082P00AtanP5 = N3.frac (189157842393856458112886178940186032750706822432391999085840904159270362744796931999861277494538175598803370449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9ab319b38f51d8f5
  have hBridge2 : q11EdgeS002G038082P00AtanP4 = N3.frac (16651734636505040351756028161778093916405103487903369609234809077612785950294490813541441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bc68065c1e3ceff3
  have hBridge3 : q11EdgeS002G038082P00AtanDown = N3.frac (106581648983) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (106581648983 : Int) * (106581648983 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11359647899935424934289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G038082P00AtanDown * q11EdgeS002G038082P00AtanDown) = N3.frac (11359647899935424934289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P00AtanDown ^ 2) = (q11EdgeS002G038082P00AtanDown * q11EdgeS002G038082P00AtanDown) := pow_two q11EdgeS002G038082P00AtanDown
  have hBridge10 : (q11EdgeS002G038082P00AtanDown ^ 2) = N3.frac (11359647899935424934289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16651734636505040351756028161778093916405103487903369609234809077612785950294490813541441 : Int) * (11359647899935424934289 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (189157842393856458112886178940186032750706822432391999085840904159270362744796931999861277494538175598803370449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082P00AtanP4 * (q11EdgeS002G038082P00AtanDown ^ 2)) = N3.frac (189157842393856458112886178940186032750706822432391999085840904159270362744796931999861277494538175598803370449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (189157842393856458112886178940186032750706822432391999085840904159270362744796931999861277494538175598803370449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (189157842393856458112886178940186032750706822432391999085840904159270362744796931999861277494538175598803370449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082P00AtanP4 * (q11EdgeS002G038082P00AtanDown ^ 2)) = q11EdgeS002G038082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P00AtanDown ^ 2) 4 q11EdgeS002G038082P00AtanP4 q11EdgeS002G038082P00AtanP5 q11EdgeS002G038082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8edc34073784ca95 : q11EdgeS002G038082P00AtanP6 = N3.frac (2148766487105687607201151183211567148484971761556353373252006824471078013370394167634606892974905607273683741501014122680287549425761) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G038082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P00AtanP6_exact : (q11EdgeS002G038082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G038082P00AtanP6 := by
  have hBridge1 : q11EdgeS002G038082P00AtanP6 = N3.frac (2148766487105687607201151183211567148484971761556353373252006824471078013370394167634606892974905607273683741501014122680287549425761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_8edc34073784ca95
  have hBridge2 : q11EdgeS002G038082P00AtanP5 = N3.frac (189157842393856458112886178940186032750706822432391999085840904159270362744796931999861277494538175598803370449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9ab319b38f51d8f5
  have hBridge3 : q11EdgeS002G038082P00AtanDown = N3.frac (106581648983) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (106581648983 : Int) * (106581648983 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11359647899935424934289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G038082P00AtanDown * q11EdgeS002G038082P00AtanDown) = N3.frac (11359647899935424934289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P00AtanDown ^ 2) = (q11EdgeS002G038082P00AtanDown * q11EdgeS002G038082P00AtanDown) := pow_two q11EdgeS002G038082P00AtanDown
  have hBridge10 : (q11EdgeS002G038082P00AtanDown ^ 2) = N3.frac (11359647899935424934289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (189157842393856458112886178940186032750706822432391999085840904159270362744796931999861277494538175598803370449 : Int) * (11359647899935424934289 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2148766487105687607201151183211567148484971761556353373252006824471078013370394167634606892974905607273683741501014122680287549425761 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082P00AtanP5 * (q11EdgeS002G038082P00AtanDown ^ 2)) = N3.frac (2148766487105687607201151183211567148484971761556353373252006824471078013370394167634606892974905607273683741501014122680287549425761) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2148766487105687607201151183211567148484971761556353373252006824471078013370394167634606892974905607273683741501014122680287549425761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2148766487105687607201151183211567148484971761556353373252006824471078013370394167634606892974905607273683741501014122680287549425761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082P00AtanP5 * (q11EdgeS002G038082P00AtanDown ^ 2)) = q11EdgeS002G038082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P00AtanDown ^ 2) 5 q11EdgeS002G038082P00AtanP5 q11EdgeS002G038082P00AtanP6 q11EdgeS002G038082P00AtanP5_exact hBridge19
def q11EdgeS002G038082P00AtanSeries : QI := ⟨((14940742207752133499450533453909273834445629691761671521673390389715591644892614427298504957216101348590143597480800812482819225835928655387438155015403689312977 : Rat) / (45045 * 2 ^ 520)), ((14940742207894339765092559991449620695971547080685162080348482219559022442010822349008635900234759069172341381733464891925382592477815019671525659761314712157487 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G038082P00AtanShifted : QI := ⟨((14940742207752133499450533453909273834445629691761671521673390389715591644892614427298504957216101348590143597480800812482819225835928655387438155015403689312977 : Rat) / (45045 * 2 ^ 520)), ((14940742207894339765092559991449620695971547080685162080348482219559022442010822349008635900234759069172341381733464891925382592477815019671525659761314712157487 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G038082P00AtanPositive : QI := ⟨((4347302553457786570040527258451008984141556212278932116380480006984169761822756859814616775549293741713573360695682204653122377506660945836343131795905432215585735930071780557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4347302553460498939318769151533471393123915463161272432244181753211068313335163055226445063146168479696358576679772096668864567820161531438336557253278652914816950315312968499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G038082P00AtanValue : QI := ⟨((810429569215 : Rat) / 549755813888), ((12662962019 : Rat) / 8589934592)⟩
private theorem root158SharedFracBridge_60683a9b49660f7e : q11EdgeS002G038082P00AtanSeries.lo = N3.frac (14940742207752133499450533453909273834445629691761671521673390389715591644892614427298504957216101348590143597480800812482819225835928655387438155015403689312977) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G038082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5a93b44a6848d204 : q11EdgeS002G038082P00AtanSeries.hi = N3.frac (14940742207894339765092559991449620695971547080685162080348482219559022442010822349008635900234759069172341381733464891925382592477815019671525659761314712157487) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G038082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P00AtanSeries_exact : atser q11EdgeS002G038082P00AtanRatio = q11EdgeS002G038082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G038082P00AtanRatio q11EdgeS002G038082P00AtanDown q11EdgeS002G038082P00AtanUp q11EdgeS002G038082P00AtanH0 q11EdgeS002G038082P00AtanP6 q11EdgeS002G038082P00AtanSeries
    q11EdgeS002G038082P00AtanDown_exact q11EdgeS002G038082P00AtanUp_exact q11EdgeS002G038082P00AtanH0_exact q11EdgeS002G038082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082P00AtanDown = N3.frac (106581648983) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G038082P00AtanUp = N3.frac (13322706123) (137438953472) := rfl
  have hBridge6 : q11EdgeS002G038082P00AtanH0 = N3.frac (8919627786506574812595292652400859425691836193723242832373525008134498077848365810182735372457789322255778796510497458881493) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a0a5c37123391c76
  have hBridge7 : q11EdgeS002G038082P00AtanP6 = N3.frac (2148766487105687607201151183211567148484971761556353373252006824471078013370394167634606892974905607273683741501014122680287549425761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_8edc34073784ca95
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (106581648983 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 106581648983 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G038082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (106581648983 : Int) * (8919627786506574812595292652400859425691836193723242832373525008134498077848365810182735372457789322255778796510497458881493 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (950668637800457020497660488716347431516614257128145455408505751159363293786122732681074708554073867528830885432976025437220762720971619 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G038082P00AtanDown * q11EdgeS002G038082P00AtanH0) = N3.frac (950668637800457020497660488716347431516614257128145455408505751159363293786122732681074708554073867528830885432976025437220762720971619) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (106581648983 : Int) * (2148766487105687607201151183211567148484971761556353373252006824471078013370394167634606892974905607273683741501014122680287549425761 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (229019075475132392173566278482570372445159500540866429001453372566096931456652331939182131270243638062002212150015196762036106726401722119651063 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G038082P00AtanDown * q11EdgeS002G038082P00AtanP6) = N3.frac (229019075475132392173566278482570372445159500540866429001453372566096931456652331939182131270243638062002212150015196762036106726401722119651063) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (229019075475132392173566278482570372445159500540866429001453372566096931456652331939182131270243638062002212150015196762036106726401722119651063 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (229019075475132392173566278482570372445159500540866429001453372566096931456652331939182131270243638062002212150015196762036106726401722119651063 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G038082P00AtanDown * q11EdgeS002G038082P00AtanP6) / (13 : Rat)) = N3.frac (229019075475132392173566278482570372445159500540866429001453372566096931456652331939182131270243638062002212150015196762036106726401722119651063) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((950668637800457020497660488716347431516614257128145455408505751159363293786122732681074708554073867528830885432976025437220762720971619 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (229019075475132392173566278482570372445159500540866429001453372566096931456652331939182131270243638062002212150015196762036106726401722119651063 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14940742207752133499450533453909273834445629691761671521673390389715591644892614427298504957216101348590143597480800812482819225835928655387438155015403689312977 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G038082P00AtanDown * q11EdgeS002G038082P00AtanH0) - ((q11EdgeS002G038082P00AtanDown * q11EdgeS002G038082P00AtanP6) / (13 : Rat))) = N3.frac (14940742207752133499450533453909273834445629691761671521673390389715591644892614427298504957216101348590143597480800812482819225835928655387438155015403689312977) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((950668637800457020497660488716347431516614257128145455408505751159363293786122732681074708554073867528830885432976025437220762720971619 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (229019075475132392173566278482570372445159500540866429001453372566096931456652331939182131270243638062002212150015196762036106726401722119651063 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14940742207753720601643576121387036648755513904442716477012138594068571716764497479033499557876439880759846385892570487813018831149489565607052118949692871179567 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G038082P00AtanDown * q11EdgeS002G038082P00AtanH0) + ((q11EdgeS002G038082P00AtanDown * q11EdgeS002G038082P00AtanP6) / (13 : Rat))) = N3.frac (14940742207753720601643576121387036648755513904442716477012138594068571716764497479033499557876439880759846385892570487813018831149489565607052118949692871179567) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((13322706123 : Int) * 1099511627776 - (106581648983 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G038082P00AtanUp - q11EdgeS002G038082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((14940742207753720601643576121387036648755513904442716477012138594068571716764497479033499557876439880759846385892570487813018831149489565607052118949692871179567 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14940742207894339765092559991449620695971547080685162080348482219559022442010822349008635900234759069172341381733464891925382592477815019671525659761314712157487 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G038082P00AtanDown * q11EdgeS002G038082P00AtanH0) + ((q11EdgeS002G038082P00AtanDown * q11EdgeS002G038082P00AtanP6) / (13 : Rat))) + (q11EdgeS002G038082P00AtanUp - q11EdgeS002G038082P00AtanDown)) = N3.frac (14940742207894339765092559991449620695971547080685162080348482219559022442010822349008635900234759069172341381733464891925382592477815019671525659761314712157487) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G038082P00AtanSeries.lo = N3.frac (14940742207752133499450533453909273834445629691761671521673390389715591644892614427298504957216101348590143597480800812482819225835928655387438155015403689312977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_60683a9b49660f7e
  have hBridge52 : q11EdgeS002G038082P00AtanSeries.hi = N3.frac (14940742207894339765092559991449620695971547080685162080348482219559022442010822349008635900234759069172341381733464891925382592477815019671525659761314712157487) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5a93b44a6848d204
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (14940742207752133499450533453909273834445629691761671521673390389715591644892614427298504957216101348590143597480800812482819225835928655387438155015403689312977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (14940742207752133499450533453909273834445629691761671521673390389715591644892614427298504957216101348590143597480800812482819225835928655387438155015403689312977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G038082P00AtanDown * q11EdgeS002G038082P00AtanH0) - ((q11EdgeS002G038082P00AtanDown * q11EdgeS002G038082P00AtanP6) / (13 : Rat))) = q11EdgeS002G038082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (14940742207894339765092559991449620695971547080685162080348482219559022442010822349008635900234759069172341381733464891925382592477815019671525659761314712157487 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (14940742207894339765092559991449620695971547080685162080348482219559022442010822349008635900234759069172341381733464891925382592477815019671525659761314712157487 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G038082P00AtanDown * q11EdgeS002G038082P00AtanH0) + ((q11EdgeS002G038082P00AtanDown * q11EdgeS002G038082P00AtanP6) / (13 : Rat))) + (q11EdgeS002G038082P00AtanUp - q11EdgeS002G038082P00AtanDown)) = q11EdgeS002G038082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_2d9aaf10beb06dbe : q11EdgeS002G038082P00AtanShifted.lo = N3.frac (14940742207752133499450533453909273834445629691761671521673390389715591644892614427298504957216101348590143597480800812482819225835928655387438155015403689312977) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G038082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8389f793dbc8dc7b : q11EdgeS002G038082P00AtanShifted.hi = N3.frac (14940742207894339765092559991449620695971547080685162080348482219559022442010822349008635900234759069172341381733464891925382592477815019671525659761314712157487) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G038082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P00AtanShifted_exact : atanS q11EdgeS002G038082P00AtanReduced = q11EdgeS002G038082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G038082P00AtanReduced q11EdgeS002G038082P00AtanRatio q11EdgeS002G038082P00AtanIndex q11EdgeS002G038082P00AtanSeries q11EdgeS002G038082P00AtanShifted
    q11EdgeS002G038082P00AtanIndex_exact q11EdgeS002G038082P00AtanRatio_exact q11EdgeS002G038082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082P00AtanSeries.lo = N3.frac (14940742207752133499450533453909273834445629691761671521673390389715591644892614427298504957216101348590143597480800812482819225835928655387438155015403689312977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_60683a9b49660f7e
  have hBridge5 : q11EdgeS002G038082P00AtanSeries.hi = N3.frac (14940742207894339765092559991449620695971547080685162080348482219559022442010822349008635900234759069172341381733464891925382592477815019671525659761314712157487) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5a93b44a6848d204
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (14940742207752133499450533453909273834445629691761671521673390389715591644892614427298504957216101348590143597480800812482819225835928655387438155015403689312977 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14940742207752133499450533453909273834445629691761671521673390389715591644892614427298504957216101348590143597480800812482819225835928655387438155015403689312977 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G038082P00AtanSeries.lo) = N3.frac (14940742207752133499450533453909273834445629691761671521673390389715591644892614427298504957216101348590143597480800812482819225835928655387438155015403689312977) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (14940742207894339765092559991449620695971547080685162080348482219559022442010822349008635900234759069172341381733464891925382592477815019671525659761314712157487 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14940742207894339765092559991449620695971547080685162080348482219559022442010822349008635900234759069172341381733464891925382592477815019671525659761314712157487 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G038082P00AtanSeries.hi) = N3.frac (14940742207894339765092559991449620695971547080685162080348482219559022442010822349008635900234759069172341381733464891925382592477815019671525659761314712157487) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G038082P00AtanShifted.lo = N3.frac (14940742207752133499450533453909273834445629691761671521673390389715591644892614427298504957216101348590143597480800812482819225835928655387438155015403689312977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2d9aaf10beb06dbe
  have hBridge17 : q11EdgeS002G038082P00AtanShifted.hi = N3.frac (14940742207894339765092559991449620695971547080685162080348482219559022442010822349008635900234759069172341381733464891925382592477815019671525659761314712157487) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8389f793dbc8dc7b
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (14940742207752133499450533453909273834445629691761671521673390389715591644892614427298504957216101348590143597480800812482819225835928655387438155015403689312977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (14940742207752133499450533453909273834445629691761671521673390389715591644892614427298504957216101348590143597480800812482819225835928655387438155015403689312977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G038082P00AtanSeries.lo) = q11EdgeS002G038082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (14940742207894339765092559991449620695971547080685162080348482219559022442010822349008635900234759069172341381733464891925382592477815019671525659761314712157487 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (14940742207894339765092559991449620695971547080685162080348482219559022442010822349008635900234759069172341381733464891925382592477815019671525659761314712157487 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G038082P00AtanSeries.hi) = q11EdgeS002G038082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G038082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_84e66a7136067b3d : q11EdgeS002G038082P00AtanPositive.lo = N3.frac (4347302553457786570040527258451008984141556212278932116380480006984169761822756859814616775549293741713573360695682204653122377506660945836343131795905432215585735930071780557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G038082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_66b962718a0019f2 : q11EdgeS002G038082P00AtanPositive.hi = N3.frac (4347302553460498939318769151533471393123915463161272432244181753211068313335163055226445063146168479696358576679772096668864567820161531438336557253278652914816950315312968499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G038082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P00AtanPositive_exact : atanP q11EdgeS002G038082P00AtanMagnitude = q11EdgeS002G038082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G038082P00AtanMagnitude q11EdgeS002G038082P00AtanReduced q11EdgeS002G038082P00AtanShifted q11EdgeS002G038082P00AtanPositive
    q11EdgeS002G038082P00AtanReduced_exact q11EdgeS002G038082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082P00AtanMagnitude = N3.frac (2691344722997531984559) (260886698525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (260886698525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260886698524999999999 rfl
  have hInt7 : (1 : Int) * 260886698525000000000 < (2691344722997531984559 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2430458024472531984558 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G038082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G038082P00AtanShifted.lo = N3.frac (14940742207752133499450533453909273834445629691761671521673390389715591644892614427298504957216101348590143597480800812482819225835928655387438155015403689312977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2d9aaf10beb06dbe
  have hBridge24 : q11EdgeS002G038082P00AtanShifted.hi = N3.frac (14940742207894339765092559991449620695971547080685162080348482219559022442010822349008635900234759069172341381733464891925382592477815019671525659761314712157487) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8389f793dbc8dc7b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (14940742207894339765092559991449620695971547080685162080348482219559022442010822349008635900234759069172341381733464891925382592477815019671525659761314712157487 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4347302553457786570040527258451008984141556212278932116380480006984169761822756859814616775549293741713573360695682204653122377506660945836343131795905432215585735930071780557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G038082P00AtanShifted.hi) = N3.frac (4347302553457786570040527258451008984141556212278932116380480006984169761822756859814616775549293741713573360695682204653122377506660945836343131795905432215585735930071780557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (14940742207752133499450533453909273834445629691761671521673390389715591644892614427298504957216101348590143597480800812482819225835928655387438155015403689312977 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4347302553460498939318769151533471393123915463161272432244181753211068313335163055226445063146168479696358576679772096668864567820161531438336557253278652914816950315312968499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G038082P00AtanShifted.lo) = N3.frac (4347302553460498939318769151533471393123915463161272432244181753211068313335163055226445063146168479696358576679772096668864567820161531438336557253278652914816950315312968499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G038082P00AtanPositive.lo = N3.frac (4347302553457786570040527258451008984141556212278932116380480006984169761822756859814616775549293741713573360695682204653122377506660945836343131795905432215585735930071780557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_84e66a7136067b3d
  have hBridge46 : q11EdgeS002G038082P00AtanPositive.hi = N3.frac (4347302553460498939318769151533471393123915463161272432244181753211068313335163055226445063146168479696358576679772096668864567820161531438336557253278652914816950315312968499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_66b962718a0019f2
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4347302553457786570040527258451008984141556212278932116380480006984169761822756859814616775549293741713573360695682204653122377506660945836343131795905432215585735930071780557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4347302553457786570040527258451008984141556212278932116380480006984169761822756859814616775549293741713573360695682204653122377506660945836343131795905432215585735930071780557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G038082P00AtanShifted.hi) = q11EdgeS002G038082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4347302553460498939318769151533471393123915463161272432244181753211068313335163055226445063146168479696358576679772096668864567820161531438336557253278652914816950315312968499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4347302553460498939318769151533471393123915463161272432244181753211068313335163055226445063146168479696358576679772096668864567820161531438336557253278652914816950315312968499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G038082P00AtanShifted.lo) = q11EdgeS002G038082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G038082P00AtanValue_exact : atanI q11EdgeS002G038082P00AtanArgument = q11EdgeS002G038082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G038082P00AtanArgument q11EdgeS002G038082P00AtanMagnitude q11EdgeS002G038082P00AtanPositive q11EdgeS002G038082P00AtanValue
    q11EdgeS002G038082P00AtanMagnitude_exact q11EdgeS002G038082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082P00AtanArgument = N3.frac (2691344722997531984559) (260886698525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (260886698525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260886698524999999999 rfl
  have hInt7 : (0 : Int) * 260886698525000000000 ≤ (2691344722997531984559 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2691344722997531984559 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G038082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G038082P00AtanPositive.lo = N3.frac (4347302553457786570040527258451008984141556212278932116380480006984169761822756859814616775549293741713573360695682204653122377506660945836343131795905432215585735930071780557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_84e66a7136067b3d
  have hBridge10 : q11EdgeS002G038082P00AtanPositive.hi = N3.frac (4347302553460498939318769151533471393123915463161272432244181753211068313335163055226445063146168479696358576679772096668864567820161531438336557253278652914816950315312968499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_66b962718a0019f2
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1620859138430 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4347302553457786570040527258451008984141556212278932116380480006984169761822756859814616775549293741713573360695682204653122377506660945836343131795905432215585735930071780557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1263694191971461031983279267047736290935336062982269961132810423431330899675335700362471831116087098188404074665731450262789619348074709317831802568602957760112748749737951232 rfl
  have hInt13 : (4347302553457786570040527258451008984141556212278932116380480006984169761822756859814616775549293741713573360695682204653122377506660945836343131795905432215585735930071780557 : Int) * 1099511627776 < ((1620859138430 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1685303406682173178711603330824247785296636756297927107712686770086476037505635606131866195060319956988829739064787417709414207074113441283911867936665880639887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G038082P00AtanPositive.lo) = N3.frac (1620859138430) 1099511627776 := root129_rdn_cert (1620859138430 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1620859138432 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4347302553460498939318769151533471393123915463161272432244181753211068313335163055226445063146168479696358576679772096668864567820161531438336557253278652914816950315312968499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1296978153567184943862394167699815821157328191390775239198205839335846538260827573710548254765347535865581149071974070647194416902906653802635324226743559865878453218101428223 rfl
  have hInt17 : (4347302553460498939318769151533471393123915463161272432244181753211068313335163055226445063146168479696358576679772096668864567820161531438336557253278652914816950315312968499 : Int) * 1099511627776 ≤ (1620859138432 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1652019445086449266832488430172168255074644627889421829647291354181960398920143732783789771411059519311652664658544797325009409519281496799108346278525278534121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G038082P00AtanPositive.hi) = N3.frac (1620859138432) 1099511627776 := root129_rup_cert (1620859138432 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G038082P00AtanValue.lo = N3.frac (810429569215) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G038082P00AtanValue.hi = N3.frac (12662962019) (8589934592) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1620859138430 : Int) * 549755813888 = (810429569215 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G038082P00AtanPositive.lo) = q11EdgeS002G038082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1620859138432 : Int) * 8589934592 = (12662962019 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G038082P00AtanPositive.hi) = q11EdgeS002G038082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G038082P00 : EV := ⟨⟨((-55056461213 : Rat) / 274877906944), ((-220225844849 : Rat) / 1099511627776)⟩, ⟨((419629506647 : Rat) / 549755813888), ((839259013295 : Rat) / 1099511627776)⟩, ⟨((810429569215 : Rat) / 549755813888), ((12662962019 : Rat) / 8589934592)⟩⟩
theorem q11EdgeS002G038082P00AtU_exact : edge q11EdgeS002G038082P00U q11EdgeS002G038082Y = q11EdgeS002G038082P00 := by
  refine q11Edge082_exact q11EdgeS002G038082P00U q11EdgeS002G038082Y q11EdgeS002G038082P00LogArgument q11EdgeS002G038082P00AtanArgument q11EdgeS002G038082P00LogValue q11EdgeS002G038082P00AtanValue q11EdgeS002G038082P00
    q11EdgeS002G038082P00LogArgument_exact q11EdgeS002G038082P00AtanArgument_exact q11EdgeS002G038082P00LogValue_exact q11EdgeS002G038082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082P00U = N3.frac (2691344722997531984559) (1260383001005667205000) := rfl
  have hBridge5 : q11EdgeS002G038082Y = N3.frac (52177339705000000) (252076600201133441) := rfl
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
  have hInt17 : 0 < (1260383001005667205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1260383001005667204999 rfl
  have hInt18 : (0 : Int) * 1260383001005667205000 ≤ (2691344722997531984559 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2691344722997531984559 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G038082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (252076600201133441 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 252076600201133440 rfl
  have hInt22 : (0 : Int) * 252076600201133441 ≤ (52177339705000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52177339705000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G038082P00LogValue.lo = N3.frac (419629506647) (274877906944) := rfl
  have hBridge25 : q11EdgeS002G038082P00LogValue.hi = N3.frac (839259013295) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (419629506647 : Int) * (549755813888 : Int) = (419629506647 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P00LogValue.lo) = N3.frac (419629506647) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (839259013295 : Int) * (1099511627776 : Int) = (839259013295 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P00LogValue.hi) = N3.frac (839259013295) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G038082P00AtanValue.lo = N3.frac (810429569215) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G038082P00AtanValue.hi = N3.frac (12662962019) (8589934592) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((419629506647 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-130126307241 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P00LogValue.lo) - (1 : Rat)) = N3.frac (-130126307241) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (692902882528470496785245143040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2691344722997531984559 : Int) * (-130126307241 : Int) * (692902882528470496785245143040000 : Int) = (-350214750316220885507448901891719 : Int) * 1260383001005667205000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS002G038082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P00LogValue.lo) - (1 : Rat))) = N3.frac (-350214750316220885507448901891719) (692902882528470496785245143040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (252076600201133441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2165321507901470302453891072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (52177339705000000 : Int) * (810429569215 : Int) * (2165321507901470302453891072 : Int) = (660719670936060393462109375 : Int) * 252076600201133441 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G038082Y * q11EdgeS002G038082P00AtanValue.lo) = N3.frac (660719670936060393462109375) (2165321507901470302453891072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (692902882528470496785245143040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2165321507901470302453891072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (692902882528470496785245143040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-350214750316220885507448901891719 : Int) * 2165321507901470302453891072 + (660719670936060393462109375 : Int) * 692902882528470496785245143040000) * (692902882528470496785245143040000 : Int) = (-138784455616681559599573901891719 : Int) * 692902882528470496785245143040000 * 2165321507901470302453891072 := rfl
  have hBridge57 : ((q11EdgeS002G038082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082P00AtanValue.lo)) = N3.frac (-138784455616681559599573901891719) (692902882528470496785245143040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((839259013295 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-260252614481 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P00LogValue.hi) - (1 : Rat)) = N3.frac (-260252614481) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1385805765056940993570490286080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2691344722997531984559 : Int) * (-260252614481 : Int) * (1385805765056940993570490286080000 : Int) = (-700429500629750426291900271798879 : Int) * 1260383001005667205000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G038082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P00LogValue.hi) - (1 : Rat))) = N3.frac (-700429500629750426291900271798879) (1385805765056940993570490286080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (252076600201133441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (33833148560960473475842048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (52177339705000000 : Int) * (12662962019 : Int) * (33833148560960473475842048 : Int) = (10323744858388682256171875 : Int) * 252076600201133441 * 8589934592 := rfl
  have hBridge72 : (q11EdgeS002G038082Y * q11EdgeS002G038082P00AtanValue.hi) = N3.frac (10323744858388682256171875) (33833148560960473475842048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1385805765056940993570490286080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (33833148560960473475842048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1385805765056940993570490286080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-700429500629750426291900271798879 : Int) * 33833148560960473475842048 + (10323744858388682256171875 : Int) * 1385805765056940993570490286080000) * (1385805765056940993570490286080000 : Int) = (-277568911230150001079100271798879 : Int) * 1385805765056940993570490286080000 * 33833148560960473475842048 := rfl
  have hBridge77 : ((q11EdgeS002G038082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082P00AtanValue.hi)) = N3.frac (-277568911230150001079100271798879) (1385805765056940993570490286080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (692902882528470496785245143040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-220225844852 : Int) * 692902882528470496785245143040000 ≤ (-138784455616681559599573901891719 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 114957603116902008941904245293056 rfl
  have hInt80 : (-138784455616681559599573901891719 : Int) * 1099511627776 < ((-220225844852 : Int)+1) * 692902882528470496785245143040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 577945279411568487843340897746943 rfl
  have hBridge81 : (rdn ((q11EdgeS002G038082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082P00AtanValue.lo))) = N3.frac (-220225844852) 1099511627776 := root129_rdn_cert (-220225844852 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1385805765056940993570490286080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-220225844849 : Int)-1) * 1385805765056940993570490286080000 < (-277568911230150001079100271798879 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 991164410529944901576717705936895 rfl
  have hInt84 : (-277568911230150001079100271798879 : Int) * 1099511627776 ≤ (-220225844849 : Int) * 1385805765056940993570490286080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 394641354526996091993772580143104 rfl
  have hBridge85 : (rup ((q11EdgeS002G038082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082P00AtanValue.hi))) = N3.frac (-220225844849) 1099511627776 := root129_rup_cert (-220225844849 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G038082P00.g.lo = N3.frac (-55056461213) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-220225844852 : Int) * 274877906944 = (-55056461213 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G038082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082P00AtanValue.lo))) = q11EdgeS002G038082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G038082P00.g.hi = N3.frac (-220225844849) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-220225844849 : Int) * 1099511627776 = (-220225844849 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G038082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082P00AtanValue.hi))) = q11EdgeS002G038082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G038082P00.l.lo = N3.frac (419629506647) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (419629506647 : Int) * 549755813888 = (419629506647 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P00LogValue.lo) = q11EdgeS002G038082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G038082P00.l.hi = N3.frac (839259013295) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (839259013295 : Int) * 1099511627776 = (839259013295 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P00LogValue.hi) = q11EdgeS002G038082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G038082P00.a.lo = N3.frac (810429569215) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (810429569215 : Int) * 549755813888 = (810429569215 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G038082P00AtanValue.lo = q11EdgeS002G038082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G038082P00.a.hi = N3.frac (12662962019) (8589934592) := rfl
  have hInt112 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (12662962019 : Int) * 8589934592 = (12662962019 : Int) * 8589934592 := rfl
  have hBridge115 : q11EdgeS002G038082P00AtanValue.hi = q11EdgeS002G038082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G038082P00_exact : edge (q11EdgeS002G038082X - pinnedEdge 0) q11EdgeS002G038082Y = q11EdgeS002G038082P00 := by
  rw [q11EdgeS002G038082P00U_exact]
  exact q11EdgeS002G038082P00AtU_exact

end Li2Lean.P0.Q11Data
end
