/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G028.Coordinates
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
def q11EdgeS002G028082F00U : Rat := ((227252632995733221981 : Rat) / 78668547729368845000)
def q11EdgeS002G028082F00LogArgument : Rat := ((51866448160335850301568719840663421564361 : Rat) / 6188740401847984058415342056634025000000)
def q11EdgeS002G028082F00AtanArgument : Rat := ((227252632995733221981 : Rat) / 14922766393750000000)
theorem q11EdgeS002G028082F00U_exact : q11EdgeS002G028082X + frequencyEdge 0 = q11EdgeS002G028082F00U := by
  have hBridge1 : q11EdgeS002G028082X = N3.frac (187918359131048799481) (78668547729368845000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187918359131048799481 : Int) * 2 + (1 : Int) * 78668547729368845000) * (78668547729368845000 : Int) = (227252632995733221981 : Int) * 78668547729368845000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G028082X + frequencyEdge 0) = N3.frac (227252632995733221981) (78668547729368845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G028082F00U = N3.frac (227252632995733221981) (78668547729368845000) := rfl
  have hInt9 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (227252632995733221981 : Int) * 78668547729368845000 = (227252632995733221981 : Int) * 78668547729368845000 := rfl
  have hBridge12 : (q11EdgeS002G028082X + frequencyEdge 0) = q11EdgeS002G028082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G028082F00LogArgument_exact : q11EdgeS002G028082F00U ^ 2 + q11EdgeS002G028082Y ^ 2 = q11EdgeS002G028082F00LogArgument := by
  have hBridge1 : q11EdgeS002G028082F00U = N3.frac (227252632995733221981) (78668547729368845000) := rfl
  have hInt2 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6188740401847984058415342056634025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (227252632995733221981 : Int) * (227252632995733221981 : Int) * (6188740401847984058415342056634025000000 : Int) = (51643759203493415921529657340663421564361 : Int) * 78668547729368845000 * 78668547729368845000 := rfl
  have hBridge6 : (q11EdgeS002G028082F00U * q11EdgeS002G028082F00U) = N3.frac (51643759203493415921529657340663421564361) (6188740401847984058415342056634025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082F00U ^ 2) = (q11EdgeS002G028082F00U * q11EdgeS002G028082F00U) := pow_two q11EdgeS002G028082F00U
  have hBridge8 : (q11EdgeS002G028082F00U ^ 2) = N3.frac (51643759203493415921529657340663421564361) (6188740401847984058415342056634025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082Y = N3.frac (2984553278750000) (15733709545873769) := rfl
  have hInt10 : (15733709545873769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15733709545873769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (247549616073919362336613682265361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2984553278750000 : Int) * (2984553278750000 : Int) * (247549616073919362336613682265361 : Int) = (8907558273697375201562500000000 : Int) * 15733709545873769 * 15733709545873769 := rfl
  have hBridge14 : (q11EdgeS002G028082Y * q11EdgeS002G028082Y) = N3.frac (8907558273697375201562500000000) (247549616073919362336613682265361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G028082Y ^ 2) = (q11EdgeS002G028082Y * q11EdgeS002G028082Y) := pow_two q11EdgeS002G028082Y
  have hBridge16 : (q11EdgeS002G028082Y ^ 2) = N3.frac (8907558273697375201562500000000) (247549616073919362336613682265361) := hBridge15.trans hBridge14
  have hInt17 : (6188740401847984058415342056634025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (247549616073919362336613682265361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6188740401847984058415342056634025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((51643759203493415921529657340663421564361 : Int) * 247549616073919362336613682265361 + (8907558273697375201562500000000 : Int) * 6188740401847984058415342056634025000000) * (6188740401847984058415342056634025000000 : Int) = (51866448160335850301568719840663421564361 : Int) * 6188740401847984058415342056634025000000 * 247549616073919362336613682265361 := rfl
  have hBridge21 : ((q11EdgeS002G028082F00U ^ 2) + (q11EdgeS002G028082Y ^ 2)) = N3.frac (51866448160335850301568719840663421564361) (6188740401847984058415342056634025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G028082F00LogArgument = N3.frac (51866448160335850301568719840663421564361) (6188740401847984058415342056634025000000) := rfl
  have hInt23 : (6188740401847984058415342056634025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6188740401847984058415342056634025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (51866448160335850301568719840663421564361 : Int) * 6188740401847984058415342056634025000000 = (51866448160335850301568719840663421564361 : Int) * 6188740401847984058415342056634025000000 := rfl
  have hBridge26 : ((q11EdgeS002G028082F00U ^ 2) + (q11EdgeS002G028082Y ^ 2)) = q11EdgeS002G028082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G028082F00AtanArgument_exact : q11EdgeS002G028082F00U / q11EdgeS002G028082Y = q11EdgeS002G028082F00AtanArgument := by
  have hBridge1 : q11EdgeS002G028082F00U = N3.frac (227252632995733221981) (78668547729368845000) := rfl
  have hBridge2 : q11EdgeS002G028082Y = N3.frac (2984553278750000) (15733709545873769) := rfl
  have hInt3 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15733709545873769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14922766393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2984553278750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (227252632995733221981 : Int) * 15733709545873769 * (14922766393750000000 : Int) = (227252632995733221981 : Int) * 78668547729368845000 * (2984553278750000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G028082F00U / q11EdgeS002G028082Y) = N3.frac (227252632995733221981) (14922766393750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G028082F00AtanArgument = N3.frac (227252632995733221981) (14922766393750000000) := rfl
  have hInt10 : (14922766393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14922766393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (227252632995733221981 : Int) * 14922766393750000000 = (227252632995733221981 : Int) * 14922766393750000000 := rfl
  have hBridge13 : (q11EdgeS002G028082F00U / q11EdgeS002G028082Y) = q11EdgeS002G028082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G028082F00LogK : Int := 3
def q11EdgeS002G028082F00LogDown : Rat := ((71990319239 : Rat) / 68719476736)
def q11EdgeS002G028082F00LogUp : Rat := ((1151845107825 : Rat) / 1099511627776)
def q11EdgeS002G028082F00LogY : Rat := ((3270842503 : Rat) / 140709795975)
theorem q11EdgeS002G028082F00LogK_exact : logRed q11EdgeS002G028082F00LogArgument = q11EdgeS002G028082F00LogK := by
  have hBridge1 : q11EdgeS002G028082F00LogArgument = N3.frac (51866448160335850301568719840663421564361) (6188740401847984058415342056634025000000) := rfl
  have hInt2 : (6188740401847984058415342056634025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1818900291894804057768733117641768650759 : Int) * 51866448160335850301568719840663421564361 + (15243796244904909664147492361099062558242 : Int) * 6188740401847984058415342056634025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G028082F00LogArgument.num = (51866448160335850301568719840663421564361 : Int) ∧ q11EdgeS002G028082F00LogArgument.den = (6188740401847984058415342056634025000000 : Nat) := N3.canonical hInt2 (-1818900291894804057768733117641768650759) (15243796244904909664147492361099062558242) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 51866448160335850301568719840663421564361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (51866448160335850301568719840663421564361 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 51866448160335850301568719840663421564361 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6188740401847984058415342056634025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6188740401847984058415342056634025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6188740401847984058415342056634025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (6188740401847984058415342056634025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (49509923214783872467322736453072200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (51866448160335850301568719840663421564361 : Int) * 1 * (49509923214783872467322736453072200000000 : Int) = (51866448160335850301568719840663421564361 : Int) * 6188740401847984058415342056634025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS002G028082F00LogArgument / pow2z (3 : Int)) = N3.frac (51866448160335850301568719840663421564361) (49509923214783872467322736453072200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (49509923214783872467322736453072200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49509923214783872467322736453072199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (51866448160335850301568719840663421564361 : Int) * 3 ≤ (4 : Int) * 49509923214783872467322736453072200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42440348378127938964584786290298535306917 rfl
  have hBridge42 : (q11EdgeS002G028082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (49509923214783872467322736453072200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49509923214783872467322736453072199999999 rfl
  have hInt45 : (2 : Int) * 49509923214783872467322736453072200000000 ≤ (51866448160335850301568719840663421564361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56579498051439805970060686615845864693083 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G028082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 132 = 3 := rfl
  have he : (Nat.log2 q11EdgeS002G028082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G028082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 51866448160335850301568719840663421564361 : Int) - (Nat.log2 6188740401847984058415342056634025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G028082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS002G028082F00LogDown_exact : rdn (q11EdgeS002G028082F00LogArgument / pow2z q11EdgeS002G028082F00LogK) = q11EdgeS002G028082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G028082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G028082F00LogK]
  have hBridge8 : pow2z q11EdgeS002G028082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082F00LogArgument = N3.frac (51866448160335850301568719840663421564361) (6188740401847984058415342056634025000000) := rfl
  have hInt10 : (6188740401847984058415342056634025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49509923214783872467322736453072200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (51866448160335850301568719840663421564361 : Int) * 1 * (49509923214783872467322736453072200000000 : Int) = (51866448160335850301568719840663421564361 : Int) * 6188740401847984058415342056634025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082F00LogArgument / pow2z q11EdgeS002G028082F00LogK) = N3.frac (51866448160335850301568719840663421564361) (49509923214783872467322736453072200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (49509923214783872467322736453072200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1151845107824 : Int) * 49509923214783872467322736453072200000000 ≤ (51866448160335850301568719840663421564361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39701110947261351936662474915370659291136 rfl
  have hInt18 : (51866448160335850301568719840663421564361 : Int) * 1099511627776 < ((1151845107824 : Int)+1) * 49509923214783872467322736453072200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9808812267522520530660261537701540708863 rfl
  have hBridge19 : (rdn (q11EdgeS002G028082F00LogArgument / pow2z q11EdgeS002G028082F00LogK)) = N3.frac (1151845107824) 1099511627776 := root129_rdn_cert (1151845107824 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G028082F00LogDown = N3.frac (71990319239) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1151845107824 : Int) * 68719476736 = (71990319239 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G028082F00LogArgument / pow2z q11EdgeS002G028082F00LogK)) = q11EdgeS002G028082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G028082F00LogUp_exact : rup (q11EdgeS002G028082F00LogArgument / pow2z q11EdgeS002G028082F00LogK) = q11EdgeS002G028082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G028082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G028082F00LogK]
  have hBridge8 : pow2z q11EdgeS002G028082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082F00LogArgument = N3.frac (51866448160335850301568719840663421564361) (6188740401847984058415342056634025000000) := rfl
  have hInt10 : (6188740401847984058415342056634025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49509923214783872467322736453072200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (51866448160335850301568719840663421564361 : Int) * 1 * (49509923214783872467322736453072200000000 : Int) = (51866448160335850301568719840663421564361 : Int) * 6188740401847984058415342056634025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082F00LogArgument / pow2z q11EdgeS002G028082F00LogK) = N3.frac (51866448160335850301568719840663421564361) (49509923214783872467322736453072200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (49509923214783872467322736453072200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1151845107825 : Int)-1) * 49509923214783872467322736453072200000000 < (51866448160335850301568719840663421564361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39701110947261351936662474915370659291135 rfl
  have hInt18 : (51866448160335850301568719840663421564361 : Int) * 1099511627776 ≤ (1151845107825 : Int) * 49509923214783872467322736453072200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9808812267522520530660261537701540708864 rfl
  have hBridge19 : (rup (q11EdgeS002G028082F00LogArgument / pow2z q11EdgeS002G028082F00LogK)) = N3.frac (1151845107825) 1099511627776 := root129_rup_cert (1151845107825 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G028082F00LogUp = N3.frac (1151845107825) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1151845107825 : Int) * 1099511627776 = (1151845107825 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G028082F00LogArgument / pow2z q11EdgeS002G028082F00LogK)) = q11EdgeS002G028082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G028082F00LogY_exact : logCoordinate q11EdgeS002G028082F00LogDown = q11EdgeS002G028082F00LogY := by
  have hBridge1 : q11EdgeS002G028082F00LogDown = N3.frac (71990319239) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((71990319239 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (3270842503 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS002G028082F00LogDown - (1 : Rat)) = N3.frac (3270842503) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((71990319239 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (140709795975 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS002G028082F00LogDown + (1 : Rat)) = N3.frac (140709795975) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (140709795975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (140709795975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3270842503 : Int) * 68719476736 * (140709795975 : Int) = (3270842503 : Int) * 68719476736 * (140709795975 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G028082F00LogDown - (1 : Rat)) / (q11EdgeS002G028082F00LogDown + (1 : Rat))) = N3.frac (3270842503) (140709795975) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G028082F00LogDown = ((q11EdgeS002G028082F00LogDown - (1 : Rat)) / (q11EdgeS002G028082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G028082F00LogDown = N3.frac (3270842503) (140709795975) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G028082F00LogY = N3.frac (3270842503) (140709795975) := rfl
  have hInt23 : (140709795975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (140709795975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3270842503 : Int) * 140709795975 = (3270842503 : Int) * 140709795975 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G028082F00LogDown = q11EdgeS002G028082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G028082F00LogH0 : Rat := ((33474512394028210653449378460630834206172733820119911426650581825150721910065792836903259570238010131141957145924 : Rat) / 33468482270694471980573224440912993370636151654600569680624430247189879659349990604851007854489289379119873046875)
def q11EdgeS002G028082F00LogH1 : Rat := ((563646649434775287798309627540145770514702476390941165134857391661669502664815318635221561 : Rat) / 1690391700552923049698833177317644558185226753865048297523770996289491890902540740966796875)
def q11EdgeS002G028082F00LogH2 : Rat := ((17081906457279405916788048985538748505053364957971359826911486915104 : Rat) / 85376566471919416230899755053629848415195045342034241670549560546875)
def q11EdgeS002G028082F00LogH3 : Rat := ((616274986358360951041614717355960066459900081 : Rat) / 4312111861499206695491376264377325075254296875)
def q11EdgeS002G028082F00LogH4 : Rat := ((24209777690300252216884 : Rat) / 217791713516587388206875)
def q11EdgeS002G028082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G028082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G028082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G028082F00LogP1 : Rat := ((10698410679431305009 : Rat) / 19799246683326126200625)
def q11EdgeS002G028082F00LogP2 : Rat := ((114455991065769797269569606232788490081 : Rat) / 392010169227200608681034205852484097750390625)
def q11EdgeS002G028082F00LogP3 : Rat := ((1224497197142925632721154279057969236673215270808482115729 : Rat) / 7761506042901765111899977732148168037745004122003112879140869140625)
def q11EdgeS002G028082F00LogP4 : Rat := ((13100173890847575653041033082587452282497690619628406273130637286191835386561 : Rat) / 153671972777538459063530288847058596198656977624095299774888272389953808263867340087890625)
def q11EdgeS002G028082F00LogP5 : Rat := ((140151040256250854345648165790608932101530896967860405679389446048958576915091000622046210584049 : Rat) / 3042589297335861089143020403719363033694195604963688152784039113380898150849999145895546168589935398101806640625)
def q11EdgeS002G028082F00LogP6 : Rat := ((1499393385810880882313437531110820548364956137944937656332153404792365512239703530768685338402983295113640149201441 : Rat) / 60240976054000616493766146852506907089244469052854242865218164639303791820965985132312023878663046753122990970699043333530426025390625)
theorem q11EdgeS002G028082F00LogH6_exact : hsum (q11EdgeS002G028082F00LogY ^ 2) 6 0 = q11EdgeS002G028082F00LogH6 := by
  have hBridge1 : q11EdgeS002G028082F00LogY = N3.frac (3270842503) (140709795975) := rfl
  have hInt2 : (140709795975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (140709795975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19799246683326126200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3270842503 : Int) * (3270842503 : Int) * (19799246683326126200625 : Int) = (10698410679431305009 : Int) * 140709795975 * 140709795975 := rfl
  have hBridge6 : (q11EdgeS002G028082F00LogY * q11EdgeS002G028082F00LogY) = N3.frac (10698410679431305009) (19799246683326126200625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082F00LogY ^ 2) = (q11EdgeS002G028082F00LogY * q11EdgeS002G028082F00LogY) := pow_two q11EdgeS002G028082F00LogY
  have hBridge8 : (q11EdgeS002G028082F00LogY ^ 2) = N3.frac (10698410679431305009) (19799246683326126200625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G028082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G028082F00LogH5_exact : hsum (q11EdgeS002G028082F00LogY ^ 2) 5 1 = q11EdgeS002G028082F00LogH5 := by
  have hBridge1 : q11EdgeS002G028082F00LogY = N3.frac (3270842503) (140709795975) := rfl
  have hInt2 : (140709795975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (140709795975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19799246683326126200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3270842503 : Int) * (3270842503 : Int) * (19799246683326126200625 : Int) = (10698410679431305009 : Int) * 140709795975 * 140709795975 := rfl
  have hBridge6 : (q11EdgeS002G028082F00LogY * q11EdgeS002G028082F00LogY) = N3.frac (10698410679431305009) (19799246683326126200625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082F00LogY ^ 2) = (q11EdgeS002G028082F00LogY * q11EdgeS002G028082F00LogY) := pow_two q11EdgeS002G028082F00LogY
  have hBridge8 : (q11EdgeS002G028082F00LogY ^ 2) = N3.frac (10698410679431305009) (19799246683326126200625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (19799246683326126200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10698410679431305009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 19799246683326126200625 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G028082F00LogY ^ 2) * q11EdgeS002G028082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G028082F00LogY ^ 2) * q11EdgeS002G028082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G028082F00LogY ^ 2) * q11EdgeS002G028082F00LogH6)) = q11EdgeS002G028082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082F00LogY ^ 2) 5 0 q11EdgeS002G028082F00LogH6 q11EdgeS002G028082F00LogH5 q11EdgeS002G028082F00LogH6_exact hBridge32
theorem q11EdgeS002G028082F00LogH4_exact : hsum (q11EdgeS002G028082F00LogY ^ 2) 4 2 = q11EdgeS002G028082F00LogH4 := by
  have hBridge1 : q11EdgeS002G028082F00LogY = N3.frac (3270842503) (140709795975) := rfl
  have hInt2 : (140709795975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (140709795975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19799246683326126200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3270842503 : Int) * (3270842503 : Int) * (19799246683326126200625 : Int) = (10698410679431305009 : Int) * 140709795975 * 140709795975 := rfl
  have hBridge6 : (q11EdgeS002G028082F00LogY * q11EdgeS002G028082F00LogY) = N3.frac (10698410679431305009) (19799246683326126200625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082F00LogY ^ 2) = (q11EdgeS002G028082F00LogY * q11EdgeS002G028082F00LogY) := pow_two q11EdgeS002G028082F00LogY
  have hBridge8 : (q11EdgeS002G028082F00LogY ^ 2) = N3.frac (10698410679431305009) (19799246683326126200625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082F00LogH4 = N3.frac (24209777690300252216884) (217791713516587388206875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (19799246683326126200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (217791713516587388206875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10698410679431305009 : Int) * (1 : Int) * (217791713516587388206875 : Int) = (10698410679431305009 : Int) * 19799246683326126200625 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G028082F00LogY ^ 2) * q11EdgeS002G028082F00LogH5) = N3.frac (10698410679431305009) (217791713516587388206875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (217791713516587388206875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (217791713516587388206875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 217791713516587388206875 + (10698410679431305009 : Int) * 9) * (217791713516587388206875 : Int) = (24209777690300252216884 : Int) * 9 * 217791713516587388206875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G028082F00LogY ^ 2) * q11EdgeS002G028082F00LogH5)) = N3.frac (24209777690300252216884) (217791713516587388206875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (217791713516587388206875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (217791713516587388206875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (24209777690300252216884 : Int) * 217791713516587388206875 = (24209777690300252216884 : Int) * 217791713516587388206875 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G028082F00LogY ^ 2) * q11EdgeS002G028082F00LogH5)) = q11EdgeS002G028082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082F00LogY ^ 2) 4 1 q11EdgeS002G028082F00LogH5 q11EdgeS002G028082F00LogH4 q11EdgeS002G028082F00LogH5_exact hBridge32
theorem q11EdgeS002G028082F00LogH3_exact : hsum (q11EdgeS002G028082F00LogY ^ 2) 3 3 = q11EdgeS002G028082F00LogH3 := by
  have hBridge1 : q11EdgeS002G028082F00LogY = N3.frac (3270842503) (140709795975) := rfl
  have hInt2 : (140709795975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (140709795975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19799246683326126200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3270842503 : Int) * (3270842503 : Int) * (19799246683326126200625 : Int) = (10698410679431305009 : Int) * 140709795975 * 140709795975 := rfl
  have hBridge6 : (q11EdgeS002G028082F00LogY * q11EdgeS002G028082F00LogY) = N3.frac (10698410679431305009) (19799246683326126200625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082F00LogY ^ 2) = (q11EdgeS002G028082F00LogY * q11EdgeS002G028082F00LogY) := pow_two q11EdgeS002G028082F00LogY
  have hBridge8 : (q11EdgeS002G028082F00LogY ^ 2) = N3.frac (10698410679431305009) (19799246683326126200625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082F00LogH3 = N3.frac (616274986358360951041614717355960066459900081) (4312111861499206695491376264377325075254296875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082F00LogH4 = N3.frac (24209777690300252216884) (217791713516587388206875) := rfl
  have hInt19 : (19799246683326126200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (217791713516587388206875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4312111861499206695491376264377325075254296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10698410679431305009 : Int) * (24209777690300252216884 : Int) * (4312111861499206695491376264377325075254296875 : Int) = (259006144188565971418108159199341423571956 : Int) * 19799246683326126200625 * 217791713516587388206875 := rfl
  have hBridge23 : ((q11EdgeS002G028082F00LogY ^ 2) * q11EdgeS002G028082F00LogH4) = N3.frac (259006144188565971418108159199341423571956) (4312111861499206695491376264377325075254296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4312111861499206695491376264377325075254296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4312111861499206695491376264377325075254296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4312111861499206695491376264377325075254296875 + (259006144188565971418108159199341423571956 : Int) * 7) * (4312111861499206695491376264377325075254296875 : Int) = (616274986358360951041614717355960066459900081 : Int) * 7 * 4312111861499206695491376264377325075254296875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G028082F00LogY ^ 2) * q11EdgeS002G028082F00LogH4)) = N3.frac (616274986358360951041614717355960066459900081) (4312111861499206695491376264377325075254296875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4312111861499206695491376264377325075254296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4312111861499206695491376264377325075254296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (616274986358360951041614717355960066459900081 : Int) * 4312111861499206695491376264377325075254296875 = (616274986358360951041614717355960066459900081 : Int) * 4312111861499206695491376264377325075254296875 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G028082F00LogY ^ 2) * q11EdgeS002G028082F00LogH4)) = q11EdgeS002G028082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082F00LogY ^ 2) 3 2 q11EdgeS002G028082F00LogH4 q11EdgeS002G028082F00LogH3 q11EdgeS002G028082F00LogH4_exact hBridge32
theorem q11EdgeS002G028082F00LogH2_exact : hsum (q11EdgeS002G028082F00LogY ^ 2) 2 4 = q11EdgeS002G028082F00LogH2 := by
  have hBridge1 : q11EdgeS002G028082F00LogY = N3.frac (3270842503) (140709795975) := rfl
  have hInt2 : (140709795975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (140709795975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19799246683326126200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3270842503 : Int) * (3270842503 : Int) * (19799246683326126200625 : Int) = (10698410679431305009 : Int) * 140709795975 * 140709795975 := rfl
  have hBridge6 : (q11EdgeS002G028082F00LogY * q11EdgeS002G028082F00LogY) = N3.frac (10698410679431305009) (19799246683326126200625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082F00LogY ^ 2) = (q11EdgeS002G028082F00LogY * q11EdgeS002G028082F00LogY) := pow_two q11EdgeS002G028082F00LogY
  have hBridge8 : (q11EdgeS002G028082F00LogY ^ 2) = N3.frac (10698410679431305009) (19799246683326126200625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082F00LogH2 = N3.frac (17081906457279405916788048985538748505053364957971359826911486915104) (85376566471919416230899755053629848415195045342034241670549560546875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082F00LogH3 = N3.frac (616274986358360951041614717355960066459900081) (4312111861499206695491376264377325075254296875) := rfl
  have hInt19 : (19799246683326126200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4312111861499206695491376264377325075254296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (85376566471919416230899755053629848415195045342034241670549560546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10698410679431305009 : Int) * (616274986358360951041614717355960066459900081 : Int) * (85376566471919416230899755053629848415195045342034241670549560546875 : Int) = (6593162895522670608097974812778822014355889564511492801574805729 : Int) * 19799246683326126200625 * 4312111861499206695491376264377325075254296875 := rfl
  have hBridge23 : ((q11EdgeS002G028082F00LogY ^ 2) * q11EdgeS002G028082F00LogH3) = N3.frac (6593162895522670608097974812778822014355889564511492801574805729) (85376566471919416230899755053629848415195045342034241670549560546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (85376566471919416230899755053629848415195045342034241670549560546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (85376566471919416230899755053629848415195045342034241670549560546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 85376566471919416230899755053629848415195045342034241670549560546875 + (6593162895522670608097974812778822014355889564511492801574805729 : Int) * 5) * (85376566471919416230899755053629848415195045342034241670549560546875 : Int) = (17081906457279405916788048985538748505053364957971359826911486915104 : Int) * 5 * 85376566471919416230899755053629848415195045342034241670549560546875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G028082F00LogY ^ 2) * q11EdgeS002G028082F00LogH3)) = N3.frac (17081906457279405916788048985538748505053364957971359826911486915104) (85376566471919416230899755053629848415195045342034241670549560546875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (85376566471919416230899755053629848415195045342034241670549560546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (85376566471919416230899755053629848415195045342034241670549560546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17081906457279405916788048985538748505053364957971359826911486915104 : Int) * 85376566471919416230899755053629848415195045342034241670549560546875 = (17081906457279405916788048985538748505053364957971359826911486915104 : Int) * 85376566471919416230899755053629848415195045342034241670549560546875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G028082F00LogY ^ 2) * q11EdgeS002G028082F00LogH3)) = q11EdgeS002G028082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082F00LogY ^ 2) 2 3 q11EdgeS002G028082F00LogH3 q11EdgeS002G028082F00LogH2 q11EdgeS002G028082F00LogH3_exact hBridge32
theorem q11EdgeS002G028082F00LogH1_exact : hsum (q11EdgeS002G028082F00LogY ^ 2) 1 5 = q11EdgeS002G028082F00LogH1 := by
  have hBridge1 : q11EdgeS002G028082F00LogY = N3.frac (3270842503) (140709795975) := rfl
  have hInt2 : (140709795975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (140709795975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19799246683326126200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3270842503 : Int) * (3270842503 : Int) * (19799246683326126200625 : Int) = (10698410679431305009 : Int) * 140709795975 * 140709795975 := rfl
  have hBridge6 : (q11EdgeS002G028082F00LogY * q11EdgeS002G028082F00LogY) = N3.frac (10698410679431305009) (19799246683326126200625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082F00LogY ^ 2) = (q11EdgeS002G028082F00LogY * q11EdgeS002G028082F00LogY) := pow_two q11EdgeS002G028082F00LogY
  have hBridge8 : (q11EdgeS002G028082F00LogY ^ 2) = N3.frac (10698410679431305009) (19799246683326126200625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082F00LogH1 = N3.frac (563646649434775287798309627540145770514702476390941165134857391661669502664815318635221561) (1690391700552923049698833177317644558185226753865048297523770996289491890902540740966796875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082F00LogH2 = N3.frac (17081906457279405916788048985538748505053364957971359826911486915104) (85376566471919416230899755053629848415195045342034241670549560546875) := rfl
  have hInt19 : (19799246683326126200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (85376566471919416230899755053629848415195045342034241670549560546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1690391700552923049698833177317644558185226753865048297523770996289491890902540740966796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10698410679431305009 : Int) * (17081906457279405916788048985538748505053364957971359826911486915104 : Int) * (1690391700552923049698833177317644558185226753865048297523770996289491890902540740966796875 : Int) = (182749250467604565365235100930917786293558435925065960267059565172205697301738312955936 : Int) * 19799246683326126200625 * 85376566471919416230899755053629848415195045342034241670549560546875 := rfl
  have hBridge23 : ((q11EdgeS002G028082F00LogY ^ 2) * q11EdgeS002G028082F00LogH2) = N3.frac (182749250467604565365235100930917786293558435925065960267059565172205697301738312955936) (1690391700552923049698833177317644558185226753865048297523770996289491890902540740966796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1690391700552923049698833177317644558185226753865048297523770996289491890902540740966796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1690391700552923049698833177317644558185226753865048297523770996289491890902540740966796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1690391700552923049698833177317644558185226753865048297523770996289491890902540740966796875 + (182749250467604565365235100930917786293558435925065960267059565172205697301738312955936 : Int) * 3) * (1690391700552923049698833177317644558185226753865048297523770996289491890902540740966796875 : Int) = (563646649434775287798309627540145770514702476390941165134857391661669502664815318635221561 : Int) * 3 * 1690391700552923049698833177317644558185226753865048297523770996289491890902540740966796875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G028082F00LogY ^ 2) * q11EdgeS002G028082F00LogH2)) = N3.frac (563646649434775287798309627540145770514702476390941165134857391661669502664815318635221561) (1690391700552923049698833177317644558185226753865048297523770996289491890902540740966796875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1690391700552923049698833177317644558185226753865048297523770996289491890902540740966796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1690391700552923049698833177317644558185226753865048297523770996289491890902540740966796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (563646649434775287798309627540145770514702476390941165134857391661669502664815318635221561 : Int) * 1690391700552923049698833177317644558185226753865048297523770996289491890902540740966796875 = (563646649434775287798309627540145770514702476390941165134857391661669502664815318635221561 : Int) * 1690391700552923049698833177317644558185226753865048297523770996289491890902540740966796875 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G028082F00LogY ^ 2) * q11EdgeS002G028082F00LogH2)) = q11EdgeS002G028082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082F00LogY ^ 2) 1 4 q11EdgeS002G028082F00LogH2 q11EdgeS002G028082F00LogH1 q11EdgeS002G028082F00LogH2_exact hBridge32
theorem q11EdgeS002G028082F00LogH0_exact : hsum (q11EdgeS002G028082F00LogY ^ 2) 0 6 = q11EdgeS002G028082F00LogH0 := by
  have hBridge1 : q11EdgeS002G028082F00LogY = N3.frac (3270842503) (140709795975) := rfl
  have hInt2 : (140709795975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (140709795975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19799246683326126200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3270842503 : Int) * (3270842503 : Int) * (19799246683326126200625 : Int) = (10698410679431305009 : Int) * 140709795975 * 140709795975 := rfl
  have hBridge6 : (q11EdgeS002G028082F00LogY * q11EdgeS002G028082F00LogY) = N3.frac (10698410679431305009) (19799246683326126200625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082F00LogY ^ 2) = (q11EdgeS002G028082F00LogY * q11EdgeS002G028082F00LogY) := pow_two q11EdgeS002G028082F00LogY
  have hBridge8 : (q11EdgeS002G028082F00LogY ^ 2) = N3.frac (10698410679431305009) (19799246683326126200625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082F00LogH0 = N3.frac (33474512394028210653449378460630834206172733820119911426650581825150721910065792836903259570238010131141957145924) (33468482270694471980573224440912993370636151654600569680624430247189879659349990604851007854489289379119873046875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082F00LogH1 = N3.frac (563646649434775287798309627540145770514702476390941165134857391661669502664815318635221561) (1690391700552923049698833177317644558185226753865048297523770996289491890902540740966796875) := rfl
  have hInt19 : (19799246683326126200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1690391700552923049698833177317644558185226753865048297523770996289491890902540740966796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33468482270694471980573224440912993370636151654600569680624430247189879659349990604851007854489289379119873046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10698410679431305009 : Int) * (563646649434775287798309627540145770514702476390941165134857391661669502664815318635221561 : Int) * (33468482270694471980573224440912993370636151654600569680624430247189879659349990604851007854489289379119873046875 : Int) = (6030123333738672876154019717840835536582165519341746026151577960842250715802232052251715748720752022084099049 : Int) * 19799246683326126200625 * 1690391700552923049698833177317644558185226753865048297523770996289491890902540740966796875 := rfl
  have hBridge23 : ((q11EdgeS002G028082F00LogY ^ 2) * q11EdgeS002G028082F00LogH1) = N3.frac (6030123333738672876154019717840835536582165519341746026151577960842250715802232052251715748720752022084099049) (33468482270694471980573224440912993370636151654600569680624430247189879659349990604851007854489289379119873046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33468482270694471980573224440912993370636151654600569680624430247189879659349990604851007854489289379119873046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (33468482270694471980573224440912993370636151654600569680624430247189879659349990604851007854489289379119873046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 33468482270694471980573224440912993370636151654600569680624430247189879659349990604851007854489289379119873046875 + (6030123333738672876154019717840835536582165519341746026151577960842250715802232052251715748720752022084099049 : Int) * 1) * (33468482270694471980573224440912993370636151654600569680624430247189879659349990604851007854489289379119873046875 : Int) = (33474512394028210653449378460630834206172733820119911426650581825150721910065792836903259570238010131141957145924 : Int) * 1 * 33468482270694471980573224440912993370636151654600569680624430247189879659349990604851007854489289379119873046875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G028082F00LogY ^ 2) * q11EdgeS002G028082F00LogH1)) = N3.frac (33474512394028210653449378460630834206172733820119911426650581825150721910065792836903259570238010131141957145924) (33468482270694471980573224440912993370636151654600569680624430247189879659349990604851007854489289379119873046875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33468482270694471980573224440912993370636151654600569680624430247189879659349990604851007854489289379119873046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33468482270694471980573224440912993370636151654600569680624430247189879659349990604851007854489289379119873046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (33474512394028210653449378460630834206172733820119911426650581825150721910065792836903259570238010131141957145924 : Int) * 33468482270694471980573224440912993370636151654600569680624430247189879659349990604851007854489289379119873046875 = (33474512394028210653449378460630834206172733820119911426650581825150721910065792836903259570238010131141957145924 : Int) * 33468482270694471980573224440912993370636151654600569680624430247189879659349990604851007854489289379119873046875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G028082F00LogY ^ 2) * q11EdgeS002G028082F00LogH1)) = q11EdgeS002G028082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082F00LogY ^ 2) 0 5 q11EdgeS002G028082F00LogH1 q11EdgeS002G028082F00LogH0 q11EdgeS002G028082F00LogH1_exact hBridge32
theorem q11EdgeS002G028082F00LogP0_exact : (q11EdgeS002G028082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G028082F00LogP0 := by
  have hBridge1 : q11EdgeS002G028082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G028082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G028082F00LogP1_exact : (q11EdgeS002G028082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G028082F00LogP1 := by
  have hBridge1 : q11EdgeS002G028082F00LogP1 = N3.frac (10698410679431305009) (19799246683326126200625) := rfl
  have hBridge2 : q11EdgeS002G028082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G028082F00LogY = N3.frac (3270842503) (140709795975) := rfl
  have hInt4 : (140709795975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (140709795975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19799246683326126200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3270842503 : Int) * (3270842503 : Int) * (19799246683326126200625 : Int) = (10698410679431305009 : Int) * 140709795975 * 140709795975 := rfl
  have hBridge8 : (q11EdgeS002G028082F00LogY * q11EdgeS002G028082F00LogY) = N3.frac (10698410679431305009) (19799246683326126200625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082F00LogY ^ 2) = (q11EdgeS002G028082F00LogY * q11EdgeS002G028082F00LogY) := pow_two q11EdgeS002G028082F00LogY
  have hBridge10 : (q11EdgeS002G028082F00LogY ^ 2) = N3.frac (10698410679431305009) (19799246683326126200625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19799246683326126200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19799246683326126200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (10698410679431305009 : Int) * (19799246683326126200625 : Int) = (10698410679431305009 : Int) * 1 * 19799246683326126200625 := rfl
  have hBridge15 : (q11EdgeS002G028082F00LogP0 * (q11EdgeS002G028082F00LogY ^ 2)) = N3.frac (10698410679431305009) (19799246683326126200625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19799246683326126200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19799246683326126200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10698410679431305009 : Int) * 19799246683326126200625 = (10698410679431305009 : Int) * 19799246683326126200625 := rfl
  have hBridge19 : (q11EdgeS002G028082F00LogP0 * (q11EdgeS002G028082F00LogY ^ 2)) = q11EdgeS002G028082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082F00LogY ^ 2) 0 q11EdgeS002G028082F00LogP0 q11EdgeS002G028082F00LogP1 q11EdgeS002G028082F00LogP0_exact hBridge19
theorem q11EdgeS002G028082F00LogP2_exact : (q11EdgeS002G028082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G028082F00LogP2 := by
  have hBridge1 : q11EdgeS002G028082F00LogP2 = N3.frac (114455991065769797269569606232788490081) (392010169227200608681034205852484097750390625) := rfl
  have hBridge2 : q11EdgeS002G028082F00LogP1 = N3.frac (10698410679431305009) (19799246683326126200625) := rfl
  have hBridge3 : q11EdgeS002G028082F00LogY = N3.frac (3270842503) (140709795975) := rfl
  have hInt4 : (140709795975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (140709795975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19799246683326126200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3270842503 : Int) * (3270842503 : Int) * (19799246683326126200625 : Int) = (10698410679431305009 : Int) * 140709795975 * 140709795975 := rfl
  have hBridge8 : (q11EdgeS002G028082F00LogY * q11EdgeS002G028082F00LogY) = N3.frac (10698410679431305009) (19799246683326126200625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082F00LogY ^ 2) = (q11EdgeS002G028082F00LogY * q11EdgeS002G028082F00LogY) := pow_two q11EdgeS002G028082F00LogY
  have hBridge10 : (q11EdgeS002G028082F00LogY ^ 2) = N3.frac (10698410679431305009) (19799246683326126200625) := hBridge9.trans hBridge8
  have hInt11 : (19799246683326126200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19799246683326126200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (392010169227200608681034205852484097750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10698410679431305009 : Int) * (10698410679431305009 : Int) * (392010169227200608681034205852484097750390625 : Int) = (114455991065769797269569606232788490081 : Int) * 19799246683326126200625 * 19799246683326126200625 := rfl
  have hBridge15 : (q11EdgeS002G028082F00LogP1 * (q11EdgeS002G028082F00LogY ^ 2)) = N3.frac (114455991065769797269569606232788490081) (392010169227200608681034205852484097750390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (392010169227200608681034205852484097750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (392010169227200608681034205852484097750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (114455991065769797269569606232788490081 : Int) * 392010169227200608681034205852484097750390625 = (114455991065769797269569606232788490081 : Int) * 392010169227200608681034205852484097750390625 := rfl
  have hBridge19 : (q11EdgeS002G028082F00LogP1 * (q11EdgeS002G028082F00LogY ^ 2)) = q11EdgeS002G028082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082F00LogY ^ 2) 1 q11EdgeS002G028082F00LogP1 q11EdgeS002G028082F00LogP2 q11EdgeS002G028082F00LogP1_exact hBridge19
theorem q11EdgeS002G028082F00LogP3_exact : (q11EdgeS002G028082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G028082F00LogP3 := by
  have hBridge1 : q11EdgeS002G028082F00LogP3 = N3.frac (1224497197142925632721154279057969236673215270808482115729) (7761506042901765111899977732148168037745004122003112879140869140625) := rfl
  have hBridge2 : q11EdgeS002G028082F00LogP2 = N3.frac (114455991065769797269569606232788490081) (392010169227200608681034205852484097750390625) := rfl
  have hBridge3 : q11EdgeS002G028082F00LogY = N3.frac (3270842503) (140709795975) := rfl
  have hInt4 : (140709795975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (140709795975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19799246683326126200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3270842503 : Int) * (3270842503 : Int) * (19799246683326126200625 : Int) = (10698410679431305009 : Int) * 140709795975 * 140709795975 := rfl
  have hBridge8 : (q11EdgeS002G028082F00LogY * q11EdgeS002G028082F00LogY) = N3.frac (10698410679431305009) (19799246683326126200625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082F00LogY ^ 2) = (q11EdgeS002G028082F00LogY * q11EdgeS002G028082F00LogY) := pow_two q11EdgeS002G028082F00LogY
  have hBridge10 : (q11EdgeS002G028082F00LogY ^ 2) = N3.frac (10698410679431305009) (19799246683326126200625) := hBridge9.trans hBridge8
  have hInt11 : (392010169227200608681034205852484097750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19799246683326126200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7761506042901765111899977732148168037745004122003112879140869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (114455991065769797269569606232788490081 : Int) * (10698410679431305009 : Int) * (7761506042901765111899977732148168037745004122003112879140869140625 : Int) = (1224497197142925632721154279057969236673215270808482115729 : Int) * 392010169227200608681034205852484097750390625 * 19799246683326126200625 := rfl
  have hBridge15 : (q11EdgeS002G028082F00LogP2 * (q11EdgeS002G028082F00LogY ^ 2)) = N3.frac (1224497197142925632721154279057969236673215270808482115729) (7761506042901765111899977732148168037745004122003112879140869140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7761506042901765111899977732148168037745004122003112879140869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7761506042901765111899977732148168037745004122003112879140869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1224497197142925632721154279057969236673215270808482115729 : Int) * 7761506042901765111899977732148168037745004122003112879140869140625 = (1224497197142925632721154279057969236673215270808482115729 : Int) * 7761506042901765111899977732148168037745004122003112879140869140625 := rfl
  have hBridge19 : (q11EdgeS002G028082F00LogP2 * (q11EdgeS002G028082F00LogY ^ 2)) = q11EdgeS002G028082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082F00LogY ^ 2) 2 q11EdgeS002G028082F00LogP2 q11EdgeS002G028082F00LogP3 q11EdgeS002G028082F00LogP2_exact hBridge19
theorem q11EdgeS002G028082F00LogP4_exact : (q11EdgeS002G028082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G028082F00LogP4 := by
  have hBridge1 : q11EdgeS002G028082F00LogP4 = N3.frac (13100173890847575653041033082587452282497690619628406273130637286191835386561) (153671972777538459063530288847058596198656977624095299774888272389953808263867340087890625) := rfl
  have hBridge2 : q11EdgeS002G028082F00LogP3 = N3.frac (1224497197142925632721154279057969236673215270808482115729) (7761506042901765111899977732148168037745004122003112879140869140625) := rfl
  have hBridge3 : q11EdgeS002G028082F00LogY = N3.frac (3270842503) (140709795975) := rfl
  have hInt4 : (140709795975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (140709795975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19799246683326126200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3270842503 : Int) * (3270842503 : Int) * (19799246683326126200625 : Int) = (10698410679431305009 : Int) * 140709795975 * 140709795975 := rfl
  have hBridge8 : (q11EdgeS002G028082F00LogY * q11EdgeS002G028082F00LogY) = N3.frac (10698410679431305009) (19799246683326126200625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082F00LogY ^ 2) = (q11EdgeS002G028082F00LogY * q11EdgeS002G028082F00LogY) := pow_two q11EdgeS002G028082F00LogY
  have hBridge10 : (q11EdgeS002G028082F00LogY ^ 2) = N3.frac (10698410679431305009) (19799246683326126200625) := hBridge9.trans hBridge8
  have hInt11 : (7761506042901765111899977732148168037745004122003112879140869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19799246683326126200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (153671972777538459063530288847058596198656977624095299774888272389953808263867340087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1224497197142925632721154279057969236673215270808482115729 : Int) * (10698410679431305009 : Int) * (153671972777538459063530288847058596198656977624095299774888272389953808263867340087890625 : Int) = (13100173890847575653041033082587452282497690619628406273130637286191835386561 : Int) * 7761506042901765111899977732148168037745004122003112879140869140625 * 19799246683326126200625 := rfl
  have hBridge15 : (q11EdgeS002G028082F00LogP3 * (q11EdgeS002G028082F00LogY ^ 2)) = N3.frac (13100173890847575653041033082587452282497690619628406273130637286191835386561) (153671972777538459063530288847058596198656977624095299774888272389953808263867340087890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (153671972777538459063530288847058596198656977624095299774888272389953808263867340087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (153671972777538459063530288847058596198656977624095299774888272389953808263867340087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13100173890847575653041033082587452282497690619628406273130637286191835386561 : Int) * 153671972777538459063530288847058596198656977624095299774888272389953808263867340087890625 = (13100173890847575653041033082587452282497690619628406273130637286191835386561 : Int) * 153671972777538459063530288847058596198656977624095299774888272389953808263867340087890625 := rfl
  have hBridge19 : (q11EdgeS002G028082F00LogP3 * (q11EdgeS002G028082F00LogY ^ 2)) = q11EdgeS002G028082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082F00LogY ^ 2) 3 q11EdgeS002G028082F00LogP3 q11EdgeS002G028082F00LogP4 q11EdgeS002G028082F00LogP3_exact hBridge19
theorem q11EdgeS002G028082F00LogP5_exact : (q11EdgeS002G028082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G028082F00LogP5 := by
  have hBridge1 : q11EdgeS002G028082F00LogP5 = N3.frac (140151040256250854345648165790608932101530896967860405679389446048958576915091000622046210584049) (3042589297335861089143020403719363033694195604963688152784039113380898150849999145895546168589935398101806640625) := rfl
  have hBridge2 : q11EdgeS002G028082F00LogP4 = N3.frac (13100173890847575653041033082587452282497690619628406273130637286191835386561) (153671972777538459063530288847058596198656977624095299774888272389953808263867340087890625) := rfl
  have hBridge3 : q11EdgeS002G028082F00LogY = N3.frac (3270842503) (140709795975) := rfl
  have hInt4 : (140709795975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (140709795975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19799246683326126200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3270842503 : Int) * (3270842503 : Int) * (19799246683326126200625 : Int) = (10698410679431305009 : Int) * 140709795975 * 140709795975 := rfl
  have hBridge8 : (q11EdgeS002G028082F00LogY * q11EdgeS002G028082F00LogY) = N3.frac (10698410679431305009) (19799246683326126200625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082F00LogY ^ 2) = (q11EdgeS002G028082F00LogY * q11EdgeS002G028082F00LogY) := pow_two q11EdgeS002G028082F00LogY
  have hBridge10 : (q11EdgeS002G028082F00LogY ^ 2) = N3.frac (10698410679431305009) (19799246683326126200625) := hBridge9.trans hBridge8
  have hInt11 : (153671972777538459063530288847058596198656977624095299774888272389953808263867340087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19799246683326126200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3042589297335861089143020403719363033694195604963688152784039113380898150849999145895546168589935398101806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13100173890847575653041033082587452282497690619628406273130637286191835386561 : Int) * (10698410679431305009 : Int) * (3042589297335861089143020403719363033694195604963688152784039113380898150849999145895546168589935398101806640625 : Int) = (140151040256250854345648165790608932101530896967860405679389446048958576915091000622046210584049 : Int) * 153671972777538459063530288847058596198656977624095299774888272389953808263867340087890625 * 19799246683326126200625 := rfl
  have hBridge15 : (q11EdgeS002G028082F00LogP4 * (q11EdgeS002G028082F00LogY ^ 2)) = N3.frac (140151040256250854345648165790608932101530896967860405679389446048958576915091000622046210584049) (3042589297335861089143020403719363033694195604963688152784039113380898150849999145895546168589935398101806640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3042589297335861089143020403719363033694195604963688152784039113380898150849999145895546168589935398101806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3042589297335861089143020403719363033694195604963688152784039113380898150849999145895546168589935398101806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (140151040256250854345648165790608932101530896967860405679389446048958576915091000622046210584049 : Int) * 3042589297335861089143020403719363033694195604963688152784039113380898150849999145895546168589935398101806640625 = (140151040256250854345648165790608932101530896967860405679389446048958576915091000622046210584049 : Int) * 3042589297335861089143020403719363033694195604963688152784039113380898150849999145895546168589935398101806640625 := rfl
  have hBridge19 : (q11EdgeS002G028082F00LogP4 * (q11EdgeS002G028082F00LogY ^ 2)) = q11EdgeS002G028082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082F00LogY ^ 2) 4 q11EdgeS002G028082F00LogP4 q11EdgeS002G028082F00LogP5 q11EdgeS002G028082F00LogP4_exact hBridge19
theorem q11EdgeS002G028082F00LogP6_exact : (q11EdgeS002G028082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G028082F00LogP6 := by
  have hBridge1 : q11EdgeS002G028082F00LogP6 = N3.frac (1499393385810880882313437531110820548364956137944937656332153404792365512239703530768685338402983295113640149201441) (60240976054000616493766146852506907089244469052854242865218164639303791820965985132312023878663046753122990970699043333530426025390625) := rfl
  have hBridge2 : q11EdgeS002G028082F00LogP5 = N3.frac (140151040256250854345648165790608932101530896967860405679389446048958576915091000622046210584049) (3042589297335861089143020403719363033694195604963688152784039113380898150849999145895546168589935398101806640625) := rfl
  have hBridge3 : q11EdgeS002G028082F00LogY = N3.frac (3270842503) (140709795975) := rfl
  have hInt4 : (140709795975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (140709795975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19799246683326126200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3270842503 : Int) * (3270842503 : Int) * (19799246683326126200625 : Int) = (10698410679431305009 : Int) * 140709795975 * 140709795975 := rfl
  have hBridge8 : (q11EdgeS002G028082F00LogY * q11EdgeS002G028082F00LogY) = N3.frac (10698410679431305009) (19799246683326126200625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082F00LogY ^ 2) = (q11EdgeS002G028082F00LogY * q11EdgeS002G028082F00LogY) := pow_two q11EdgeS002G028082F00LogY
  have hBridge10 : (q11EdgeS002G028082F00LogY ^ 2) = N3.frac (10698410679431305009) (19799246683326126200625) := hBridge9.trans hBridge8
  have hInt11 : (3042589297335861089143020403719363033694195604963688152784039113380898150849999145895546168589935398101806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19799246683326126200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (60240976054000616493766146852506907089244469052854242865218164639303791820965985132312023878663046753122990970699043333530426025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (140151040256250854345648165790608932101530896967860405679389446048958576915091000622046210584049 : Int) * (10698410679431305009 : Int) * (60240976054000616493766146852506907089244469052854242865218164639303791820965985132312023878663046753122990970699043333530426025390625 : Int) = (1499393385810880882313437531110820548364956137944937656332153404792365512239703530768685338402983295113640149201441 : Int) * 3042589297335861089143020403719363033694195604963688152784039113380898150849999145895546168589935398101806640625 * 19799246683326126200625 := rfl
  have hBridge15 : (q11EdgeS002G028082F00LogP5 * (q11EdgeS002G028082F00LogY ^ 2)) = N3.frac (1499393385810880882313437531110820548364956137944937656332153404792365512239703530768685338402983295113640149201441) (60240976054000616493766146852506907089244469052854242865218164639303791820965985132312023878663046753122990970699043333530426025390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (60240976054000616493766146852506907089244469052854242865218164639303791820965985132312023878663046753122990970699043333530426025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (60240976054000616493766146852506907089244469052854242865218164639303791820965985132312023878663046753122990970699043333530426025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1499393385810880882313437531110820548364956137944937656332153404792365512239703530768685338402983295113640149201441 : Int) * 60240976054000616493766146852506907089244469052854242865218164639303791820965985132312023878663046753122990970699043333530426025390625 = (1499393385810880882313437531110820548364956137944937656332153404792365512239703530768685338402983295113640149201441 : Int) * 60240976054000616493766146852506907089244469052854242865218164639303791820965985132312023878663046753122990970699043333530426025390625 := rfl
  have hBridge19 : (q11EdgeS002G028082F00LogP5 * (q11EdgeS002G028082F00LogY ^ 2)) = q11EdgeS002G028082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082F00LogY ^ 2) 5 q11EdgeS002G028082F00LogP5 q11EdgeS002G028082F00LogP6 q11EdgeS002G028082F00LogP5_exact hBridge19
def q11EdgeS002G028082F00LogPositive : QI := ⟨((2337496336467 : Rat) / 1099511627776), ((2337496336469 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G028082F00LogPositive_exact : logPos q11EdgeS002G028082F00LogArgument q11EdgeS002G028082F00LogK = q11EdgeS002G028082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G028082F00LogArgument q11EdgeS002G028082F00LogK q11EdgeS002G028082F00LogDown q11EdgeS002G028082F00LogUp q11EdgeS002G028082F00LogY q11EdgeS002G028082F00LogH0 q11EdgeS002G028082F00LogP6 q11EdgeS002G028082F00LogPositive
    q11EdgeS002G028082F00LogDown_exact q11EdgeS002G028082F00LogUp_exact q11EdgeS002G028082F00LogY_exact q11EdgeS002G028082F00LogH0_exact q11EdgeS002G028082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082F00LogDown = N3.frac (71990319239) (68719476736) := rfl
  have hBridge5 : q11EdgeS002G028082F00LogUp = N3.frac (1151845107825) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G028082F00LogY = N3.frac (3270842503) (140709795975) := rfl
  have hBridge7 : q11EdgeS002G028082F00LogH0 = N3.frac (33474512394028210653449378460630834206172733820119911426650581825150721910065792836903259570238010131141957145924) (33468482270694471980573224440912993370636151654600569680624430247189879659349990604851007854489289379119873046875) := rfl
  have hBridge8 : q11EdgeS002G028082F00LogP6 = N3.frac (1499393385810880882313437531110820548364956137944937656332153404792365512239703530768685338402983295113640149201441) (60240976054000616493766146852506907089244469052854242865218164639303791820965985132312023878663046753122990970699043333530426025390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (71990319239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71990319238 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G028082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (140709795975 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 140709795974 rfl
  have hInt15 : (0 : Int) * 140709795975 ≤ (3270842503 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3270842503 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G028082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (140709795975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33468482270694471980573224440912993370636151654600569680624430247189879659349990604851007854489289379119873046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4709343311902323873946812574628750739908740455278004829879434490682706783951939679126752160478310396358691761493682861328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3270842503 : Int) * (33474512394028210653449378460630834206172733820119911426650581825150721910065792836903259570238010131141957145924 : Int) * (4709343311902323873946812574628750739908740455278004829879434490682706783951939679126752160478310396358691761493682861328125 : Int) = (109489857905587754786339630627964044713896042738553762850884089963382295604576538737336128301575997363083717359492792407772 : Int) * 140709795975 * 33468482270694471980573224440912993370636151654600569680624430247189879659349990604851007854489289379119873046875 := rfl
  have hBridge21 : (q11EdgeS002G028082F00LogY * q11EdgeS002G028082F00LogH0) = N3.frac (109489857905587754786339630627964044713896042738553762850884089963382295604576538737336128301575997363083717359492792407772) (4709343311902323873946812574628750739908740455278004829879434490682706783951939679126752160478310396358691761493682861328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (4709343311902323873946812574628750739908740455278004829879434490682706783951939679126752160478310396358691761493682861328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4709343311902323873946812574628750739908740455278004829879434490682706783951939679126752160478310396358691761493682861328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (109489857905587754786339630627964044713896042738553762850884089963382295604576538737336128301575997363083717359492792407772 : Int) * (4709343311902323873946812574628750739908740455278004829879434490682706783951939679126752160478310396358691761493682861328125 : Int) = (218979715811175509572679261255928089427792085477107525701768179926764591209153077474672256603151994726167434718985584815544 : Int) * 1 * 4709343311902323873946812574628750739908740455278004829879434490682706783951939679126752160478310396358691761493682861328125 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G028082F00LogY * q11EdgeS002G028082F00LogH0)) = N3.frac (218979715811175509572679261255928089427792085477107525701768179926764591209153077474672256603151994726167434718985584815544) (4709343311902323873946812574628750739908740455278004829879434490682706783951939679126752160478310396358691761493682861328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (140709795975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (60240976054000616493766146852506907089244469052854242865218164639303791820965985132312023878663046753122990970699043333530426025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (8476495449893287329362054382978135313805870357324322004977947370260396013171997495382508260006005464403822253568829590588750122487545013427734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3270842503 : Int) * (1499393385810880882313437531110820548364956137944937656332153404792365512239703530768685338402983295113640149201441 : Int) * (8476495449893287329362054382978135313805870357324322004977947370260396013171997495382508260006005464403822253568829590588750122487545013427734375 : Int) = (4904279615027306309740932444792656652797865691721033160016414441911033007344989032557384266281415903656686415055334731646823 : Int) * 140709795975 * 60240976054000616493766146852506907089244469052854242865218164639303791820965985132312023878663046753122990970699043333530426025390625 := rfl
  have hBridge31 : (q11EdgeS002G028082F00LogY * q11EdgeS002G028082F00LogP6) = N3.frac (4904279615027306309740932444792656652797865691721033160016414441911033007344989032557384266281415903656686415055334731646823) (8476495449893287329362054382978135313805870357324322004977947370260396013171997495382508260006005464403822253568829590588750122487545013427734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (140709795975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (140709795975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (19799246683326126200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3270842503 : Int) * (3270842503 : Int) * (19799246683326126200625 : Int) = (10698410679431305009 : Int) * 140709795975 * 140709795975 := rfl
  have hBridge36 : (q11EdgeS002G028082F00LogY * q11EdgeS002G028082F00LogY) = N3.frac (10698410679431305009) (19799246683326126200625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G028082F00LogY ^ 2) = (q11EdgeS002G028082F00LogY * q11EdgeS002G028082F00LogY) := pow_two q11EdgeS002G028082F00LogY
  have hBridge38 : (q11EdgeS002G028082F00LogY ^ 2) = N3.frac (10698410679431305009) (19799246683326126200625) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (19799246683326126200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (19799246683326126200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 19799246683326126200625 - (10698410679431305009 : Int) * 1) * (19799246683326126200625 : Int) = (19788548272646694895616 : Int) * 1 * 19799246683326126200625 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G028082F00LogY ^ 2)) = N3.frac (19788548272646694895616) (19799246683326126200625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (8476495449893287329362054382978135313805870357324322004977947370260396013171997495382508260006005464403822253568829590588750122487545013427734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (19799246683326126200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8471915223640454219098647714693408654147753049425983766364580273514191105061090586968732784450812673617913488317425989058560000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (19788548272646694895616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4904279615027306309740932444792656652797865691721033160016414441911033007344989032557384266281415903656686415055334731646823 : Int) * 19799246683326126200625 * (8471915223640454219098647714693408654147753049425983766364580273514191105061090586968732784450812673617913488317425989058560000000000000000000000 : Int) = (4904279615027306309740932444792656652797865691721033160016414441911033007344989032557384266281415903656686415055334731646823 : Int) * 8476495449893287329362054382978135313805870357324322004977947370260396013171997495382508260006005464403822253568829590588750122487545013427734375 * (19788548272646694895616 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G028082F00LogY * q11EdgeS002G028082F00LogP6) / ((1 : Rat) - (q11EdgeS002G028082F00LogY ^ 2))) = N3.frac (4904279615027306309740932444792656652797865691721033160016414441911033007344989032557384266281415903656686415055334731646823) (8471915223640454219098647714693408654147753049425983766364580273514191105061090586968732784450812673617913488317425989058560000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (8471915223640454219098647714693408654147753049425983766364580273514191105061090586968732784450812673617913488317425989058560000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4235957611820227109549323857346704327073876524712991883182290136757095552530545293484366392225406336808956744158712994529280000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (4904279615027306309740932444792656652797865691721033160016414441911033007344989032557384266281415903656686415055334731646823 : Int) * (4235957611820227109549323857346704327073876524712991883182290136757095552530545293484366392225406336808956744158712994529280000000000000000000000 : Int) = (4904279615027306309740932444792656652797865691721033160016414441911033007344989032557384266281415903656686415055334731646823 : Int) * 1 * 8471915223640454219098647714693408654147753049425983766364580273514191105061090586968732784450812673617913488317425989058560000000000000000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G028082F00LogY * q11EdgeS002G028082F00LogP6) / ((1 : Rat) - (q11EdgeS002G028082F00LogY ^ 2)))) = N3.frac (4904279615027306309740932444792656652797865691721033160016414441911033007344989032557384266281415903656686415055334731646823) (4235957611820227109549323857346704327073876524712991883182290136757095552530545293484366392225406336808956744158712994529280000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS002G028082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS002G028082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G028082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G028082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1151845107825 : Int) * 68719476736 - (71990319239 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge70 : (q11EdgeS002G028082F00LogUp - q11EdgeS002G028082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1151845107824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (71990319239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 68719476736 * (1151845107824 : Int) = (1 : Int) * 1099511627776 * (71990319239 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G028082F00LogUp - q11EdgeS002G028082F00LogDown) / q11EdgeS002G028082F00LogDown) = N3.frac (1) (1151845107824) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (4709343311902323873946812574628750739908740455278004829879434490682706783951939679126752160478310396358691761493682861328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (4235957611820227109549323857346704327073876524712991883182290136757095552530545293484366392225406336808956744158712994529280000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (15531844576674166068347520810271249199270880590614303571668397168109350359278666076109343438159823234966174728581947646607360000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((218979715811175509572679261255928089427792085477107525701768179926764591209153077474672256603151994726167434718985584815544 : Int) * 4235957611820227109549323857346704327073876524712991883182290136757095552530545293484366392225406336808956744158712994529280000000000000000000000 - (4904279615027306309740932444792656652797865691721033160016414441911033007344989032557384266281415903656686415055334731646823 : Int) * 4709343311902323873946812574628750739908740455278004829879434490682706783951939679126752160478310396358691761493682861328125) * (15531844576674166068347520810271249199270880590614303571668397168109350359278666076109343438159823234966174728581947646607360000000000000000000000 : Int) = (722215112843316878765632832189165171435274406151927048801556043317968803111113456326578873611717095357229632599814146968904739312407929599670833 : Int) * 4709343311902323873946812574628750739908740455278004829879434490682706783951939679126752160478310396358691761493682861328125 * 4235957611820227109549323857346704327073876524712991883182290136757095552530545293484366392225406336808956744158712994529280000000000000000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G028082F00LogY * q11EdgeS002G028082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G028082F00LogY * q11EdgeS002G028082F00LogP6) / ((1 : Rat) - (q11EdgeS002G028082F00LogY ^ 2))))) = N3.frac (722215112843316878765632832189165171435274406151927048801556043317968803111113456326578873611717095357229632599814146968904739312407929599670833) (15531844576674166068347520810271249199270880590614303571668397168109350359278666076109343438159823234966174728581947646607360000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G028082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (15531844576674166068347520810271249199270880590614303571668397168109350359278666076109343438159823234966174728581947646607360000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (15531844576674166068347520810271249199270880590614303571668397168109350359278666076109343438159823234966174728581947646607360000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((722215112843316878765632832189165171435274406151927048801556043317968803111113456326578873611717095357229632599814146968904739312407929599670833 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 15531844576674166068347520810271249199270880590614303571668397168109350359278666076109343438159823234966174728581947646607360000000000000000000000) * (15531844576674166068347520810271249199270880590614303571668397168109350359278666076109343438159823234966174728581947646607360000000000000000000000 : Int) = (33019777944494243398053654660875544154067424772409584183227945978534401864261406386228607579789877438218436337314823183203603198906967426128198193 : Int) * 15531844576674166068347520810271249199270880590614303571668397168109350359278666076109343438159823234966174728581947646607360000000000000000000000 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G028082F00LogY * q11EdgeS002G028082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G028082F00LogY * q11EdgeS002G028082F00LogP6) / ((1 : Rat) - (q11EdgeS002G028082F00LogY ^ 2))))) + ((q11EdgeS002G028082F00LogK : Rat) * L2.lo)) = N3.frac (33019777944494243398053654660875544154067424772409584183227945978534401864261406386228607579789877438218436337314823183203603198906967426128198193) (15531844576674166068347520810271249199270880590614303571668397168109350359278666076109343438159823234966174728581947646607360000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (4709343311902323873946812574628750739908740455278004829879434490682706783951939679126752160478310396358691761493682861328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (4235957611820227109549323857346704327073876524712991883182290136757095552530545293484366392225406336808956744158712994529280000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (9319106746004499641008512486162749519562528354368582143001038300865610215567199645665606062895893940979704837149168587964416000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((218979715811175509572679261255928089427792085477107525701768179926764591209153077474672256603151994726167434718985584815544 : Int) * 4235957611820227109549323857346704327073876524712991883182290136757095552530545293484366392225406336808956744158712994529280000000000000000000000 + (4904279615027306309740932444792656652797865691721033160016414441911033007344989032557384266281415903656686415055334731646823 : Int) * 4709343311902323873946812574628750739908740455278004829879434490682706783951939679126752160478310396358691761493682861328125) * (9319106746004499641008512486162749519562528354368582143001038300865610215567199645665606062895893940979704837149168587964416000000000000000000000 : Int) = (433329067705990127280958529619619250624024746448243918553244235034353827770740297340355869399348208957590270331526718157432263813688230579048521 : Int) * 4709343311902323873946812574628750739908740455278004829879434490682706783951939679126752160478310396358691761493682861328125 * 4235957611820227109549323857346704327073876524712991883182290136757095552530545293484366392225406336808956744158712994529280000000000000000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G028082F00LogY * q11EdgeS002G028082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G028082F00LogY * q11EdgeS002G028082F00LogP6) / ((1 : Rat) - (q11EdgeS002G028082F00LogY ^ 2))))) = N3.frac (433329067705990127280958529619619250624024746448243918553244235034353827770740297340355869399348208957590270331526718157432263813688230579048521) (9319106746004499641008512486162749519562528354368582143001038300865610215567199645665606062895893940979704837149168587964416000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (9319106746004499641008512486162749519562528354368582143001038300865610215567199645665606062895893940979704837149168587964416000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1151845107824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (9319106746004499641008512486162749519562528354368582143001038300865610215567199645665606062895893940979704837149168587964416000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((433329067705990127280958529619619250624024746448243918553244235034353827770740297340355869399348208957590270331526718157432263813688230579048521 : Int) * 1151845107824 + (1 : Int) * 9319106746004499641008512486162749519562528354368582143001038300865610215567199645665606062895893940979704837149168587964416000000000000000000000) * (9319106746004499641008512486162749519562528354368582143001038300865610215567199645665606062895893940979704837149168587964416000000000000000000000 : Int) = (433329067714080717485061253053619885204613563955941455465232707567338713674922954280288236822393862704770945079405669597816263813688230579048521 : Int) * 9319106746004499641008512486162749519562528354368582143001038300865610215567199645665606062895893940979704837149168587964416000000000000000000000 * 1151845107824 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G028082F00LogY * q11EdgeS002G028082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G028082F00LogY * q11EdgeS002G028082F00LogP6) / ((1 : Rat) - (q11EdgeS002G028082F00LogY ^ 2))))) + ((q11EdgeS002G028082F00LogUp - q11EdgeS002G028082F00LogDown) / q11EdgeS002G028082F00LogDown)) = N3.frac (433329067714080717485061253053619885204613563955941455465232707567338713674922954280288236822393862704770945079405669597816263813688230579048521) (9319106746004499641008512486162749519562528354368582143001038300865610215567199645665606062895893940979704837149168587964416000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G028082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (9319106746004499641008512486162749519562528354368582143001038300865610215567199645665606062895893940979704837149168587964416000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1863821349200899928201702497232549903912505670873716428600207660173122043113439929133121212579178788195940967429833717592883200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((433329067714080717485061253053619885204613563955941455465232707567338713674922954280288236822393862704770945079405669597816263813688230579048521 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 9319106746004499641008512486162749519562528354368582143001038300865610215567199645665606062895893940979704837149168587964416000000000000000000000) * (1863821349200899928201702497232549903912505670873716428600207660173122043113439929133121212579178788195940967429833717592883200000000000000000000 : Int) = (3962373353340927325817166334100692154741385864233804796935950850752060859358820365424820458235198333471698357219419754632314890816374286852011637 : Int) * 9319106746004499641008512486162749519562528354368582143001038300865610215567199645665606062895893940979704837149168587964416000000000000000000000 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G028082F00LogY * q11EdgeS002G028082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G028082F00LogY * q11EdgeS002G028082F00LogP6) / ((1 : Rat) - (q11EdgeS002G028082F00LogY ^ 2))))) + ((q11EdgeS002G028082F00LogUp - q11EdgeS002G028082F00LogDown) / q11EdgeS002G028082F00LogDown)) + ((q11EdgeS002G028082F00LogK : Rat) * L2.hi)) = N3.frac (3962373353340927325817166334100692154741385864233804796935950850752060859358820365424820458235198333471698357219419754632314890816374286852011637) (1863821349200899928201702497232549903912505670873716428600207660173122043113439929133121212579178788195940967429833717592883200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (15531844576674166068347520810271249199270880590614303571668397168109350359278666076109343438159823234966174728581947646607360000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2337496336467 : Int) * 15531844576674166068347520810271249199270880590614303571668397168109350359278666076109343438159823234966174728581947646607360000000000000000000000 ≤ (33019777944494243398053654660875544154067424772409584183227945978534401864261406386228607579789877438218436337314823183203603198906967426128198193 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2223267730824323753950426353144514654536415300790765493829358927355762041033590105407162381351847969147949201519234060003338690024228439371808768 rfl
  have hInt114 : (33019777944494243398053654660875544154067424772409584183227945978534401864261406386228607579789877438218436337314823183203603198906967426128198193 : Int) * 1099511627776 < ((2337496336467 : Int)+1) * 15531844576674166068347520810271249199270880590614303571668397168109350359278666076109343438159823234966174728581947646607360000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13308576845849842314397094457126734544734465289823538077839038240753588318245075970702181056807975265818225527062713586604021309975771560628191231 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G028082F00LogY * q11EdgeS002G028082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G028082F00LogY * q11EdgeS002G028082F00LogP6) / ((1 : Rat) - (q11EdgeS002G028082F00LogY ^ 2))))) + ((q11EdgeS002G028082F00LogK : Rat) * L2.lo))) = N3.frac (2337496336467) 1099511627776 := root129_rdn_cert (2337496336467 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1863821349200899928201702497232549903912505670873716428600207660173122043113439929133121212579178788195940967429833717592883200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2337496336469 : Int)-1) * 1863821349200899928201702497232549903912505670873716428600207660173122043113439929133121212579178788195940967429833717592883200000000000000000000 < (3962373353340927325817166334100692154741385864233804796935950850752060859358820365424820458235198333471698357219419754632314890816374286852011637 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 182110390387442729266379110506622620240526799994154046027382840713000769563114304720889109681791658357310894201662463090868051126469817964429311 rfl
  have hInt118 : (3962373353340927325817166334100692154741385864233804796935950850752060859358820365424820458235198333471698357219419754632314890816374286852011637 : Int) * 1099511627776 ≤ (2337496336469 : Int) * 1863821349200899928201702497232549903912505670873716428600207660173122043113439929133121212579178788195940967429833717592883200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1681710958813457198935323386725927283671978870879562382572824819460121273550325624412232102897387129838630073228171254502015148873530182035570688 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G028082F00LogY * q11EdgeS002G028082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G028082F00LogY * q11EdgeS002G028082F00LogP6) / ((1 : Rat) - (q11EdgeS002G028082F00LogY ^ 2))))) + ((q11EdgeS002G028082F00LogUp - q11EdgeS002G028082F00LogDown) / q11EdgeS002G028082F00LogDown)) + ((q11EdgeS002G028082F00LogK : Rat) * L2.hi))) = N3.frac (2337496336469) 1099511627776 := root129_rup_cert (2337496336469 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G028082F00LogPositive.lo = N3.frac (2337496336467) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G028082F00LogPositive.hi = N3.frac (2337496336469) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2337496336467 : Int) * 1099511627776 = (2337496336467 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G028082F00LogY * q11EdgeS002G028082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G028082F00LogY * q11EdgeS002G028082F00LogP6) / ((1 : Rat) - (q11EdgeS002G028082F00LogY ^ 2))))) + ((q11EdgeS002G028082F00LogK : Rat) * L2.lo))) = q11EdgeS002G028082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2337496336469 : Int) * 1099511627776 = (2337496336469 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G028082F00LogY * q11EdgeS002G028082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G028082F00LogY * q11EdgeS002G028082F00LogP6) / ((1 : Rat) - (q11EdgeS002G028082F00LogY ^ 2))))) + ((q11EdgeS002G028082F00LogUp - q11EdgeS002G028082F00LogDown) / q11EdgeS002G028082F00LogDown)) + ((q11EdgeS002G028082F00LogK : Rat) * L2.hi))) = q11EdgeS002G028082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G028082F00LogValue : QI := ⟨((2337496336467 : Rat) / 1099511627776), ((2337496336469 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G028082F00LogValue_exact : logI q11EdgeS002G028082F00LogArgument = q11EdgeS002G028082F00LogValue := by
  refine q11LogI082_exact q11EdgeS002G028082F00LogArgument q11EdgeS002G028082F00LogK q11EdgeS002G028082F00LogPositive q11EdgeS002G028082F00LogValue q11EdgeS002G028082F00LogK_exact q11EdgeS002G028082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082F00LogArgument = N3.frac (51866448160335850301568719840663421564361) (6188740401847984058415342056634025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6188740401847984058415342056634025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6188740401847984058415342056634024999999 rfl
  have hInt7 : (0 : Int) * 6188740401847984058415342056634025000000 < (51866448160335850301568719840663421564361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51866448160335850301568719840663421564360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G028082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G028082F00LogPositive.lo = N3.frac (2337496336467) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G028082F00LogPositive.hi = N3.frac (2337496336469) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G028082F00LogValue.lo = N3.frac (2337496336467) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G028082F00LogValue.hi = N3.frac (2337496336469) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2337496336467 : Int) * 1099511627776 = (2337496336467 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G028082F00LogPositive.lo = q11EdgeS002G028082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2337496336469 : Int) * 1099511627776 = (2337496336469 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G028082F00LogPositive.hi = q11EdgeS002G028082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G028082F00AtanMagnitude : Rat := ((227252632995733221981 : Rat) / 14922766393750000000)
def q11EdgeS002G028082F00AtanReduced : Rat := ((14922766393750000000 : Rat) / 227252632995733221981)
def q11EdgeS002G028082F00AtanRatio : Rat := ((14922766393750000000 : Rat) / 227252632995733221981)
def q11EdgeS002G028082F00AtanDown : Rat := ((2256265823 : Rat) / 34359738368)
def q11EdgeS002G028082F00AtanUp : Rat := ((72200506337 : Rat) / 1099511627776)
def q11EdgeS002G028082F00AtanIndex : Nat := 0
theorem q11EdgeS002G028082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G028082F00AtanArgument = q11EdgeS002G028082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS002G028082F00AtanArgument = N3.frac (227252632995733221981) (14922766393750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (14922766393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14922766393749999999 rfl
  have hInt5 : (0 : Int) * 14922766393750000000 ≤ (227252632995733221981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 227252632995733221981 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G028082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G028082F00AtanMagnitude = N3.frac (227252632995733221981) (14922766393750000000) := rfl
  have hInt8 : (14922766393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14922766393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (227252632995733221981 : Int) * 14922766393750000000 = (227252632995733221981 : Int) * 14922766393750000000 := rfl
  have hBridge11 : q11EdgeS002G028082F00AtanArgument = q11EdgeS002G028082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G028082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS002G028082F00AtanMagnitude = q11EdgeS002G028082F00AtanReduced := by
  have hBridge1 : q11EdgeS002G028082F00AtanMagnitude = N3.frac (227252632995733221981) (14922766393750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (14922766393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14922766393749999999 rfl
  have hInt5 : (1 : Int) * 14922766393750000000 < (227252632995733221981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 212329866601983221980 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G028082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (14922766393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (227252632995733221981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (227252632995733221981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 14922766393750000000 * (227252632995733221981 : Int) = (14922766393750000000 : Int) * 1 * (227252632995733221981 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G028082F00AtanMagnitude) = N3.frac (14922766393750000000) (227252632995733221981) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G028082F00AtanReduced = N3.frac (14922766393750000000) (227252632995733221981) := rfl
  have hInt14 : (227252632995733221981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (227252632995733221981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (14922766393750000000 : Int) * 227252632995733221981 = (14922766393750000000 : Int) * 227252632995733221981 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G028082F00AtanMagnitude) = q11EdgeS002G028082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G028082F00AtanIndex_exact : atIdx q11EdgeS002G028082F00AtanReduced = q11EdgeS002G028082F00AtanIndex := by
  have hBridge1 : q11EdgeS002G028082F00AtanReduced = N3.frac (14922766393750000000) (227252632995733221981) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (227252632995733221981 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 227252632995733221980 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (14922766393750000000 : Int) * 8 < (1 : Int) * 227252632995733221981 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 107870501845733221980 rfl
  have hBridge13 : q11EdgeS002G028082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G028082F00AtanIndex]
theorem q11EdgeS002G028082F00AtanRatio_exact : (q11EdgeS002G028082F00AtanReduced - (q11EdgeS002G028082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS002G028082F00AtanReduced * ((q11EdgeS002G028082F00AtanIndex : Rat) / 4)) = q11EdgeS002G028082F00AtanRatio := by
  have hBridge1 : q11EdgeS002G028082F00AtanReduced = N3.frac (14922766393750000000) (227252632995733221981) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G028082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G028082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G028082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G028082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (227252632995733221981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (227252632995733221981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((14922766393750000000 : Int) * 1 - (0 : Int) * 227252632995733221981) * (227252632995733221981 : Int) = (14922766393750000000 : Int) * 227252632995733221981 * 1 := rfl
  have hBridge16 : (q11EdgeS002G028082F00AtanReduced - ((q11EdgeS002G028082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (14922766393750000000) (227252632995733221981) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (227252632995733221981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14922766393750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 227252632995733221981 * 1 := rfl
  have hBridge22 : (q11EdgeS002G028082F00AtanReduced * ((q11EdgeS002G028082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G028082F00AtanReduced * ((q11EdgeS002G028082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (227252632995733221981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (227252632995733221981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (14922766393750000000 : Int) * 1 * (227252632995733221981 : Int) = (14922766393750000000 : Int) * 227252632995733221981 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G028082F00AtanReduced - ((q11EdgeS002G028082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G028082F00AtanReduced * ((q11EdgeS002G028082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (14922766393750000000) (227252632995733221981) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G028082F00AtanRatio = N3.frac (14922766393750000000) (227252632995733221981) := rfl
  have hInt35 : (227252632995733221981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (227252632995733221981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (14922766393750000000 : Int) * 227252632995733221981 = (14922766393750000000 : Int) * 227252632995733221981 := rfl
  have hBridge38 : ((q11EdgeS002G028082F00AtanReduced - ((q11EdgeS002G028082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G028082F00AtanReduced * ((q11EdgeS002G028082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G028082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G028082F00AtanDown_exact : rdn q11EdgeS002G028082F00AtanRatio = q11EdgeS002G028082F00AtanDown := by
  have hBridge1 : q11EdgeS002G028082F00AtanRatio = N3.frac (14922766393750000000) (227252632995733221981) := rfl
  have hInt2 : 0 < (227252632995733221981 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (72200506336 : Int) * 227252632995733221981 ≤ (14922766393750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31932698195115028384 rfl
  have hInt4 : (14922766393750000000 : Int) * 1099511627776 < ((72200506336 : Int)+1) * 227252632995733221981 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195319934800618193596 rfl
  have hBridge5 : (rdn q11EdgeS002G028082F00AtanRatio) = N3.frac (72200506336) 1099511627776 := root129_rdn_cert (72200506336 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G028082F00AtanDown = N3.frac (2256265823) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (72200506336 : Int) * 34359738368 = (2256265823 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G028082F00AtanRatio) = q11EdgeS002G028082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G028082F00AtanUp_exact : rup q11EdgeS002G028082F00AtanRatio = q11EdgeS002G028082F00AtanUp := by
  have hBridge1 : q11EdgeS002G028082F00AtanRatio = N3.frac (14922766393750000000) (227252632995733221981) := rfl
  have hInt2 : 0 < (227252632995733221981 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((72200506337 : Int)-1) * 227252632995733221981 < (14922766393750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31932698195115028383 rfl
  have hInt4 : (14922766393750000000 : Int) * 1099511627776 ≤ (72200506337 : Int) * 227252632995733221981 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 195319934800618193597 rfl
  have hBridge5 : (rup q11EdgeS002G028082F00AtanRatio) = N3.frac (72200506337) 1099511627776 := root129_rup_cert (72200506337 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G028082F00AtanUp = N3.frac (72200506337) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (72200506337 : Int) * 1099511627776 = (72200506337 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G028082F00AtanRatio) = q11EdgeS002G028082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G028082F00AtanH0 : Rat := ((1133654237517882647939677144016106593713244364781271602718599181258769705498589047669714742515409623051249811 : Rat) / (495 * 2 ^ 350))
def q11EdgeS002G028082F00AtanH1 : Rat := ((319713606943502261570135453000887182866580832569079954066005848916213854559482912758061 : Rat) / (495 * 2 ^ 280))
def q11EdgeS002G028082F00AtanH2 : Rat := ((162404878348808519549528554333392445130293442235953447472144536851 : Rat) / (495 * 2 ^ 210))
def q11EdgeS002G028082F00AtanH3 : Rat := ((137524717466250644607611077420450760162234815 : Rat) / (693 * 2 ^ 140))
def q11EdgeS002G028082F00AtanH4 : Rat := ((12940691208715183531703 : Rat) / (99 * 2 ^ 70))
def q11EdgeS002G028082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G028082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G028082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G028082F00AtanP1 : Rat := ((5090735464037867329 : Rat) / (1 * 2 ^ 70))
def q11EdgeS002G028082F00AtanP2 : Rat := ((25915587564812840405335945246605594241 : Rat) / (1 * 2 ^ 140))
def q11EdgeS002G028082F00AtanP3 : Rat := ((131929400687571479254560907951910673817632062994364452289 : Rat) / (1 * 2 ^ 210))
def q11EdgeS002G028082F00AtanP4 : Rat := ((671617678829481927496742593274780406415509529252957108738904600956732366081 : Rat) / (1 * 2 ^ 280))
def q11EdgeS002G028082F00AtanP5 : Rat := ((3419027935892038024661196591111325809959616777250463990374902819662710661189219695855337667649 : Rat) / (1 * 2 ^ 350))
def q11EdgeS002G028082F00AtanP6 : Rat := ((17405366765781785903087874783406689117669236585870257731474535474936736959702044653817120991872043812002957339521 : Rat) / (1 * 2 ^ 420))
theorem q11EdgeS002G028082F00AtanH6_exact : hsum (-q11EdgeS002G028082F00AtanDown ^ 2) 6 0 = q11EdgeS002G028082F00AtanH6 := by
  have hBridge1 : q11EdgeS002G028082F00AtanDown = N3.frac (2256265823) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2256265823 : Int) * (2256265823 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (5090735464037867329 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS002G028082F00AtanDown * q11EdgeS002G028082F00AtanDown) = N3.frac (5090735464037867329) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082F00AtanDown ^ 2) = (q11EdgeS002G028082F00AtanDown * q11EdgeS002G028082F00AtanDown) := pow_two q11EdgeS002G028082F00AtanDown
  have hBridge8 : (q11EdgeS002G028082F00AtanDown ^ 2) = N3.frac (5090735464037867329) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082F00AtanDown ^ 2)) = N3.frac (-5090735464037867329) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5090735464037867329) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G028082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G028082F00AtanH5_exact : hsum (-q11EdgeS002G028082F00AtanDown ^ 2) 5 1 = q11EdgeS002G028082F00AtanH5 := by
  have hBridge1 : q11EdgeS002G028082F00AtanDown = N3.frac (2256265823) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2256265823 : Int) * (2256265823 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (5090735464037867329 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS002G028082F00AtanDown * q11EdgeS002G028082F00AtanDown) = N3.frac (5090735464037867329) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082F00AtanDown ^ 2) = (q11EdgeS002G028082F00AtanDown * q11EdgeS002G028082F00AtanDown) := pow_two q11EdgeS002G028082F00AtanDown
  have hBridge8 : (q11EdgeS002G028082F00AtanDown ^ 2) = N3.frac (5090735464037867329) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082F00AtanDown ^ 2)) = N3.frac (-5090735464037867329) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5090735464037867329) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-5090735464037867329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G028082F00AtanDown ^ 2)) * q11EdgeS002G028082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G028082F00AtanDown ^ 2)) * q11EdgeS002G028082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G028082F00AtanDown ^ 2)) * q11EdgeS002G028082F00AtanH6)) = q11EdgeS002G028082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082F00AtanDown ^ 2) 5 0 q11EdgeS002G028082F00AtanH6 q11EdgeS002G028082F00AtanH5 q11EdgeS002G028082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_36d41f31e37f5ac8 : q11EdgeS002G028082F00AtanH4 = N3.frac (12940691208715183531703) (((99 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS002G028082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082F00AtanH4_exact : hsum (-q11EdgeS002G028082F00AtanDown ^ 2) 4 2 = q11EdgeS002G028082F00AtanH4 := by
  have hBridge1 : q11EdgeS002G028082F00AtanDown = N3.frac (2256265823) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2256265823 : Int) * (2256265823 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (5090735464037867329 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS002G028082F00AtanDown * q11EdgeS002G028082F00AtanDown) = N3.frac (5090735464037867329) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082F00AtanDown ^ 2) = (q11EdgeS002G028082F00AtanDown * q11EdgeS002G028082F00AtanDown) := pow_two q11EdgeS002G028082F00AtanDown
  have hBridge8 : (q11EdgeS002G028082F00AtanDown ^ 2) = N3.frac (5090735464037867329) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082F00AtanDown ^ 2)) = N3.frac (-5090735464037867329) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5090735464037867329) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082F00AtanH4 = N3.frac (12940691208715183531703) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_36d41f31e37f5ac8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5090735464037867329 : Int) * (1 : Int) * (((11 * 2 ^ 70 : Nat) : Int) : Int) = (-5090735464037867329 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G028082F00AtanDown ^ 2)) * q11EdgeS002G028082F00AtanH5) = N3.frac (-5090735464037867329) (((11 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 70 : Nat) : Int) + (-5090735464037867329 : Int) * 9) * (((99 * 2 ^ 70 : Nat) : Int) : Int) = (12940691208715183531703 : Int) * 9 * ((11 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G028082F00AtanDown ^ 2)) * q11EdgeS002G028082F00AtanH5)) = N3.frac (12940691208715183531703) (((99 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (12940691208715183531703 : Int) * ((99 * 2 ^ 70 : Nat) : Int) = (12940691208715183531703 : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G028082F00AtanDown ^ 2)) * q11EdgeS002G028082F00AtanH5)) = q11EdgeS002G028082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082F00AtanDown ^ 2) 4 1 q11EdgeS002G028082F00AtanH5 q11EdgeS002G028082F00AtanH4 q11EdgeS002G028082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3d8e015f744a4714 : q11EdgeS002G028082F00AtanH3 = N3.frac (137524717466250644607611077420450760162234815) (((693 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS002G028082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082F00AtanH3_exact : hsum (-q11EdgeS002G028082F00AtanDown ^ 2) 3 3 = q11EdgeS002G028082F00AtanH3 := by
  have hBridge1 : q11EdgeS002G028082F00AtanDown = N3.frac (2256265823) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2256265823 : Int) * (2256265823 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (5090735464037867329 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS002G028082F00AtanDown * q11EdgeS002G028082F00AtanDown) = N3.frac (5090735464037867329) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082F00AtanDown ^ 2) = (q11EdgeS002G028082F00AtanDown * q11EdgeS002G028082F00AtanDown) := pow_two q11EdgeS002G028082F00AtanDown
  have hBridge8 : (q11EdgeS002G028082F00AtanDown ^ 2) = N3.frac (5090735464037867329) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082F00AtanDown ^ 2)) = N3.frac (-5090735464037867329) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5090735464037867329) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082F00AtanH3 = N3.frac (137524717466250644607611077420450760162234815) (((693 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_3d8e015f744a4714
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082F00AtanH4 = N3.frac (12940691208715183531703) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_36d41f31e37f5ac8
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-5090735464037867329 : Int) * (12940691208715183531703 : Int) * (((99 * 2 ^ 140 : Nat) : Int) : Int) = (-65877635665369440091597055937282379431287 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G028082F00AtanDown ^ 2)) * q11EdgeS002G028082F00AtanH4) = N3.frac (-65877635665369440091597055937282379431287) (((99 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 140 : Nat) : Int) + (-65877635665369440091597055937282379431287 : Int) * 7) * (((693 * 2 ^ 140 : Nat) : Int) : Int) = (137524717466250644607611077420450760162234815 : Int) * 7 * ((99 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G028082F00AtanDown ^ 2)) * q11EdgeS002G028082F00AtanH4)) = N3.frac (137524717466250644607611077420450760162234815) (((693 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (137524717466250644607611077420450760162234815 : Int) * ((693 * 2 ^ 140 : Nat) : Int) = (137524717466250644607611077420450760162234815 : Int) * ((693 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G028082F00AtanDown ^ 2)) * q11EdgeS002G028082F00AtanH4)) = q11EdgeS002G028082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082F00AtanDown ^ 2) 3 2 q11EdgeS002G028082F00AtanH4 q11EdgeS002G028082F00AtanH3 q11EdgeS002G028082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_93dac61c18186047 : q11EdgeS002G028082F00AtanH2 = N3.frac (162404878348808519549528554333392445130293442235953447472144536851) (((495 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS002G028082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082F00AtanH2_exact : hsum (-q11EdgeS002G028082F00AtanDown ^ 2) 2 4 = q11EdgeS002G028082F00AtanH2 := by
  have hBridge1 : q11EdgeS002G028082F00AtanDown = N3.frac (2256265823) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2256265823 : Int) * (2256265823 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (5090735464037867329 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS002G028082F00AtanDown * q11EdgeS002G028082F00AtanDown) = N3.frac (5090735464037867329) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082F00AtanDown ^ 2) = (q11EdgeS002G028082F00AtanDown * q11EdgeS002G028082F00AtanDown) := pow_two q11EdgeS002G028082F00AtanDown
  have hBridge8 : (q11EdgeS002G028082F00AtanDown ^ 2) = N3.frac (5090735464037867329) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082F00AtanDown ^ 2)) = N3.frac (-5090735464037867329) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5090735464037867329) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082F00AtanH2 = N3.frac (162404878348808519549528554333392445130293442235953447472144536851) (((495 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_93dac61c18186047
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082F00AtanH3 = N3.frac (137524717466250644607611077420450760162234815) (((693 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_3d8e015f744a4714
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-5090735464037867329 : Int) * (137524717466250644607611077420450760162234815 : Int) * (((99 * 2 ^ 210 : Nat) : Int) : Int) = (-100014565198175724762678947957050972599481692354191799873551305 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((693 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G028082F00AtanDown ^ 2)) * q11EdgeS002G028082F00AtanH3) = N3.frac (-100014565198175724762678947957050972599481692354191799873551305) (((99 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 210 : Nat) : Int) + (-100014565198175724762678947957050972599481692354191799873551305 : Int) * 5) * (((495 * 2 ^ 210 : Nat) : Int) : Int) = (162404878348808519549528554333392445130293442235953447472144536851 : Int) * 5 * ((99 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G028082F00AtanDown ^ 2)) * q11EdgeS002G028082F00AtanH3)) = N3.frac (162404878348808519549528554333392445130293442235953447472144536851) (((495 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (162404878348808519549528554333392445130293442235953447472144536851 : Int) * ((495 * 2 ^ 210 : Nat) : Int) = (162404878348808519549528554333392445130293442235953447472144536851 : Int) * ((495 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G028082F00AtanDown ^ 2)) * q11EdgeS002G028082F00AtanH3)) = q11EdgeS002G028082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082F00AtanDown ^ 2) 2 3 q11EdgeS002G028082F00AtanH3 q11EdgeS002G028082F00AtanH2 q11EdgeS002G028082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d91c9741e7c779ff : q11EdgeS002G028082F00AtanH1 = N3.frac (319713606943502261570135453000887182866580832569079954066005848916213854559482912758061) (((495 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS002G028082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082F00AtanH1_exact : hsum (-q11EdgeS002G028082F00AtanDown ^ 2) 1 5 = q11EdgeS002G028082F00AtanH1 := by
  have hBridge1 : q11EdgeS002G028082F00AtanDown = N3.frac (2256265823) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2256265823 : Int) * (2256265823 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (5090735464037867329 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS002G028082F00AtanDown * q11EdgeS002G028082F00AtanDown) = N3.frac (5090735464037867329) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082F00AtanDown ^ 2) = (q11EdgeS002G028082F00AtanDown * q11EdgeS002G028082F00AtanDown) := pow_two q11EdgeS002G028082F00AtanDown
  have hBridge8 : (q11EdgeS002G028082F00AtanDown ^ 2) = N3.frac (5090735464037867329) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082F00AtanDown ^ 2)) = N3.frac (-5090735464037867329) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5090735464037867329) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082F00AtanH1 = N3.frac (319713606943502261570135453000887182866580832569079954066005848916213854559482912758061) (((495 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_d91c9741e7c779ff
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082F00AtanH2 = N3.frac (162404878348808519549528554333392445130293442235953447472144536851) (((495 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_93dac61c18186047
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-5090735464037867329 : Int) * (162404878348808519549528554333392445130293442235953447472144536851 : Int) * (((495 * 2 ^ 280 : Nat) : Int) : Int) = (-826760273743035131575761624993436729416295874523066940543198690705352499376489440979 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((495 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G028082F00AtanDown ^ 2)) * q11EdgeS002G028082F00AtanH2) = N3.frac (-826760273743035131575761624993436729416295874523066940543198690705352499376489440979) (((495 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 280 : Nat) : Int) + (-826760273743035131575761624993436729416295874523066940543198690705352499376489440979 : Int) * 3) * (((495 * 2 ^ 280 : Nat) : Int) : Int) = (319713606943502261570135453000887182866580832569079954066005848916213854559482912758061 : Int) * 3 * ((495 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G028082F00AtanDown ^ 2)) * q11EdgeS002G028082F00AtanH2)) = N3.frac (319713606943502261570135453000887182866580832569079954066005848916213854559482912758061) (((495 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (319713606943502261570135453000887182866580832569079954066005848916213854559482912758061 : Int) * ((495 * 2 ^ 280 : Nat) : Int) = (319713606943502261570135453000887182866580832569079954066005848916213854559482912758061 : Int) * ((495 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G028082F00AtanDown ^ 2)) * q11EdgeS002G028082F00AtanH2)) = q11EdgeS002G028082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082F00AtanDown ^ 2) 1 4 q11EdgeS002G028082F00AtanH2 q11EdgeS002G028082F00AtanH1 q11EdgeS002G028082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_48ac328e924e13a6 : q11EdgeS002G028082F00AtanH0 = N3.frac (1133654237517882647939677144016106593713244364781271602718599181258769705498589047669714742515409623051249811) (((495 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS002G028082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082F00AtanH0_exact : hsum (-q11EdgeS002G028082F00AtanDown ^ 2) 0 6 = q11EdgeS002G028082F00AtanH0 := by
  have hBridge1 : q11EdgeS002G028082F00AtanDown = N3.frac (2256265823) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2256265823 : Int) * (2256265823 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (5090735464037867329 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS002G028082F00AtanDown * q11EdgeS002G028082F00AtanDown) = N3.frac (5090735464037867329) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082F00AtanDown ^ 2) = (q11EdgeS002G028082F00AtanDown * q11EdgeS002G028082F00AtanDown) := pow_two q11EdgeS002G028082F00AtanDown
  have hBridge8 : (q11EdgeS002G028082F00AtanDown ^ 2) = N3.frac (5090735464037867329) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082F00AtanDown ^ 2)) = N3.frac (-5090735464037867329) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5090735464037867329) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082F00AtanH0 = N3.frac (1133654237517882647939677144016106593713244364781271602718599181258769705498589047669714742515409623051249811) (((495 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_48ac328e924e13a6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082F00AtanH1 = N3.frac (319713606943502261570135453000887182866580832569079954066005848916213854559482912758061) (((495 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_d91c9741e7c779ff
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-5090735464037867329 : Int) * (319713606943502261570135453000887182866580832569079954066005848916213854559482912758061 : Int) * (((495 * 2 ^ 350 : Nat) : Int) : Int) = (-1627577397202750307679199158426441981055304857027553531507294237757118165210932324944441274102591793289069 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((495 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G028082F00AtanDown ^ 2)) * q11EdgeS002G028082F00AtanH1) = N3.frac (-1627577397202750307679199158426441981055304857027553531507294237757118165210932324944441274102591793289069) (((495 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 350 : Nat) : Int) + (-1627577397202750307679199158426441981055304857027553531507294237757118165210932324944441274102591793289069 : Int) * 1) * (((495 * 2 ^ 350 : Nat) : Int) : Int) = (1133654237517882647939677144016106593713244364781271602718599181258769705498589047669714742515409623051249811 : Int) * 1 * ((495 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G028082F00AtanDown ^ 2)) * q11EdgeS002G028082F00AtanH1)) = N3.frac (1133654237517882647939677144016106593713244364781271602718599181258769705498589047669714742515409623051249811) (((495 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1133654237517882647939677144016106593713244364781271602718599181258769705498589047669714742515409623051249811 : Int) * ((495 * 2 ^ 350 : Nat) : Int) = (1133654237517882647939677144016106593713244364781271602718599181258769705498589047669714742515409623051249811 : Int) * ((495 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G028082F00AtanDown ^ 2)) * q11EdgeS002G028082F00AtanH1)) = q11EdgeS002G028082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082F00AtanDown ^ 2) 0 5 q11EdgeS002G028082F00AtanH1 q11EdgeS002G028082F00AtanH0 q11EdgeS002G028082F00AtanH1_exact hBridge33
theorem q11EdgeS002G028082F00AtanP0_exact : (q11EdgeS002G028082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G028082F00AtanP0 := by
  have hBridge1 : q11EdgeS002G028082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G028082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_fc77b5b0e103e879 : q11EdgeS002G028082F00AtanP1 = N3.frac (5090735464037867329) (((1 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS002G028082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082F00AtanP1_exact : (q11EdgeS002G028082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G028082F00AtanP1 := by
  have hBridge1 : q11EdgeS002G028082F00AtanP1 = N3.frac (5090735464037867329) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_fc77b5b0e103e879
  have hBridge2 : q11EdgeS002G028082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G028082F00AtanDown = N3.frac (2256265823) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2256265823 : Int) * (2256265823 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (5090735464037867329 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS002G028082F00AtanDown * q11EdgeS002G028082F00AtanDown) = N3.frac (5090735464037867329) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082F00AtanDown ^ 2) = (q11EdgeS002G028082F00AtanDown * q11EdgeS002G028082F00AtanDown) := pow_two q11EdgeS002G028082F00AtanDown
  have hBridge10 : (q11EdgeS002G028082F00AtanDown ^ 2) = N3.frac (5090735464037867329) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5090735464037867329 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (5090735464037867329 : Int) * 1 * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082F00AtanP0 * (q11EdgeS002G028082F00AtanDown ^ 2)) = N3.frac (5090735464037867329) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5090735464037867329 : Int) * ((1 * 2 ^ 70 : Nat) : Int) = (5090735464037867329 : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082F00AtanP0 * (q11EdgeS002G028082F00AtanDown ^ 2)) = q11EdgeS002G028082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082F00AtanDown ^ 2) 0 q11EdgeS002G028082F00AtanP0 q11EdgeS002G028082F00AtanP1 q11EdgeS002G028082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_590967773a847a5a : q11EdgeS002G028082F00AtanP2 = N3.frac (25915587564812840405335945246605594241) (((1 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS002G028082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082F00AtanP2_exact : (q11EdgeS002G028082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G028082F00AtanP2 := by
  have hBridge1 : q11EdgeS002G028082F00AtanP2 = N3.frac (25915587564812840405335945246605594241) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_590967773a847a5a
  have hBridge2 : q11EdgeS002G028082F00AtanP1 = N3.frac (5090735464037867329) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_fc77b5b0e103e879
  have hBridge3 : q11EdgeS002G028082F00AtanDown = N3.frac (2256265823) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2256265823 : Int) * (2256265823 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (5090735464037867329 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS002G028082F00AtanDown * q11EdgeS002G028082F00AtanDown) = N3.frac (5090735464037867329) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082F00AtanDown ^ 2) = (q11EdgeS002G028082F00AtanDown * q11EdgeS002G028082F00AtanDown) := pow_two q11EdgeS002G028082F00AtanDown
  have hBridge10 : (q11EdgeS002G028082F00AtanDown ^ 2) = N3.frac (5090735464037867329) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5090735464037867329 : Int) * (5090735464037867329 : Int) * (((1 * 2 ^ 140 : Nat) : Int) : Int) = (25915587564812840405335945246605594241 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082F00AtanP1 * (q11EdgeS002G028082F00AtanDown ^ 2)) = N3.frac (25915587564812840405335945246605594241) (((1 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25915587564812840405335945246605594241 : Int) * ((1 * 2 ^ 140 : Nat) : Int) = (25915587564812840405335945246605594241 : Int) * ((1 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082F00AtanP1 * (q11EdgeS002G028082F00AtanDown ^ 2)) = q11EdgeS002G028082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082F00AtanDown ^ 2) 1 q11EdgeS002G028082F00AtanP1 q11EdgeS002G028082F00AtanP2 q11EdgeS002G028082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_72b977b89118a9a9 : q11EdgeS002G028082F00AtanP3 = N3.frac (131929400687571479254560907951910673817632062994364452289) (((1 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS002G028082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082F00AtanP3_exact : (q11EdgeS002G028082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G028082F00AtanP3 := by
  have hBridge1 : q11EdgeS002G028082F00AtanP3 = N3.frac (131929400687571479254560907951910673817632062994364452289) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_72b977b89118a9a9
  have hBridge2 : q11EdgeS002G028082F00AtanP2 = N3.frac (25915587564812840405335945246605594241) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_590967773a847a5a
  have hBridge3 : q11EdgeS002G028082F00AtanDown = N3.frac (2256265823) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2256265823 : Int) * (2256265823 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (5090735464037867329 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS002G028082F00AtanDown * q11EdgeS002G028082F00AtanDown) = N3.frac (5090735464037867329) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082F00AtanDown ^ 2) = (q11EdgeS002G028082F00AtanDown * q11EdgeS002G028082F00AtanDown) := pow_two q11EdgeS002G028082F00AtanDown
  have hBridge10 : (q11EdgeS002G028082F00AtanDown ^ 2) = N3.frac (5090735464037867329) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25915587564812840405335945246605594241 : Int) * (5090735464037867329 : Int) * (((1 * 2 ^ 210 : Nat) : Int) : Int) = (131929400687571479254560907951910673817632062994364452289 : Int) * ((1 * 2 ^ 140 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082F00AtanP2 * (q11EdgeS002G028082F00AtanDown ^ 2)) = N3.frac (131929400687571479254560907951910673817632062994364452289) (((1 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (131929400687571479254560907951910673817632062994364452289 : Int) * ((1 * 2 ^ 210 : Nat) : Int) = (131929400687571479254560907951910673817632062994364452289 : Int) * ((1 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082F00AtanP2 * (q11EdgeS002G028082F00AtanDown ^ 2)) = q11EdgeS002G028082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082F00AtanDown ^ 2) 2 q11EdgeS002G028082F00AtanP2 q11EdgeS002G028082F00AtanP3 q11EdgeS002G028082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_94dc2c4224ef0299 : q11EdgeS002G028082F00AtanP4 = N3.frac (671617678829481927496742593274780406415509529252957108738904600956732366081) (((1 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS002G028082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082F00AtanP4_exact : (q11EdgeS002G028082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G028082F00AtanP4 := by
  have hBridge1 : q11EdgeS002G028082F00AtanP4 = N3.frac (671617678829481927496742593274780406415509529252957108738904600956732366081) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_94dc2c4224ef0299
  have hBridge2 : q11EdgeS002G028082F00AtanP3 = N3.frac (131929400687571479254560907951910673817632062994364452289) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_72b977b89118a9a9
  have hBridge3 : q11EdgeS002G028082F00AtanDown = N3.frac (2256265823) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2256265823 : Int) * (2256265823 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (5090735464037867329 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS002G028082F00AtanDown * q11EdgeS002G028082F00AtanDown) = N3.frac (5090735464037867329) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082F00AtanDown ^ 2) = (q11EdgeS002G028082F00AtanDown * q11EdgeS002G028082F00AtanDown) := pow_two q11EdgeS002G028082F00AtanDown
  have hBridge10 : (q11EdgeS002G028082F00AtanDown ^ 2) = N3.frac (5090735464037867329) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (131929400687571479254560907951910673817632062994364452289 : Int) * (5090735464037867329 : Int) * (((1 * 2 ^ 280 : Nat) : Int) : Int) = (671617678829481927496742593274780406415509529252957108738904600956732366081 : Int) * ((1 * 2 ^ 210 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082F00AtanP3 * (q11EdgeS002G028082F00AtanDown ^ 2)) = N3.frac (671617678829481927496742593274780406415509529252957108738904600956732366081) (((1 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (671617678829481927496742593274780406415509529252957108738904600956732366081 : Int) * ((1 * 2 ^ 280 : Nat) : Int) = (671617678829481927496742593274780406415509529252957108738904600956732366081 : Int) * ((1 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082F00AtanP3 * (q11EdgeS002G028082F00AtanDown ^ 2)) = q11EdgeS002G028082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082F00AtanDown ^ 2) 3 q11EdgeS002G028082F00AtanP3 q11EdgeS002G028082F00AtanP4 q11EdgeS002G028082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_02f45644a35ce1a9 : q11EdgeS002G028082F00AtanP5 = N3.frac (3419027935892038024661196591111325809959616777250463990374902819662710661189219695855337667649) (((1 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS002G028082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082F00AtanP5_exact : (q11EdgeS002G028082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G028082F00AtanP5 := by
  have hBridge1 : q11EdgeS002G028082F00AtanP5 = N3.frac (3419027935892038024661196591111325809959616777250463990374902819662710661189219695855337667649) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_02f45644a35ce1a9
  have hBridge2 : q11EdgeS002G028082F00AtanP4 = N3.frac (671617678829481927496742593274780406415509529252957108738904600956732366081) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_94dc2c4224ef0299
  have hBridge3 : q11EdgeS002G028082F00AtanDown = N3.frac (2256265823) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2256265823 : Int) * (2256265823 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (5090735464037867329 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS002G028082F00AtanDown * q11EdgeS002G028082F00AtanDown) = N3.frac (5090735464037867329) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082F00AtanDown ^ 2) = (q11EdgeS002G028082F00AtanDown * q11EdgeS002G028082F00AtanDown) := pow_two q11EdgeS002G028082F00AtanDown
  have hBridge10 : (q11EdgeS002G028082F00AtanDown ^ 2) = N3.frac (5090735464037867329) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (671617678829481927496742593274780406415509529252957108738904600956732366081 : Int) * (5090735464037867329 : Int) * (((1 * 2 ^ 350 : Nat) : Int) : Int) = (3419027935892038024661196591111325809959616777250463990374902819662710661189219695855337667649 : Int) * ((1 * 2 ^ 280 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082F00AtanP4 * (q11EdgeS002G028082F00AtanDown ^ 2)) = N3.frac (3419027935892038024661196591111325809959616777250463990374902819662710661189219695855337667649) (((1 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3419027935892038024661196591111325809959616777250463990374902819662710661189219695855337667649 : Int) * ((1 * 2 ^ 350 : Nat) : Int) = (3419027935892038024661196591111325809959616777250463990374902819662710661189219695855337667649 : Int) * ((1 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082F00AtanP4 * (q11EdgeS002G028082F00AtanDown ^ 2)) = q11EdgeS002G028082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082F00AtanDown ^ 2) 4 q11EdgeS002G028082F00AtanP4 q11EdgeS002G028082F00AtanP5 q11EdgeS002G028082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8a0a4349af0cb2d8 : q11EdgeS002G028082F00AtanP6 = N3.frac (17405366765781785903087874783406689117669236585870257731474535474936736959702044653817120991872043812002957339521) (((1 * 2 ^ 420 : Nat) : Int)) := by simp only [q11EdgeS002G028082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082F00AtanP6_exact : (q11EdgeS002G028082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G028082F00AtanP6 := by
  have hBridge1 : q11EdgeS002G028082F00AtanP6 = N3.frac (17405366765781785903087874783406689117669236585870257731474535474936736959702044653817120991872043812002957339521) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_8a0a4349af0cb2d8
  have hBridge2 : q11EdgeS002G028082F00AtanP5 = N3.frac (3419027935892038024661196591111325809959616777250463990374902819662710661189219695855337667649) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_02f45644a35ce1a9
  have hBridge3 : q11EdgeS002G028082F00AtanDown = N3.frac (2256265823) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2256265823 : Int) * (2256265823 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (5090735464037867329 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS002G028082F00AtanDown * q11EdgeS002G028082F00AtanDown) = N3.frac (5090735464037867329) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082F00AtanDown ^ 2) = (q11EdgeS002G028082F00AtanDown * q11EdgeS002G028082F00AtanDown) := pow_two q11EdgeS002G028082F00AtanDown
  have hBridge10 : (q11EdgeS002G028082F00AtanDown ^ 2) = N3.frac (5090735464037867329) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3419027935892038024661196591111325809959616777250463990374902819662710661189219695855337667649 : Int) * (5090735464037867329 : Int) * (((1 * 2 ^ 420 : Nat) : Int) : Int) = (17405366765781785903087874783406689117669236585870257731474535474936736959702044653817120991872043812002957339521 : Int) * ((1 * 2 ^ 350 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082F00AtanP5 * (q11EdgeS002G028082F00AtanDown ^ 2)) = N3.frac (17405366765781785903087874783406689117669236585870257731474535474936736959702044653817120991872043812002957339521) (((1 * 2 ^ 420 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17405366765781785903087874783406689117669236585870257731474535474936736959702044653817120991872043812002957339521 : Int) * ((1 * 2 ^ 420 : Nat) : Int) = (17405366765781785903087874783406689117669236585870257731474535474936736959702044653817120991872043812002957339521 : Int) * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082F00AtanP5 * (q11EdgeS002G028082F00AtanDown ^ 2)) = q11EdgeS002G028082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082F00AtanDown ^ 2) 5 q11EdgeS002G028082F00AtanP5 q11EdgeS002G028082F00AtanP6 q11EdgeS002G028082F00AtanP5_exact hBridge19
def q11EdgeS002G028082F00AtanSeries : QI := ⟨((39256712685765677537420499089875881924527302124936629692182621257070519091645787444093196304959030697929645680253525948658814772196302534351 : Rat) / (6435 * 2 ^ 455)), ((39256712686310214996216479765215110475406154084022254186739328340035458021568139038043083657773422017946850720662499637280307899321447991601 : Rat) / (6435 * 2 ^ 455))⟩
def q11EdgeS002G028082F00AtanShifted : QI := ⟨((39256712685765677537420499089875881924527302124936629692182621257070519091645787444093196304959030697929645680253525948658814772196302534351 : Rat) / (6435 * 2 ^ 455)), ((39256712686310214996216479765215110475406154084022254186739328340035458021568139038043083657773422017946850720662499637280307899321447991601 : Rat) / (6435 * 2 ^ 455))⟩
def q11EdgeS002G028082F00AtanPositive : QI := ⟨((17188102556571908919859278011486570551106506492346831904000175584258429542433255218968922605177632084489392545138198849503253525376538999960736652009295443 : Rat) / (122737884521484375 * 2 ^ 455)), ((17188102556582295147691869893762690850806617636021521814294493662544020470117765275087991365038254668402123530086710689503919905230901336776598714527363501 : Rat) / (122737884521484375 * 2 ^ 455))⟩
def q11EdgeS002G028082F00AtanValue : QI := ⟨((1655011828865 : Rat) / 1099511627776), ((1655011828867 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_b3977a808596f2a9 : q11EdgeS002G028082F00AtanSeries.lo = N3.frac (39256712685765677537420499089875881924527302124936629692182621257070519091645787444093196304959030697929645680253525948658814772196302534351) (((6435 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS002G028082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e2c41d46ed87dc61 : q11EdgeS002G028082F00AtanSeries.hi = N3.frac (39256712686310214996216479765215110475406154084022254186739328340035458021568139038043083657773422017946850720662499637280307899321447991601) (((6435 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS002G028082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082F00AtanSeries_exact : atser q11EdgeS002G028082F00AtanRatio = q11EdgeS002G028082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G028082F00AtanRatio q11EdgeS002G028082F00AtanDown q11EdgeS002G028082F00AtanUp q11EdgeS002G028082F00AtanH0 q11EdgeS002G028082F00AtanP6 q11EdgeS002G028082F00AtanSeries
    q11EdgeS002G028082F00AtanDown_exact q11EdgeS002G028082F00AtanUp_exact q11EdgeS002G028082F00AtanH0_exact q11EdgeS002G028082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082F00AtanDown = N3.frac (2256265823) (34359738368) := rfl
  have hBridge5 : q11EdgeS002G028082F00AtanUp = N3.frac (72200506337) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G028082F00AtanH0 = N3.frac (1133654237517882647939677144016106593713244364781271602718599181258769705498589047669714742515409623051249811) (((495 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_48ac328e924e13a6
  have hBridge7 : q11EdgeS002G028082F00AtanP6 = N3.frac (17405366765781785903087874783406689117669236585870257731474535474936736959702044653817120991872043812002957339521) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_8a0a4349af0cb2d8
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt10 : (0 : Int) * 34359738368 ≤ (2256265823 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2256265823 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G028082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (2256265823 : Int) * (1133654237517882647939677144016106593713244364781271602718599181258769705498589047669714742515409623051249811 : Int) * (((495 * 2 ^ 385 : Nat) : Int) : Int) = (2557825311210722969871034905697790268920139922703327987694409219109944205544241642979295165696763783335847925994509453 : Int) * 34359738368 * ((495 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G028082F00AtanDown * q11EdgeS002G028082F00AtanH0) = N3.frac (2557825311210722969871034905697790268920139922703327987694409219109944205544241642979295165696763783335847925994509453) (((495 * 2 ^ 385 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (2256265823 : Int) * (17405366765781785903087874783406689117669236585870257731474535474936736959702044653817120991872043812002957339521 : Int) * (((1 * 2 ^ 455 : Nat) : Int) : Int) = (39271134170413489409040362039504040165783123927200267231727505786900832689316651615627436586216753242180909820088239490783 : Int) * 34359738368 * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G028082F00AtanDown * q11EdgeS002G028082F00AtanP6) = N3.frac (39271134170413489409040362039504040165783123927200267231727505786900832689316651615627436586216753242180909820088239490783) (((1 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (39271134170413489409040362039504040165783123927200267231727505786900832689316651615627436586216753242180909820088239490783 : Int) * 1 * (((13 * 2 ^ 455 : Nat) : Int) : Int) = (39271134170413489409040362039504040165783123927200267231727505786900832689316651615627436586216753242180909820088239490783 : Int) * ((1 * 2 ^ 455 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G028082F00AtanDown * q11EdgeS002G028082F00AtanP6) / (13 : Rat)) = N3.frac (39271134170413489409040362039504040165783123927200267231727505786900832689316651615627436586216753242180909820088239490783) (((13 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((2557825311210722969871034905697790268920139922703327987694409219109944205544241642979295165696763783335847925994509453 : Int) * ((13 * 2 ^ 455 : Nat) : Int) - (39271134170413489409040362039504040165783123927200267231727505786900832689316651615627436586216753242180909820088239490783 : Int) * ((495 * 2 ^ 385 : Nat) : Int)) * (((6435 * 2 ^ 455 : Nat) : Int) : Int) = (39256712685765677537420499089875881924527302124936629692182621257070519091645787444093196304959030697929645680253525948658814772196302534351 : Int) * ((495 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G028082F00AtanDown * q11EdgeS002G028082F00AtanH0) - ((q11EdgeS002G028082F00AtanDown * q11EdgeS002G028082F00AtanP6) / (13 : Rat))) = N3.frac (39256712685765677537420499089875881924527302124936629692182621257070519091645787444093196304959030697929645680253525948658814772196302534351) (((6435 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((2557825311210722969871034905697790268920139922703327987694409219109944205544241642979295165696763783335847925994509453 : Int) * ((13 * 2 ^ 455 : Nat) : Int) + (39271134170413489409040362039504040165783123927200267231727505786900832689316651615627436586216753242180909820088239490783 : Int) * ((495 * 2 ^ 385 : Nat) : Int)) * (((6435 * 2 ^ 455 : Nat) : Int) : Int) = (39256712685765716415843327799230396874485721233936393817475309185335078501876516475917558728444130169091866034839235707759536659553398409521 : Int) * ((495 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G028082F00AtanDown * q11EdgeS002G028082F00AtanH0) + ((q11EdgeS002G028082F00AtanDown * q11EdgeS002G028082F00AtanP6) / (13 : Rat))) = N3.frac (39256712685765716415843327799230396874485721233936393817475309185335078501876516475917558728444130169091866034839235707759536659553398409521) (((6435 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((72200506337 : Int) * 34359738368 - (2256265823 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge43 : (q11EdgeS002G028082F00AtanUp - q11EdgeS002G028082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((39256712685765716415843327799230396874485721233936393817475309185335078501876516475917558728444130169091866034839235707759536659553398409521 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 455 : Nat) : Int)) * (((6435 * 2 ^ 455 : Nat) : Int) : Int) = (39256712686310214996216479765215110475406154084022254186739328340035458021568139038043083657773422017946850720662499637280307899321447991601 : Int) * ((6435 * 2 ^ 455 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G028082F00AtanDown * q11EdgeS002G028082F00AtanH0) + ((q11EdgeS002G028082F00AtanDown * q11EdgeS002G028082F00AtanP6) / (13 : Rat))) + (q11EdgeS002G028082F00AtanUp - q11EdgeS002G028082F00AtanDown)) = N3.frac (39256712686310214996216479765215110475406154084022254186739328340035458021568139038043083657773422017946850720662499637280307899321447991601) (((6435 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G028082F00AtanSeries.lo = N3.frac (39256712685765677537420499089875881924527302124936629692182621257070519091645787444093196304959030697929645680253525948658814772196302534351) (((6435 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_b3977a808596f2a9
  have hBridge52 : q11EdgeS002G028082F00AtanSeries.hi = N3.frac (39256712686310214996216479765215110475406154084022254186739328340035458021568139038043083657773422017946850720662499637280307899321447991601) (((6435 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_e2c41d46ed87dc61
  have hInt53 : (((6435 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (39256712685765677537420499089875881924527302124936629692182621257070519091645787444093196304959030697929645680253525948658814772196302534351 : Int) * ((6435 * 2 ^ 455 : Nat) : Int) = (39256712685765677537420499089875881924527302124936629692182621257070519091645787444093196304959030697929645680253525948658814772196302534351 : Int) * ((6435 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G028082F00AtanDown * q11EdgeS002G028082F00AtanH0) - ((q11EdgeS002G028082F00AtanDown * q11EdgeS002G028082F00AtanP6) / (13 : Rat))) = q11EdgeS002G028082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (39256712686310214996216479765215110475406154084022254186739328340035458021568139038043083657773422017946850720662499637280307899321447991601 : Int) * ((6435 * 2 ^ 455 : Nat) : Int) = (39256712686310214996216479765215110475406154084022254186739328340035458021568139038043083657773422017946850720662499637280307899321447991601 : Int) * ((6435 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G028082F00AtanDown * q11EdgeS002G028082F00AtanH0) + ((q11EdgeS002G028082F00AtanDown * q11EdgeS002G028082F00AtanP6) / (13 : Rat))) + (q11EdgeS002G028082F00AtanUp - q11EdgeS002G028082F00AtanDown)) = q11EdgeS002G028082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_25205673e4477c86 : q11EdgeS002G028082F00AtanShifted.lo = N3.frac (39256712685765677537420499089875881924527302124936629692182621257070519091645787444093196304959030697929645680253525948658814772196302534351) (((6435 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS002G028082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2fab142e2a0ce463 : q11EdgeS002G028082F00AtanShifted.hi = N3.frac (39256712686310214996216479765215110475406154084022254186739328340035458021568139038043083657773422017946850720662499637280307899321447991601) (((6435 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS002G028082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082F00AtanShifted_exact : atanS q11EdgeS002G028082F00AtanReduced = q11EdgeS002G028082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G028082F00AtanReduced q11EdgeS002G028082F00AtanRatio q11EdgeS002G028082F00AtanIndex q11EdgeS002G028082F00AtanSeries q11EdgeS002G028082F00AtanShifted
    q11EdgeS002G028082F00AtanIndex_exact q11EdgeS002G028082F00AtanRatio_exact q11EdgeS002G028082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082F00AtanSeries.lo = N3.frac (39256712685765677537420499089875881924527302124936629692182621257070519091645787444093196304959030697929645680253525948658814772196302534351) (((6435 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_b3977a808596f2a9
  have hBridge5 : q11EdgeS002G028082F00AtanSeries.hi = N3.frac (39256712686310214996216479765215110475406154084022254186739328340035458021568139038043083657773422017946850720662499637280307899321447991601) (((6435 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_e2c41d46ed87dc61
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 455 : Nat) : Int) + (39256712685765677537420499089875881924527302124936629692182621257070519091645787444093196304959030697929645680253525948658814772196302534351 : Int) * 1) * (((6435 * 2 ^ 455 : Nat) : Int) : Int) = (39256712685765677537420499089875881924527302124936629692182621257070519091645787444093196304959030697929645680253525948658814772196302534351 : Int) * 1 * ((6435 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G028082F00AtanSeries.lo) = N3.frac (39256712685765677537420499089875881924527302124936629692182621257070519091645787444093196304959030697929645680253525948658814772196302534351) (((6435 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 455 : Nat) : Int) + (39256712686310214996216479765215110475406154084022254186739328340035458021568139038043083657773422017946850720662499637280307899321447991601 : Int) * 1) * (((6435 * 2 ^ 455 : Nat) : Int) : Int) = (39256712686310214996216479765215110475406154084022254186739328340035458021568139038043083657773422017946850720662499637280307899321447991601 : Int) * 1 * ((6435 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G028082F00AtanSeries.hi) = N3.frac (39256712686310214996216479765215110475406154084022254186739328340035458021568139038043083657773422017946850720662499637280307899321447991601) (((6435 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G028082F00AtanShifted.lo = N3.frac (39256712685765677537420499089875881924527302124936629692182621257070519091645787444093196304959030697929645680253525948658814772196302534351) (((6435 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_25205673e4477c86
  have hBridge17 : q11EdgeS002G028082F00AtanShifted.hi = N3.frac (39256712686310214996216479765215110475406154084022254186739328340035458021568139038043083657773422017946850720662499637280307899321447991601) (((6435 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_2fab142e2a0ce463
  have hInt18 : (((6435 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (39256712685765677537420499089875881924527302124936629692182621257070519091645787444093196304959030697929645680253525948658814772196302534351 : Int) * ((6435 * 2 ^ 455 : Nat) : Int) = (39256712685765677537420499089875881924527302124936629692182621257070519091645787444093196304959030697929645680253525948658814772196302534351 : Int) * ((6435 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G028082F00AtanSeries.lo) = q11EdgeS002G028082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (39256712686310214996216479765215110475406154084022254186739328340035458021568139038043083657773422017946850720662499637280307899321447991601 : Int) * ((6435 * 2 ^ 455 : Nat) : Int) = (39256712686310214996216479765215110475406154084022254186739328340035458021568139038043083657773422017946850720662499637280307899321447991601 : Int) * ((6435 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G028082F00AtanSeries.hi) = q11EdgeS002G028082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G028082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_c832b51537c83e6c : q11EdgeS002G028082F00AtanPositive.lo = N3.frac (17188102556571908919859278011486570551106506492346831904000175584258429542433255218968922605177632084489392545138198849503253525376538999960736652009295443) (((122737884521484375 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS002G028082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2d50eff1e90469e1 : q11EdgeS002G028082F00AtanPositive.hi = N3.frac (17188102556582295147691869893762690850806617636021521814294493662544020470117765275087991365038254668402123530086710689503919905230901336776598714527363501) (((122737884521484375 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS002G028082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082F00AtanPositive_exact : atanP q11EdgeS002G028082F00AtanMagnitude = q11EdgeS002G028082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G028082F00AtanMagnitude q11EdgeS002G028082F00AtanReduced q11EdgeS002G028082F00AtanShifted q11EdgeS002G028082F00AtanPositive
    q11EdgeS002G028082F00AtanReduced_exact q11EdgeS002G028082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082F00AtanMagnitude = N3.frac (227252632995733221981) (14922766393750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (14922766393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14922766393749999999 rfl
  have hInt7 : (1 : Int) * 14922766393750000000 < (227252632995733221981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 212329866601983221980 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G028082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G028082F00AtanShifted.lo = N3.frac (39256712685765677537420499089875881924527302124936629692182621257070519091645787444093196304959030697929645680253525948658814772196302534351) (((6435 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_25205673e4477c86
  have hBridge24 : q11EdgeS002G028082F00AtanShifted.hi = N3.frac (39256712686310214996216479765215110475406154084022254186739328340035458021568139038043083657773422017946850720662499637280307899321447991601) (((6435 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_2fab142e2a0ce463
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 455 : Nat) : Int) - (39256712686310214996216479765215110475406154084022254186739328340035458021568139038043083657773422017946850720662499637280307899321447991601 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 455 : Nat) : Int) : Int) = (17188102556571908919859278011486570551106506492346831904000175584258429542433255218968922605177632084489392545138198849503253525376538999960736652009295443 : Int) * 100000000000000000000 * ((6435 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G028082F00AtanShifted.hi) = N3.frac (17188102556571908919859278011486570551106506492346831904000175584258429542433255218968922605177632084489392545138198849503253525376538999960736652009295443) (((122737884521484375 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 455 : Nat) : Int) - (39256712685765677537420499089875881924527302124936629692182621257070519091645787444093196304959030697929645680253525948658814772196302534351 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 455 : Nat) : Int) : Int) = (17188102556582295147691869893762690850806617636021521814294493662544020470117765275087991365038254668402123530086710689503919905230901336776598714527363501 : Int) * 200000000000000000000 * ((6435 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G028082F00AtanShifted.lo) = N3.frac (17188102556582295147691869893762690850806617636021521814294493662544020470117765275087991365038254668402123530086710689503919905230901336776598714527363501) (((122737884521484375 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G028082F00AtanPositive.lo = N3.frac (17188102556571908919859278011486570551106506492346831904000175584258429542433255218968922605177632084489392545138198849503253525376538999960736652009295443) (((122737884521484375 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_c832b51537c83e6c
  have hBridge46 : q11EdgeS002G028082F00AtanPositive.hi = N3.frac (17188102556582295147691869893762690850806617636021521814294493662544020470117765275087991365038254668402123530086710689503919905230901336776598714527363501) (((122737884521484375 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_2d50eff1e90469e1
  have hInt47 : (((122737884521484375 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (17188102556571908919859278011486570551106506492346831904000175584258429542433255218968922605177632084489392545138198849503253525376538999960736652009295443 : Int) * ((122737884521484375 * 2 ^ 455 : Nat) : Int) = (17188102556571908919859278011486570551106506492346831904000175584258429542433255218968922605177632084489392545138198849503253525376538999960736652009295443 : Int) * ((122737884521484375 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G028082F00AtanShifted.hi) = q11EdgeS002G028082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (17188102556582295147691869893762690850806617636021521814294493662544020470117765275087991365038254668402123530086710689503919905230901336776598714527363501 : Int) * ((122737884521484375 * 2 ^ 455 : Nat) : Int) = (17188102556582295147691869893762690850806617636021521814294493662544020470117765275087991365038254668402123530086710689503919905230901336776598714527363501 : Int) * ((122737884521484375 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G028082F00AtanShifted.lo) = q11EdgeS002G028082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G028082F00AtanValue_exact : atanI q11EdgeS002G028082F00AtanArgument = q11EdgeS002G028082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G028082F00AtanArgument q11EdgeS002G028082F00AtanMagnitude q11EdgeS002G028082F00AtanPositive q11EdgeS002G028082F00AtanValue
    q11EdgeS002G028082F00AtanMagnitude_exact q11EdgeS002G028082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082F00AtanArgument = N3.frac (227252632995733221981) (14922766393750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (14922766393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14922766393749999999 rfl
  have hInt7 : (0 : Int) * 14922766393750000000 ≤ (227252632995733221981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 227252632995733221981 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G028082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G028082F00AtanPositive.lo = N3.frac (17188102556571908919859278011486570551106506492346831904000175584258429542433255218968922605177632084489392545138198849503253525376538999960736652009295443) (((122737884521484375 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_c832b51537c83e6c
  have hBridge10 : q11EdgeS002G028082F00AtanPositive.hi = N3.frac (17188102556582295147691869893762690850806617636021521814294493662544020470117765275087991365038254668402123530086710689503919905230901336776598714527363501) (((122737884521484375 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_2d50eff1e90469e1
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1655011828865 : Int) * ((122737884521484375 * 2 ^ 455 : Nat) : Int) ≤ (17188102556571908919859278011486570551106506492346831904000175584258429542433255218968922605177632084489392545138198849503253525376538999960736652009295443 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4841674030962184627144182555290696643457953664921725620365577298379931372364368833657982950571816219490958589779429536128191576229172338804893615829024768 rfl
  have hInt13 : (17188102556571908919859278011486570551106506492346831904000175584258429542433255218968922605177632084489392545138198849503253525376538999960736652009295443 : Int) * 1099511627776 < ((1655011828865 : Int)+1) * ((122737884521484375 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6577288837304979290543558420684179280774668786306037362816525806423325021702319732269847643527472218945337373444014934092255595353189261195106384170975231 rfl
  have hBridge14 : (rdn q11EdgeS002G028082F00AtanPositive.lo) = N3.frac (1655011828865) 1099511627776 := root129_rdn_cert (1655011828865 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1655011828867 : Int)-1) * ((122737884521484375 * 2 ^ 455 : Nat) : Int) < (17188102556582295147691869893762690850806617636021521814294493662544020470117765275087991365038254668402123530086710689503919905230901336776598714527363501 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4842489433360517615957236196581988949100640693443052136877754498030229362816081695352940479146524171384671374497545304294811171562479874730581478160203775 rfl
  have hInt17 : (17188102556582295147691869893762690850806617636021521814294493662544020470117765275087991365038254668402123530086710689503919905230901336776598714527363501 : Int) * 1099511627776 ≤ (1655011828867 : Int) * ((122737884521484375 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6576473434906646301730504779392886975131981757784710846304348606773027031250606870574890114952764267051624588725899165925636000019881725269418521839796224 rfl
  have hBridge18 : (rup q11EdgeS002G028082F00AtanPositive.hi) = N3.frac (1655011828867) 1099511627776 := root129_rup_cert (1655011828867 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G028082F00AtanValue.lo = N3.frac (1655011828865) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G028082F00AtanValue.hi = N3.frac (1655011828867) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1655011828865 : Int) * 1099511627776 = (1655011828865 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G028082F00AtanPositive.lo) = q11EdgeS002G028082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1655011828867 : Int) * 1099511627776 = (1655011828867 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G028082F00AtanPositive.hi) = q11EdgeS002G028082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G028082F00 : EV := ⟨⟨((64243497221 : Rat) / 137438953472), ((513947977773 : Rat) / 1099511627776)⟩, ⟨((2337496336467 : Rat) / 2199023255552), ((2337496336469 : Rat) / 2199023255552)⟩, ⟨((1655011828865 : Rat) / 1099511627776), ((1655011828867 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G028082F00AtU_exact : edge q11EdgeS002G028082F00U q11EdgeS002G028082Y = q11EdgeS002G028082F00 := by
  refine q11Edge082_exact q11EdgeS002G028082F00U q11EdgeS002G028082Y q11EdgeS002G028082F00LogArgument q11EdgeS002G028082F00AtanArgument q11EdgeS002G028082F00LogValue q11EdgeS002G028082F00AtanValue q11EdgeS002G028082F00
    q11EdgeS002G028082F00LogArgument_exact q11EdgeS002G028082F00AtanArgument_exact q11EdgeS002G028082F00LogValue_exact q11EdgeS002G028082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082F00U = N3.frac (227252632995733221981) (78668547729368845000) := rfl
  have hBridge5 : q11EdgeS002G028082Y = N3.frac (2984553278750000) (15733709545873769) := rfl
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
  have hInt17 : 0 < (78668547729368845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78668547729368844999 rfl
  have hInt18 : (0 : Int) * 78668547729368845000 ≤ (227252632995733221981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 227252632995733221981 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G028082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15733709545873769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15733709545873768 rfl
  have hInt22 : (0 : Int) * 15733709545873769 ≤ (2984553278750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2984553278750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G028082F00LogValue.lo = N3.frac (2337496336467) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G028082F00LogValue.hi = N3.frac (2337496336469) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2337496336467 : Int) * (2199023255552 : Int) = (2337496336467 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082F00LogValue.lo) = N3.frac (2337496336467) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2337496336469 : Int) * (2199023255552 : Int) = (2337496336469 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082F00LogValue.hi) = N3.frac (2337496336469) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G028082F00AtanValue.lo = N3.frac (1655011828865) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G028082F00AtanValue.hi = N3.frac (1655011828867) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2337496336467 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (138473080915 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082F00LogValue.lo) - (1 : Rat)) = N3.frac (138473080915) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (34598793187476914994820415488000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (227252632995733221981 : Int) * (138473080915 : Int) * (34598793187476914994820415488000 : Int) = (6293674447392993059425733918523 : Int) * 78668547729368845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G028082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082F00LogValue.lo) - (1 : Rat))) = N3.frac (6293674447392993059425733918523) (34598793187476914994820415488000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15733709545873769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1081212287108653593588137984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2984553278750000 : Int) * (1655011828865 : Int) * (1081212287108653593588137984 : Int) = (308716936263066852569921875 : Int) * 15733709545873769 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G028082Y * q11EdgeS002G028082F00AtanValue.lo) = N3.frac (308716936263066852569921875) (1081212287108653593588137984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (34598793187476914994820415488000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1081212287108653593588137984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (34598793187476914994820415488000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((6293674447392993059425733918523 : Int) * 1081212287108653593588137984 + (308716936263066852569921875 : Int) * 34598793187476914994820415488000) * (34598793187476914994820415488000 : Int) = (16172616407811132341663233918523 : Int) * 34598793187476914994820415488000 * 1081212287108653593588137984 := rfl
  have hBridge57 : ((q11EdgeS002G028082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082F00AtanValue.lo)) = N3.frac (16172616407811132341663233918523) (34598793187476914994820415488000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2337496336469 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (138473080917 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082F00LogValue.hi) - (1 : Rat)) = N3.frac (138473080917) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (172993965937384574974102077440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (227252632995733221981 : Int) * (138473080917 : Int) * (172993965937384574974102077440000 : Int) = (31468372237419470563120136036577 : Int) * 78668547729368845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G028082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082F00LogValue.hi) - (1 : Rat))) = N3.frac (31468372237419470563120136036577) (172993965937384574974102077440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15733709545873769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1081212287108653593588137984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2984553278750000 : Int) * (1655011828867 : Int) * (1081212287108653593588137984 : Int) = (308716936263439921729765625 : Int) * 15733709545873769 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G028082Y * q11EdgeS002G028082F00AtanValue.hi) = N3.frac (308716936263439921729765625) (1081212287108653593588137984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (172993965937384574974102077440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1081212287108653593588137984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (172993965937384574974102077440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((31468372237419470563120136036577 : Int) * 1081212287108653593588137984 + (308716936263439921729765625 : Int) * 172993965937384574974102077440000) * (172993965937384574974102077440000 : Int) = (80863082039569858039882636036577 : Int) * 172993965937384574974102077440000 * 1081212287108653593588137984 := rfl
  have hBridge77 : ((q11EdgeS002G028082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082F00AtanValue.hi)) = N3.frac (80863082039569858039882636036577) (172993965937384574974102077440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (34598793187476914994820415488000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (513947977768 : Int) * 34598793187476914994820415488000 ≤ (16172616407811132341663233918523 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32248598384712174588331816910848 rfl
  have hInt80 : (16172616407811132341663233918523 : Int) * 1099511627776 < ((513947977768 : Int)+1) * 34598793187476914994820415488000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2350194802764740406488598577151 rfl
  have hBridge81 : (rdn ((q11EdgeS002G028082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082F00AtanValue.lo))) = N3.frac (513947977768) 1099511627776 := root129_rdn_cert (513947977768 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (172993965937384574974102077440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((513947977773 : Int)-1) * 172993965937384574974102077440000 < (80863082039569858039882636036577 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34631973691115904782391681482751 rfl
  have hInt84 : (80863082039569858039882636036577 : Int) * 1099511627776 ≤ (513947977773 : Int) * 172993965937384574974102077440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 138361992246268670191710395957248 rfl
  have hBridge85 : (rup ((q11EdgeS002G028082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082F00AtanValue.hi))) = N3.frac (513947977773) 1099511627776 := root129_rup_cert (513947977773 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G028082F00.g.lo = N3.frac (64243497221) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (513947977768 : Int) * 137438953472 = (64243497221 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G028082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082F00AtanValue.lo))) = q11EdgeS002G028082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G028082F00.g.hi = N3.frac (513947977773) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (513947977773 : Int) * 1099511627776 = (513947977773 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G028082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082F00AtanValue.hi))) = q11EdgeS002G028082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G028082F00.l.lo = N3.frac (2337496336467) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2337496336467 : Int) * 2199023255552 = (2337496336467 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082F00LogValue.lo) = q11EdgeS002G028082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G028082F00.l.hi = N3.frac (2337496336469) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2337496336469 : Int) * 2199023255552 = (2337496336469 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082F00LogValue.hi) = q11EdgeS002G028082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G028082F00.a.lo = N3.frac (1655011828865) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1655011828865 : Int) * 1099511627776 = (1655011828865 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G028082F00AtanValue.lo = q11EdgeS002G028082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G028082F00.a.hi = N3.frac (1655011828867) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1655011828867 : Int) * 1099511627776 = (1655011828867 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G028082F00AtanValue.hi = q11EdgeS002G028082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G028082F00_exact : edge (q11EdgeS002G028082X + frequencyEdge 0) q11EdgeS002G028082Y = q11EdgeS002G028082F00 := by
  rw [q11EdgeS002G028082F00U_exact]
  exact q11EdgeS002G028082F00AtU_exact

end Li2Lean.P0.Q11Data
end
