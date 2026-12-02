/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G031.Coordinates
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
def q11EdgeS001G031082F03U : Rat := ((1183298887682861367909 : Rat) / 200602689021094205000)
def q11EdgeS001G031082F03LogArgument : Rat := ((1400828369890600986798434082348550655032281 : Rat) / 40241438842493829491079455484582025000000)
def q11EdgeS001G031082F03AtanArgument : Rat := ((394432962560953789303 : Rat) / 8380614530000000000)
theorem q11EdgeS001G031082F03U_exact : q11EdgeS001G031082X + frequencyEdge 3 = q11EdgeS001G031082F03U := by
  have hBridge1 : q11EdgeS001G031082X = N3.frac (481189476109031650409) (200602689021094205000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481189476109031650409 : Int) * 2 + (7 : Int) * 200602689021094205000) * (200602689021094205000 : Int) = (1183298887682861367909 : Int) * 200602689021094205000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G031082X + frequencyEdge 3) = N3.frac (1183298887682861367909) (200602689021094205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G031082F03U = N3.frac (1183298887682861367909) (200602689021094205000) := rfl
  have hInt9 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1183298887682861367909 : Int) * 200602689021094205000 = (1183298887682861367909 : Int) * 200602689021094205000 := rfl
  have hBridge12 : (q11EdgeS001G031082X + frequencyEdge 3) = q11EdgeS001G031082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G031082F03LogArgument_exact : q11EdgeS001G031082F03U ^ 2 + q11EdgeS001G031082Y ^ 2 = q11EdgeS001G031082F03LogArgument := by
  have hBridge1 : q11EdgeS001G031082F03U = N3.frac (1183298887682861367909) (200602689021094205000) := rfl
  have hInt2 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40241438842493829491079455484582025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1183298887682861367909 : Int) * (1183298887682861367909 : Int) * (40241438842493829491079455484582025000000 : Int) = (1400196257591496962710334082348550655032281 : Int) * 200602689021094205000 * 200602689021094205000 := rfl
  have hBridge6 : (q11EdgeS001G031082F03U * q11EdgeS001G031082F03U) = N3.frac (1400196257591496962710334082348550655032281) (40241438842493829491079455484582025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082F03U ^ 2) = (q11EdgeS001G031082F03U * q11EdgeS001G031082F03U) := pow_two q11EdgeS001G031082F03U
  have hBridge8 : (q11EdgeS001G031082F03U ^ 2) = N3.frac (1400196257591496962710334082348550655032281) (40241438842493829491079455484582025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082Y = N3.frac (5028368718000000) (40120537804218841) := rfl
  have hInt10 : (40120537804218841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40120537804218841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1609657553699753179643178219383281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5028368718000000 : Int) * (5028368718000000 : Int) * (1609657553699753179643178219383281 : Int) = (25284491964160963524000000000000 : Int) * 40120537804218841 * 40120537804218841 := rfl
  have hBridge14 : (q11EdgeS001G031082Y * q11EdgeS001G031082Y) = N3.frac (25284491964160963524000000000000) (1609657553699753179643178219383281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G031082Y ^ 2) = (q11EdgeS001G031082Y * q11EdgeS001G031082Y) := pow_two q11EdgeS001G031082Y
  have hBridge16 : (q11EdgeS001G031082Y ^ 2) = N3.frac (25284491964160963524000000000000) (1609657553699753179643178219383281) := hBridge15.trans hBridge14
  have hInt17 : (40241438842493829491079455484582025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1609657553699753179643178219383281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40241438842493829491079455484582025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1400196257591496962710334082348550655032281 : Int) * 1609657553699753179643178219383281 + (25284491964160963524000000000000 : Int) * 40241438842493829491079455484582025000000) * (40241438842493829491079455484582025000000 : Int) = (1400828369890600986798434082348550655032281 : Int) * 40241438842493829491079455484582025000000 * 1609657553699753179643178219383281 := rfl
  have hBridge21 : ((q11EdgeS001G031082F03U ^ 2) + (q11EdgeS001G031082Y ^ 2)) = N3.frac (1400828369890600986798434082348550655032281) (40241438842493829491079455484582025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G031082F03LogArgument = N3.frac (1400828369890600986798434082348550655032281) (40241438842493829491079455484582025000000) := rfl
  have hInt23 : (40241438842493829491079455484582025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40241438842493829491079455484582025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1400828369890600986798434082348550655032281 : Int) * 40241438842493829491079455484582025000000 = (1400828369890600986798434082348550655032281 : Int) * 40241438842493829491079455484582025000000 := rfl
  have hBridge26 : ((q11EdgeS001G031082F03U ^ 2) + (q11EdgeS001G031082Y ^ 2)) = q11EdgeS001G031082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G031082F03AtanArgument_exact : q11EdgeS001G031082F03U / q11EdgeS001G031082Y = q11EdgeS001G031082F03AtanArgument := by
  have hBridge1 : q11EdgeS001G031082F03U = N3.frac (1183298887682861367909) (200602689021094205000) := rfl
  have hBridge2 : q11EdgeS001G031082Y = N3.frac (5028368718000000) (40120537804218841) := rfl
  have hInt3 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40120537804218841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8380614530000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5028368718000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1183298887682861367909 : Int) * 40120537804218841 * (8380614530000000000 : Int) = (394432962560953789303 : Int) * 200602689021094205000 * (5028368718000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G031082F03U / q11EdgeS001G031082Y) = N3.frac (394432962560953789303) (8380614530000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G031082F03AtanArgument = N3.frac (394432962560953789303) (8380614530000000000) := rfl
  have hInt10 : (8380614530000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8380614530000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (394432962560953789303 : Int) * 8380614530000000000 = (394432962560953789303 : Int) * 8380614530000000000 := rfl
  have hBridge13 : (q11EdgeS001G031082F03U / q11EdgeS001G031082Y) = q11EdgeS001G031082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G031082F03LogK : Int := 5
def q11EdgeS001G031082F03LogDown : Rat := ((149510360689 : Rat) / 137438953472)
def q11EdgeS001G031082F03LogUp : Rat := ((1196082885513 : Rat) / 1099511627776)
def q11EdgeS001G031082F03LogY : Rat := ((12071407217 : Rat) / 286949314161)
theorem q11EdgeS001G031082F03LogK_exact : logRed q11EdgeS001G031082F03LogArgument = q11EdgeS001G031082F03LogK := by
  have hBridge1 : q11EdgeS001G031082F03LogArgument = N3.frac (1400828369890600986798434082348550655032281) (40241438842493829491079455484582025000000) := rfl
  have hInt2 : (40241438842493829491079455484582025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-15915990588374385754511295062540521625879 : Int) * 1400828369890600986798434082348550655032281 + (554045078715305303061127886020022654782054 : Int) * 40241438842493829491079455484582025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G031082F03LogArgument.num = (1400828369890600986798434082348550655032281 : Int) ∧ q11EdgeS001G031082F03LogArgument.den = (40241438842493829491079455484582025000000 : Nat) := N3.canonical hInt2 (-15915990588374385754511295062540521625879) (554045078715305303061127886020022654782054) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1400828369890600986798434082348550655032281 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1400828369890600986798434082348550655032281 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1400828369890600986798434082348550655032281 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40241438842493829491079455484582025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40241438842493829491079455484582025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40241438842493829491079455484582025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt12 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt13 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge14 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (6 : Int) = (64 : Rat) := hBridge14
  have hBridge16 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge15.trans hBridge11
  have hInt17 : (40241438842493829491079455484582025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2575452085919605087429085151013249600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1400828369890600986798434082348550655032281 : Int) * 1 * (2575452085919605087429085151013249600000000 : Int) = (1400828369890600986798434082348550655032281 : Int) * 40241438842493829491079455484582025000000 * (64 : Int) := rfl
  have hBridge22 : (q11EdgeS001G031082F03LogArgument / pow2z (6 : Int)) = N3.frac (1400828369890600986798434082348550655032281) (2575452085919605087429085151013249600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (2575452085919605087429085151013249600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2575452085919605087429085151013249599999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1400828369890600986798434082348550655032281 : Int) * 3 ≤ (4 : Int) * 2575452085919605087429085151013249600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6099323234006617389321038357007346434903157 rfl
  have hBridge42 : (q11EdgeS001G031082F03LogArgument / pow2z (6 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (2575452085919605087429085151013249600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2575452085919605087429085151013249599999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (1400828369890600986798434082348550655032281 : Int) * 3 < (2 : Int) * 2575452085919605087429085151013249600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 948419062167407214462868054980847234903156 rfl
  have hBridge46 : (q11EdgeS001G031082F03LogArgument / pow2z (6 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 134 = 6 := rfl
  have he : (Nat.log2 q11EdgeS001G031082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G031082F03LogArgument.den : Int) = 6 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1400828369890600986798434082348550655032281 : Int) - (Nat.log2 40241438842493829491079455484582025000000 : Int)) = 6
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS001G031082F03LogArgument 6 he hBridge42 hBridge46
theorem q11EdgeS001G031082F03LogDown_exact : rdn (q11EdgeS001G031082F03LogArgument / pow2z q11EdgeS001G031082F03LogK) = q11EdgeS001G031082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G031082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G031082F03LogK]
  have hBridge8 : pow2z q11EdgeS001G031082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082F03LogArgument = N3.frac (1400828369890600986798434082348550655032281) (40241438842493829491079455484582025000000) := rfl
  have hInt10 : (40241438842493829491079455484582025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1287726042959802543714542575506624800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1400828369890600986798434082348550655032281 : Int) * 1 * (1287726042959802543714542575506624800000000 : Int) = (1400828369890600986798434082348550655032281 : Int) * 40241438842493829491079455484582025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082F03LogArgument / pow2z q11EdgeS001G031082F03LogK) = N3.frac (1400828369890600986798434082348550655032281) (1287726042959802543714542575506624800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1287726042959802543714542575506624800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1196082885512 : Int) * 1287726042959802543714542575506624800000000 ≤ (1400828369890600986798434082348550655032281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 905018525810542141751833652994430536237056 rfl
  have hInt18 : (1400828369890600986798434082348550655032281 : Int) * 1099511627776 < ((1196082885512 : Int)+1) * 1287726042959802543714542575506624800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 382707517149260401962708922512194263762943 rfl
  have hBridge19 : (rdn (q11EdgeS001G031082F03LogArgument / pow2z q11EdgeS001G031082F03LogK)) = N3.frac (1196082885512) 1099511627776 := root129_rdn_cert (1196082885512 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G031082F03LogDown = N3.frac (149510360689) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1196082885512 : Int) * 137438953472 = (149510360689 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G031082F03LogArgument / pow2z q11EdgeS001G031082F03LogK)) = q11EdgeS001G031082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G031082F03LogUp_exact : rup (q11EdgeS001G031082F03LogArgument / pow2z q11EdgeS001G031082F03LogK) = q11EdgeS001G031082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G031082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G031082F03LogK]
  have hBridge8 : pow2z q11EdgeS001G031082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082F03LogArgument = N3.frac (1400828369890600986798434082348550655032281) (40241438842493829491079455484582025000000) := rfl
  have hInt10 : (40241438842493829491079455484582025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1287726042959802543714542575506624800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1400828369890600986798434082348550655032281 : Int) * 1 * (1287726042959802543714542575506624800000000 : Int) = (1400828369890600986798434082348550655032281 : Int) * 40241438842493829491079455484582025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082F03LogArgument / pow2z q11EdgeS001G031082F03LogK) = N3.frac (1400828369890600986798434082348550655032281) (1287726042959802543714542575506624800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1287726042959802543714542575506624800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1196082885513 : Int)-1) * 1287726042959802543714542575506624800000000 < (1400828369890600986798434082348550655032281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 905018525810542141751833652994430536237055 rfl
  have hInt18 : (1400828369890600986798434082348550655032281 : Int) * 1099511627776 ≤ (1196082885513 : Int) * 1287726042959802543714542575506624800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 382707517149260401962708922512194263762944 rfl
  have hBridge19 : (rup (q11EdgeS001G031082F03LogArgument / pow2z q11EdgeS001G031082F03LogK)) = N3.frac (1196082885513) 1099511627776 := root129_rup_cert (1196082885513 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G031082F03LogUp = N3.frac (1196082885513) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1196082885513 : Int) * 1099511627776 = (1196082885513 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G031082F03LogArgument / pow2z q11EdgeS001G031082F03LogK)) = q11EdgeS001G031082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G031082F03LogY_exact : logCoordinate q11EdgeS001G031082F03LogDown = q11EdgeS001G031082F03LogY := by
  have hBridge1 : q11EdgeS001G031082F03LogDown = N3.frac (149510360689) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((149510360689 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (12071407217 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS001G031082F03LogDown - (1 : Rat)) = N3.frac (12071407217) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((149510360689 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (286949314161 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS001G031082F03LogDown + (1 : Rat)) = N3.frac (286949314161) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (286949314161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (286949314161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12071407217 : Int) * 137438953472 * (286949314161 : Int) = (12071407217 : Int) * 137438953472 * (286949314161 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G031082F03LogDown - (1 : Rat)) / (q11EdgeS001G031082F03LogDown + (1 : Rat))) = N3.frac (12071407217) (286949314161) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G031082F03LogDown = ((q11EdgeS001G031082F03LogDown - (1 : Rat)) / (q11EdgeS001G031082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G031082F03LogDown = N3.frac (12071407217) (286949314161) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G031082F03LogY = N3.frac (12071407217) (286949314161) := rfl
  have hInt23 : (286949314161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (286949314161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12071407217 : Int) * 286949314161 = (12071407217 : Int) * 286949314161 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G031082F03LogDown = q11EdgeS001G031082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G031082F03LogH0 : Rat := ((1458038630366236826792194740343896019024755042102002334607030349063248169733430437112520891153763407100603968088314252 : Rat) / 1457178115669852948289824527903477623470168568276991821189921419645420412385021917963192593179162308053252524702236385)
def q11EdgeS001G031082F03LogH1 : Rat := ((5905307139701507926756951401524419233398855804652055699003251772092112030713227157334255483403 : Rat) / 17697106241450519168827337366472141391399746897045907444830795355323737634555410138979727741185)
def q11EdgeS001G031082F03LogH2 : Rat := ((43039901352782715498423766277321487384784501627397567417297828413669472 : Rat) / 214927445007103430566883320129927731072679229875560799838378548134749985)
def q11EdgeS001G031082F03LogH3 : Rat := ((74681268858375552628116610407489321158191176055 : Rat) / 522049265987739891966240869300131850247332236557)
def q11EdgeS001G031082F03LogH4 : Rat := ((100783385302437642626548 : Rat) / 905738997872151026473131)
def q11EdgeS001G031082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G031082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G031082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G031082F03LogP1 : Rat := ((145718872198639685089 : Rat) / 82339908897468275133921)
def q11EdgeS001G031082F03LogP2 : Rat := ((21233989714843485730666323708257088937921 : Rat) / 6779860597243375220340790510391322730484834241)
def q11EdgeS001G031082F03LogP3 : Rat := ((3094193033524507427360367413616703697583049000792492910359969 : Rat) / 558253103914554365108787844493318782006959038637820259320463761388961)
def q11EdgeS001G031082F03LogP4 : Rat := ((450882319210078936454460452152488428730190459754327916907528699784137347791802241 : Rat) / 45966509718053296542408668484343224393246095836482876480079987935905812037806260101246046081)
def q11EdgeS001G031082F03LogP5 : Rat := ((65702063049599755551191711628416652232590599831243514242466636159523997471643778448479418688004484449 : Rat) / 3784878222519098566986557215333708112909528748771407327766029661416676395805251734969331410854967033904552012213601)
def q11EdgeS001G031082F03LogP6 : Rat := ((9574030528711593544265512904422258925884967028377620785868000931197507965815770607236083364623770143932813860769157680961 : Rat) / 311646528030234234204761180253691366739577507778318313810521031183074168668589093237354361317626343716885064440175631885358931035932659521)
theorem q11EdgeS001G031082F03LogH6_exact : hsum (q11EdgeS001G031082F03LogY ^ 2) 6 0 = q11EdgeS001G031082F03LogH6 := by
  have hBridge1 : q11EdgeS001G031082F03LogY = N3.frac (12071407217) (286949314161) := rfl
  have hInt2 : (286949314161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (286949314161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (82339908897468275133921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12071407217 : Int) * (12071407217 : Int) * (82339908897468275133921 : Int) = (145718872198639685089 : Int) * 286949314161 * 286949314161 := rfl
  have hBridge6 : (q11EdgeS001G031082F03LogY * q11EdgeS001G031082F03LogY) = N3.frac (145718872198639685089) (82339908897468275133921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082F03LogY ^ 2) = (q11EdgeS001G031082F03LogY * q11EdgeS001G031082F03LogY) := pow_two q11EdgeS001G031082F03LogY
  have hBridge8 : (q11EdgeS001G031082F03LogY ^ 2) = N3.frac (145718872198639685089) (82339908897468275133921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G031082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G031082F03LogH5_exact : hsum (q11EdgeS001G031082F03LogY ^ 2) 5 1 = q11EdgeS001G031082F03LogH5 := by
  have hBridge1 : q11EdgeS001G031082F03LogY = N3.frac (12071407217) (286949314161) := rfl
  have hInt2 : (286949314161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (286949314161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (82339908897468275133921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12071407217 : Int) * (12071407217 : Int) * (82339908897468275133921 : Int) = (145718872198639685089 : Int) * 286949314161 * 286949314161 := rfl
  have hBridge6 : (q11EdgeS001G031082F03LogY * q11EdgeS001G031082F03LogY) = N3.frac (145718872198639685089) (82339908897468275133921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082F03LogY ^ 2) = (q11EdgeS001G031082F03LogY * q11EdgeS001G031082F03LogY) := pow_two q11EdgeS001G031082F03LogY
  have hBridge8 : (q11EdgeS001G031082F03LogY ^ 2) = N3.frac (145718872198639685089) (82339908897468275133921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (82339908897468275133921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (145718872198639685089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 82339908897468275133921 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G031082F03LogY ^ 2) * q11EdgeS001G031082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G031082F03LogY ^ 2) * q11EdgeS001G031082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G031082F03LogY ^ 2) * q11EdgeS001G031082F03LogH6)) = q11EdgeS001G031082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082F03LogY ^ 2) 5 0 q11EdgeS001G031082F03LogH6 q11EdgeS001G031082F03LogH5 q11EdgeS001G031082F03LogH6_exact hBridge32
theorem q11EdgeS001G031082F03LogH4_exact : hsum (q11EdgeS001G031082F03LogY ^ 2) 4 2 = q11EdgeS001G031082F03LogH4 := by
  have hBridge1 : q11EdgeS001G031082F03LogY = N3.frac (12071407217) (286949314161) := rfl
  have hInt2 : (286949314161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (286949314161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (82339908897468275133921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12071407217 : Int) * (12071407217 : Int) * (82339908897468275133921 : Int) = (145718872198639685089 : Int) * 286949314161 * 286949314161 := rfl
  have hBridge6 : (q11EdgeS001G031082F03LogY * q11EdgeS001G031082F03LogY) = N3.frac (145718872198639685089) (82339908897468275133921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082F03LogY ^ 2) = (q11EdgeS001G031082F03LogY * q11EdgeS001G031082F03LogY) := pow_two q11EdgeS001G031082F03LogY
  have hBridge8 : (q11EdgeS001G031082F03LogY ^ 2) = N3.frac (145718872198639685089) (82339908897468275133921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082F03LogH4 = N3.frac (100783385302437642626548) (905738997872151026473131) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (82339908897468275133921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (905738997872151026473131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (145718872198639685089 : Int) * (1 : Int) * (905738997872151026473131 : Int) = (145718872198639685089 : Int) * 82339908897468275133921 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G031082F03LogY ^ 2) * q11EdgeS001G031082F03LogH5) = N3.frac (145718872198639685089) (905738997872151026473131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (905738997872151026473131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (905738997872151026473131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 905738997872151026473131 + (145718872198639685089 : Int) * 9) * (905738997872151026473131 : Int) = (100783385302437642626548 : Int) * 9 * 905738997872151026473131 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G031082F03LogY ^ 2) * q11EdgeS001G031082F03LogH5)) = N3.frac (100783385302437642626548) (905738997872151026473131) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (905738997872151026473131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (905738997872151026473131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (100783385302437642626548 : Int) * 905738997872151026473131 = (100783385302437642626548 : Int) * 905738997872151026473131 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G031082F03LogY ^ 2) * q11EdgeS001G031082F03LogH5)) = q11EdgeS001G031082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082F03LogY ^ 2) 4 1 q11EdgeS001G031082F03LogH5 q11EdgeS001G031082F03LogH4 q11EdgeS001G031082F03LogH5_exact hBridge32
theorem q11EdgeS001G031082F03LogH3_exact : hsum (q11EdgeS001G031082F03LogY ^ 2) 3 3 = q11EdgeS001G031082F03LogH3 := by
  have hBridge1 : q11EdgeS001G031082F03LogY = N3.frac (12071407217) (286949314161) := rfl
  have hInt2 : (286949314161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (286949314161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (82339908897468275133921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12071407217 : Int) * (12071407217 : Int) * (82339908897468275133921 : Int) = (145718872198639685089 : Int) * 286949314161 * 286949314161 := rfl
  have hBridge6 : (q11EdgeS001G031082F03LogY * q11EdgeS001G031082F03LogY) = N3.frac (145718872198639685089) (82339908897468275133921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082F03LogY ^ 2) = (q11EdgeS001G031082F03LogY * q11EdgeS001G031082F03LogY) := pow_two q11EdgeS001G031082F03LogY
  have hBridge8 : (q11EdgeS001G031082F03LogY ^ 2) = N3.frac (145718872198639685089) (82339908897468275133921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082F03LogH3 = N3.frac (74681268858375552628116610407489321158191176055) (522049265987739891966240869300131850247332236557) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082F03LogH4 = N3.frac (100783385302437642626548) (905738997872151026473131) := rfl
  have hInt19 : (82339908897468275133921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (905738997872151026473131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (74578466569677127423748695614304550035333176651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (145718872198639685089 : Int) * (100783385302437642626548 : Int) * (74578466569677127423748695614304550035333176651 : Int) = (14686041242632172052559256169253017551142772 : Int) * 82339908897468275133921 * 905738997872151026473131 := rfl
  have hBridge23 : ((q11EdgeS001G031082F03LogY ^ 2) * q11EdgeS001G031082F03LogH4) = N3.frac (14686041242632172052559256169253017551142772) (74578466569677127423748695614304550035333176651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (74578466569677127423748695614304550035333176651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (522049265987739891966240869300131850247332236557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 74578466569677127423748695614304550035333176651 + (14686041242632172052559256169253017551142772 : Int) * 7) * (522049265987739891966240869300131850247332236557 : Int) = (74681268858375552628116610407489321158191176055 : Int) * 7 * 74578466569677127423748695614304550035333176651 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G031082F03LogY ^ 2) * q11EdgeS001G031082F03LogH4)) = N3.frac (74681268858375552628116610407489321158191176055) (522049265987739891966240869300131850247332236557) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (522049265987739891966240869300131850247332236557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (522049265987739891966240869300131850247332236557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (74681268858375552628116610407489321158191176055 : Int) * 522049265987739891966240869300131850247332236557 = (74681268858375552628116610407489321158191176055 : Int) * 522049265987739891966240869300131850247332236557 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G031082F03LogY ^ 2) * q11EdgeS001G031082F03LogH4)) = q11EdgeS001G031082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082F03LogY ^ 2) 3 2 q11EdgeS001G031082F03LogH4 q11EdgeS001G031082F03LogH3 q11EdgeS001G031082F03LogH4_exact hBridge32
theorem q11EdgeS001G031082F03LogH2_exact : hsum (q11EdgeS001G031082F03LogY ^ 2) 2 4 = q11EdgeS001G031082F03LogH2 := by
  have hBridge1 : q11EdgeS001G031082F03LogY = N3.frac (12071407217) (286949314161) := rfl
  have hInt2 : (286949314161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (286949314161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (82339908897468275133921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12071407217 : Int) * (12071407217 : Int) * (82339908897468275133921 : Int) = (145718872198639685089 : Int) * 286949314161 * 286949314161 := rfl
  have hBridge6 : (q11EdgeS001G031082F03LogY * q11EdgeS001G031082F03LogY) = N3.frac (145718872198639685089) (82339908897468275133921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082F03LogY ^ 2) = (q11EdgeS001G031082F03LogY * q11EdgeS001G031082F03LogY) := pow_two q11EdgeS001G031082F03LogY
  have hBridge8 : (q11EdgeS001G031082F03LogY ^ 2) = N3.frac (145718872198639685089) (82339908897468275133921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082F03LogH2 = N3.frac (43039901352782715498423766277321487384784501627397567417297828413669472) (214927445007103430566883320129927731072679229875560799838378548134749985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082F03LogH3 = N3.frac (74681268858375552628116610407489321158191176055) (522049265987739891966240869300131850247332236557) := rfl
  have hInt19 : (82339908897468275133921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (522049265987739891966240869300131850247332236557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42985489001420686113376664025985546214535845975112159967675709626949997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (145718872198639685089 : Int) * (74681268858375552628116610407489321158191176055 : Int) * (42985489001420686113376664025985546214535845975112159967675709626949997 : Int) = (10882470272405877009420450267188234049731130457081489924423757343895 : Int) * 82339908897468275133921 * 522049265987739891966240869300131850247332236557 := rfl
  have hBridge23 : ((q11EdgeS001G031082F03LogY ^ 2) * q11EdgeS001G031082F03LogH3) = N3.frac (10882470272405877009420450267188234049731130457081489924423757343895) (42985489001420686113376664025985546214535845975112159967675709626949997) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42985489001420686113376664025985546214535845975112159967675709626949997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (214927445007103430566883320129927731072679229875560799838378548134749985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42985489001420686113376664025985546214535845975112159967675709626949997 + (10882470272405877009420450267188234049731130457081489924423757343895 : Int) * 5) * (214927445007103430566883320129927731072679229875560799838378548134749985 : Int) = (43039901352782715498423766277321487384784501627397567417297828413669472 : Int) * 5 * 42985489001420686113376664025985546214535845975112159967675709626949997 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G031082F03LogY ^ 2) * q11EdgeS001G031082F03LogH3)) = N3.frac (43039901352782715498423766277321487384784501627397567417297828413669472) (214927445007103430566883320129927731072679229875560799838378548134749985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (214927445007103430566883320129927731072679229875560799838378548134749985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (214927445007103430566883320129927731072679229875560799838378548134749985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (43039901352782715498423766277321487384784501627397567417297828413669472 : Int) * 214927445007103430566883320129927731072679229875560799838378548134749985 = (43039901352782715498423766277321487384784501627397567417297828413669472 : Int) * 214927445007103430566883320129927731072679229875560799838378548134749985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G031082F03LogY ^ 2) * q11EdgeS001G031082F03LogH3)) = q11EdgeS001G031082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082F03LogY ^ 2) 2 3 q11EdgeS001G031082F03LogH3 q11EdgeS001G031082F03LogH2 q11EdgeS001G031082F03LogH3_exact hBridge32
theorem q11EdgeS001G031082F03LogH1_exact : hsum (q11EdgeS001G031082F03LogY ^ 2) 1 5 = q11EdgeS001G031082F03LogH1 := by
  have hBridge1 : q11EdgeS001G031082F03LogY = N3.frac (12071407217) (286949314161) := rfl
  have hInt2 : (286949314161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (286949314161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (82339908897468275133921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12071407217 : Int) * (12071407217 : Int) * (82339908897468275133921 : Int) = (145718872198639685089 : Int) * 286949314161 * 286949314161 := rfl
  have hBridge6 : (q11EdgeS001G031082F03LogY * q11EdgeS001G031082F03LogY) = N3.frac (145718872198639685089) (82339908897468275133921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082F03LogY ^ 2) = (q11EdgeS001G031082F03LogY * q11EdgeS001G031082F03LogY) := pow_two q11EdgeS001G031082F03LogY
  have hBridge8 : (q11EdgeS001G031082F03LogY ^ 2) = N3.frac (145718872198639685089) (82339908897468275133921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082F03LogH1 = N3.frac (5905307139701507926756951401524419233398855804652055699003251772092112030713227157334255483403) (17697106241450519168827337366472141391399746897045907444830795355323737634555410138979727741185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082F03LogH2 = N3.frac (43039901352782715498423766277321487384784501627397567417297828413669472) (214927445007103430566883320129927731072679229875560799838378548134749985) := rfl
  have hInt19 : (82339908897468275133921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (214927445007103430566883320129927731072679229875560799838378548134749985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17697106241450519168827337366472141391399746897045907444830795355323737634555410138979727741185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (145718872198639685089 : Int) * (43039901352782715498423766277321487384784501627397567417297828413669472 : Int) * (17697106241450519168827337366472141391399746897045907444830795355323737634555410138979727741185 : Int) = (6271725884668203814505612700372102932273505636753217392986653650866152528090444341012903008 : Int) * 82339908897468275133921 * 214927445007103430566883320129927731072679229875560799838378548134749985 := rfl
  have hBridge23 : ((q11EdgeS001G031082F03LogY ^ 2) * q11EdgeS001G031082F03LogH2) = N3.frac (6271725884668203814505612700372102932273505636753217392986653650866152528090444341012903008) (17697106241450519168827337366472141391399746897045907444830795355323737634555410138979727741185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17697106241450519168827337366472141391399746897045907444830795355323737634555410138979727741185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17697106241450519168827337366472141391399746897045907444830795355323737634555410138979727741185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17697106241450519168827337366472141391399746897045907444830795355323737634555410138979727741185 + (6271725884668203814505612700372102932273505636753217392986653650866152528090444341012903008 : Int) * 3) * (17697106241450519168827337366472141391399746897045907444830795355323737634555410138979727741185 : Int) = (5905307139701507926756951401524419233398855804652055699003251772092112030713227157334255483403 : Int) * 3 * 17697106241450519168827337366472141391399746897045907444830795355323737634555410138979727741185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G031082F03LogY ^ 2) * q11EdgeS001G031082F03LogH2)) = N3.frac (5905307139701507926756951401524419233398855804652055699003251772092112030713227157334255483403) (17697106241450519168827337366472141391399746897045907444830795355323737634555410138979727741185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17697106241450519168827337366472141391399746897045907444830795355323737634555410138979727741185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17697106241450519168827337366472141391399746897045907444830795355323737634555410138979727741185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5905307139701507926756951401524419233398855804652055699003251772092112030713227157334255483403 : Int) * 17697106241450519168827337366472141391399746897045907444830795355323737634555410138979727741185 = (5905307139701507926756951401524419233398855804652055699003251772092112030713227157334255483403 : Int) * 17697106241450519168827337366472141391399746897045907444830795355323737634555410138979727741185 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G031082F03LogY ^ 2) * q11EdgeS001G031082F03LogH2)) = q11EdgeS001G031082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082F03LogY ^ 2) 1 4 q11EdgeS001G031082F03LogH2 q11EdgeS001G031082F03LogH1 q11EdgeS001G031082F03LogH2_exact hBridge32
theorem q11EdgeS001G031082F03LogH0_exact : hsum (q11EdgeS001G031082F03LogY ^ 2) 0 6 = q11EdgeS001G031082F03LogH0 := by
  have hBridge1 : q11EdgeS001G031082F03LogY = N3.frac (12071407217) (286949314161) := rfl
  have hInt2 : (286949314161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (286949314161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (82339908897468275133921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12071407217 : Int) * (12071407217 : Int) * (82339908897468275133921 : Int) = (145718872198639685089 : Int) * 286949314161 * 286949314161 := rfl
  have hBridge6 : (q11EdgeS001G031082F03LogY * q11EdgeS001G031082F03LogY) = N3.frac (145718872198639685089) (82339908897468275133921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082F03LogY ^ 2) = (q11EdgeS001G031082F03LogY * q11EdgeS001G031082F03LogY) := pow_two q11EdgeS001G031082F03LogY
  have hBridge8 : (q11EdgeS001G031082F03LogY ^ 2) = N3.frac (145718872198639685089) (82339908897468275133921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082F03LogH0 = N3.frac (1458038630366236826792194740343896019024755042102002334607030349063248169733430437112520891153763407100603968088314252) (1457178115669852948289824527903477623470168568276991821189921419645420412385021917963192593179162308053252524702236385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082F03LogH1 = N3.frac (5905307139701507926756951401524419233398855804652055699003251772092112030713227157334255483403) (17697106241450519168827337366472141391399746897045907444830795355323737634555410138979727741185) := rfl
  have hInt19 : (82339908897468275133921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17697106241450519168827337366472141391399746897045907444830795355323737634555410138979727741185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1457178115669852948289824527903477623470168568276991821189921419645420412385021917963192593179162308053252524702236385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (145718872198639685089 : Int) * (5905307139701507926756951401524419233398855804652055699003251772092112030713227157334255483403 : Int) * (1457178115669852948289824527903477623470168568276991821189921419645420412385021917963192593179162308053252524702236385 : Int) = (860514696383878502370212440418395554586473825010513417108929417827757348408519149328297974601099047351443386077867 : Int) * 82339908897468275133921 * 17697106241450519168827337366472141391399746897045907444830795355323737634555410138979727741185 := rfl
  have hBridge23 : ((q11EdgeS001G031082F03LogY ^ 2) * q11EdgeS001G031082F03LogH1) = N3.frac (860514696383878502370212440418395554586473825010513417108929417827757348408519149328297974601099047351443386077867) (1457178115669852948289824527903477623470168568276991821189921419645420412385021917963192593179162308053252524702236385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1457178115669852948289824527903477623470168568276991821189921419645420412385021917963192593179162308053252524702236385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1457178115669852948289824527903477623470168568276991821189921419645420412385021917963192593179162308053252524702236385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1457178115669852948289824527903477623470168568276991821189921419645420412385021917963192593179162308053252524702236385 + (860514696383878502370212440418395554586473825010513417108929417827757348408519149328297974601099047351443386077867 : Int) * 1) * (1457178115669852948289824527903477623470168568276991821189921419645420412385021917963192593179162308053252524702236385 : Int) = (1458038630366236826792194740343896019024755042102002334607030349063248169733430437112520891153763407100603968088314252 : Int) * 1 * 1457178115669852948289824527903477623470168568276991821189921419645420412385021917963192593179162308053252524702236385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G031082F03LogY ^ 2) * q11EdgeS001G031082F03LogH1)) = N3.frac (1458038630366236826792194740343896019024755042102002334607030349063248169733430437112520891153763407100603968088314252) (1457178115669852948289824527903477623470168568276991821189921419645420412385021917963192593179162308053252524702236385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1457178115669852948289824527903477623470168568276991821189921419645420412385021917963192593179162308053252524702236385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1457178115669852948289824527903477623470168568276991821189921419645420412385021917963192593179162308053252524702236385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1458038630366236826792194740343896019024755042102002334607030349063248169733430437112520891153763407100603968088314252 : Int) * 1457178115669852948289824527903477623470168568276991821189921419645420412385021917963192593179162308053252524702236385 = (1458038630366236826792194740343896019024755042102002334607030349063248169733430437112520891153763407100603968088314252 : Int) * 1457178115669852948289824527903477623470168568276991821189921419645420412385021917963192593179162308053252524702236385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G031082F03LogY ^ 2) * q11EdgeS001G031082F03LogH1)) = q11EdgeS001G031082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082F03LogY ^ 2) 0 5 q11EdgeS001G031082F03LogH1 q11EdgeS001G031082F03LogH0 q11EdgeS001G031082F03LogH1_exact hBridge32
theorem q11EdgeS001G031082F03LogP0_exact : (q11EdgeS001G031082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G031082F03LogP0 := by
  have hBridge1 : q11EdgeS001G031082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G031082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G031082F03LogP1_exact : (q11EdgeS001G031082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G031082F03LogP1 := by
  have hBridge1 : q11EdgeS001G031082F03LogP1 = N3.frac (145718872198639685089) (82339908897468275133921) := rfl
  have hBridge2 : q11EdgeS001G031082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G031082F03LogY = N3.frac (12071407217) (286949314161) := rfl
  have hInt4 : (286949314161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (286949314161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (82339908897468275133921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12071407217 : Int) * (12071407217 : Int) * (82339908897468275133921 : Int) = (145718872198639685089 : Int) * 286949314161 * 286949314161 := rfl
  have hBridge8 : (q11EdgeS001G031082F03LogY * q11EdgeS001G031082F03LogY) = N3.frac (145718872198639685089) (82339908897468275133921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082F03LogY ^ 2) = (q11EdgeS001G031082F03LogY * q11EdgeS001G031082F03LogY) := pow_two q11EdgeS001G031082F03LogY
  have hBridge10 : (q11EdgeS001G031082F03LogY ^ 2) = N3.frac (145718872198639685089) (82339908897468275133921) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (82339908897468275133921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (82339908897468275133921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (145718872198639685089 : Int) * (82339908897468275133921 : Int) = (145718872198639685089 : Int) * 1 * 82339908897468275133921 := rfl
  have hBridge15 : (q11EdgeS001G031082F03LogP0 * (q11EdgeS001G031082F03LogY ^ 2)) = N3.frac (145718872198639685089) (82339908897468275133921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (82339908897468275133921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (82339908897468275133921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (145718872198639685089 : Int) * 82339908897468275133921 = (145718872198639685089 : Int) * 82339908897468275133921 := rfl
  have hBridge19 : (q11EdgeS001G031082F03LogP0 * (q11EdgeS001G031082F03LogY ^ 2)) = q11EdgeS001G031082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082F03LogY ^ 2) 0 q11EdgeS001G031082F03LogP0 q11EdgeS001G031082F03LogP1 q11EdgeS001G031082F03LogP0_exact hBridge19
theorem q11EdgeS001G031082F03LogP2_exact : (q11EdgeS001G031082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G031082F03LogP2 := by
  have hBridge1 : q11EdgeS001G031082F03LogP2 = N3.frac (21233989714843485730666323708257088937921) (6779860597243375220340790510391322730484834241) := rfl
  have hBridge2 : q11EdgeS001G031082F03LogP1 = N3.frac (145718872198639685089) (82339908897468275133921) := rfl
  have hBridge3 : q11EdgeS001G031082F03LogY = N3.frac (12071407217) (286949314161) := rfl
  have hInt4 : (286949314161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (286949314161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (82339908897468275133921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12071407217 : Int) * (12071407217 : Int) * (82339908897468275133921 : Int) = (145718872198639685089 : Int) * 286949314161 * 286949314161 := rfl
  have hBridge8 : (q11EdgeS001G031082F03LogY * q11EdgeS001G031082F03LogY) = N3.frac (145718872198639685089) (82339908897468275133921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082F03LogY ^ 2) = (q11EdgeS001G031082F03LogY * q11EdgeS001G031082F03LogY) := pow_two q11EdgeS001G031082F03LogY
  have hBridge10 : (q11EdgeS001G031082F03LogY ^ 2) = N3.frac (145718872198639685089) (82339908897468275133921) := hBridge9.trans hBridge8
  have hInt11 : (82339908897468275133921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (82339908897468275133921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6779860597243375220340790510391322730484834241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145718872198639685089 : Int) * (145718872198639685089 : Int) * (6779860597243375220340790510391322730484834241 : Int) = (21233989714843485730666323708257088937921 : Int) * 82339908897468275133921 * 82339908897468275133921 := rfl
  have hBridge15 : (q11EdgeS001G031082F03LogP1 * (q11EdgeS001G031082F03LogY ^ 2)) = N3.frac (21233989714843485730666323708257088937921) (6779860597243375220340790510391322730484834241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6779860597243375220340790510391322730484834241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6779860597243375220340790510391322730484834241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21233989714843485730666323708257088937921 : Int) * 6779860597243375220340790510391322730484834241 = (21233989714843485730666323708257088937921 : Int) * 6779860597243375220340790510391322730484834241 := rfl
  have hBridge19 : (q11EdgeS001G031082F03LogP1 * (q11EdgeS001G031082F03LogY ^ 2)) = q11EdgeS001G031082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082F03LogY ^ 2) 1 q11EdgeS001G031082F03LogP1 q11EdgeS001G031082F03LogP2 q11EdgeS001G031082F03LogP1_exact hBridge19
theorem q11EdgeS001G031082F03LogP3_exact : (q11EdgeS001G031082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G031082F03LogP3 := by
  have hBridge1 : q11EdgeS001G031082F03LogP3 = N3.frac (3094193033524507427360367413616703697583049000792492910359969) (558253103914554365108787844493318782006959038637820259320463761388961) := rfl
  have hBridge2 : q11EdgeS001G031082F03LogP2 = N3.frac (21233989714843485730666323708257088937921) (6779860597243375220340790510391322730484834241) := rfl
  have hBridge3 : q11EdgeS001G031082F03LogY = N3.frac (12071407217) (286949314161) := rfl
  have hInt4 : (286949314161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (286949314161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (82339908897468275133921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12071407217 : Int) * (12071407217 : Int) * (82339908897468275133921 : Int) = (145718872198639685089 : Int) * 286949314161 * 286949314161 := rfl
  have hBridge8 : (q11EdgeS001G031082F03LogY * q11EdgeS001G031082F03LogY) = N3.frac (145718872198639685089) (82339908897468275133921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082F03LogY ^ 2) = (q11EdgeS001G031082F03LogY * q11EdgeS001G031082F03LogY) := pow_two q11EdgeS001G031082F03LogY
  have hBridge10 : (q11EdgeS001G031082F03LogY ^ 2) = N3.frac (145718872198639685089) (82339908897468275133921) := hBridge9.trans hBridge8
  have hInt11 : (6779860597243375220340790510391322730484834241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (82339908897468275133921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (558253103914554365108787844493318782006959038637820259320463761388961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21233989714843485730666323708257088937921 : Int) * (145718872198639685089 : Int) * (558253103914554365108787844493318782006959038637820259320463761388961 : Int) = (3094193033524507427360367413616703697583049000792492910359969 : Int) * 6779860597243375220340790510391322730484834241 * 82339908897468275133921 := rfl
  have hBridge15 : (q11EdgeS001G031082F03LogP2 * (q11EdgeS001G031082F03LogY ^ 2)) = N3.frac (3094193033524507427360367413616703697583049000792492910359969) (558253103914554365108787844493318782006959038637820259320463761388961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (558253103914554365108787844493318782006959038637820259320463761388961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (558253103914554365108787844493318782006959038637820259320463761388961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3094193033524507427360367413616703697583049000792492910359969 : Int) * 558253103914554365108787844493318782006959038637820259320463761388961 = (3094193033524507427360367413616703697583049000792492910359969 : Int) * 558253103914554365108787844493318782006959038637820259320463761388961 := rfl
  have hBridge19 : (q11EdgeS001G031082F03LogP2 * (q11EdgeS001G031082F03LogY ^ 2)) = q11EdgeS001G031082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082F03LogY ^ 2) 2 q11EdgeS001G031082F03LogP2 q11EdgeS001G031082F03LogP3 q11EdgeS001G031082F03LogP2_exact hBridge19
theorem q11EdgeS001G031082F03LogP4_exact : (q11EdgeS001G031082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G031082F03LogP4 := by
  have hBridge1 : q11EdgeS001G031082F03LogP4 = N3.frac (450882319210078936454460452152488428730190459754327916907528699784137347791802241) (45966509718053296542408668484343224393246095836482876480079987935905812037806260101246046081) := rfl
  have hBridge2 : q11EdgeS001G031082F03LogP3 = N3.frac (3094193033524507427360367413616703697583049000792492910359969) (558253103914554365108787844493318782006959038637820259320463761388961) := rfl
  have hBridge3 : q11EdgeS001G031082F03LogY = N3.frac (12071407217) (286949314161) := rfl
  have hInt4 : (286949314161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (286949314161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (82339908897468275133921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12071407217 : Int) * (12071407217 : Int) * (82339908897468275133921 : Int) = (145718872198639685089 : Int) * 286949314161 * 286949314161 := rfl
  have hBridge8 : (q11EdgeS001G031082F03LogY * q11EdgeS001G031082F03LogY) = N3.frac (145718872198639685089) (82339908897468275133921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082F03LogY ^ 2) = (q11EdgeS001G031082F03LogY * q11EdgeS001G031082F03LogY) := pow_two q11EdgeS001G031082F03LogY
  have hBridge10 : (q11EdgeS001G031082F03LogY ^ 2) = N3.frac (145718872198639685089) (82339908897468275133921) := hBridge9.trans hBridge8
  have hInt11 : (558253103914554365108787844493318782006959038637820259320463761388961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (82339908897468275133921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (45966509718053296542408668484343224393246095836482876480079987935905812037806260101246046081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3094193033524507427360367413616703697583049000792492910359969 : Int) * (145718872198639685089 : Int) * (45966509718053296542408668484343224393246095836482876480079987935905812037806260101246046081 : Int) = (450882319210078936454460452152488428730190459754327916907528699784137347791802241 : Int) * 558253103914554365108787844493318782006959038637820259320463761388961 * 82339908897468275133921 := rfl
  have hBridge15 : (q11EdgeS001G031082F03LogP3 * (q11EdgeS001G031082F03LogY ^ 2)) = N3.frac (450882319210078936454460452152488428730190459754327916907528699784137347791802241) (45966509718053296542408668484343224393246095836482876480079987935905812037806260101246046081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (45966509718053296542408668484343224393246095836482876480079987935905812037806260101246046081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (45966509718053296542408668484343224393246095836482876480079987935905812037806260101246046081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (450882319210078936454460452152488428730190459754327916907528699784137347791802241 : Int) * 45966509718053296542408668484343224393246095836482876480079987935905812037806260101246046081 = (450882319210078936454460452152488428730190459754327916907528699784137347791802241 : Int) * 45966509718053296542408668484343224393246095836482876480079987935905812037806260101246046081 := rfl
  have hBridge19 : (q11EdgeS001G031082F03LogP3 * (q11EdgeS001G031082F03LogY ^ 2)) = q11EdgeS001G031082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082F03LogY ^ 2) 3 q11EdgeS001G031082F03LogP3 q11EdgeS001G031082F03LogP4 q11EdgeS001G031082F03LogP3_exact hBridge19
theorem q11EdgeS001G031082F03LogP5_exact : (q11EdgeS001G031082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G031082F03LogP5 := by
  have hBridge1 : q11EdgeS001G031082F03LogP5 = N3.frac (65702063049599755551191711628416652232590599831243514242466636159523997471643778448479418688004484449) (3784878222519098566986557215333708112909528748771407327766029661416676395805251734969331410854967033904552012213601) := rfl
  have hBridge2 : q11EdgeS001G031082F03LogP4 = N3.frac (450882319210078936454460452152488428730190459754327916907528699784137347791802241) (45966509718053296542408668484343224393246095836482876480079987935905812037806260101246046081) := rfl
  have hBridge3 : q11EdgeS001G031082F03LogY = N3.frac (12071407217) (286949314161) := rfl
  have hInt4 : (286949314161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (286949314161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (82339908897468275133921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12071407217 : Int) * (12071407217 : Int) * (82339908897468275133921 : Int) = (145718872198639685089 : Int) * 286949314161 * 286949314161 := rfl
  have hBridge8 : (q11EdgeS001G031082F03LogY * q11EdgeS001G031082F03LogY) = N3.frac (145718872198639685089) (82339908897468275133921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082F03LogY ^ 2) = (q11EdgeS001G031082F03LogY * q11EdgeS001G031082F03LogY) := pow_two q11EdgeS001G031082F03LogY
  have hBridge10 : (q11EdgeS001G031082F03LogY ^ 2) = N3.frac (145718872198639685089) (82339908897468275133921) := hBridge9.trans hBridge8
  have hInt11 : (45966509718053296542408668484343224393246095836482876480079987935905812037806260101246046081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (82339908897468275133921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3784878222519098566986557215333708112909528748771407327766029661416676395805251734969331410854967033904552012213601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (450882319210078936454460452152488428730190459754327916907528699784137347791802241 : Int) * (145718872198639685089 : Int) * (3784878222519098566986557215333708112909528748771407327766029661416676395805251734969331410854967033904552012213601 : Int) = (65702063049599755551191711628416652232590599831243514242466636159523997471643778448479418688004484449 : Int) * 45966509718053296542408668484343224393246095836482876480079987935905812037806260101246046081 * 82339908897468275133921 := rfl
  have hBridge15 : (q11EdgeS001G031082F03LogP4 * (q11EdgeS001G031082F03LogY ^ 2)) = N3.frac (65702063049599755551191711628416652232590599831243514242466636159523997471643778448479418688004484449) (3784878222519098566986557215333708112909528748771407327766029661416676395805251734969331410854967033904552012213601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3784878222519098566986557215333708112909528748771407327766029661416676395805251734969331410854967033904552012213601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3784878222519098566986557215333708112909528748771407327766029661416676395805251734969331410854967033904552012213601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (65702063049599755551191711628416652232590599831243514242466636159523997471643778448479418688004484449 : Int) * 3784878222519098566986557215333708112909528748771407327766029661416676395805251734969331410854967033904552012213601 = (65702063049599755551191711628416652232590599831243514242466636159523997471643778448479418688004484449 : Int) * 3784878222519098566986557215333708112909528748771407327766029661416676395805251734969331410854967033904552012213601 := rfl
  have hBridge19 : (q11EdgeS001G031082F03LogP4 * (q11EdgeS001G031082F03LogY ^ 2)) = q11EdgeS001G031082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082F03LogY ^ 2) 4 q11EdgeS001G031082F03LogP4 q11EdgeS001G031082F03LogP5 q11EdgeS001G031082F03LogP4_exact hBridge19
theorem q11EdgeS001G031082F03LogP6_exact : (q11EdgeS001G031082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G031082F03LogP6 := by
  have hBridge1 : q11EdgeS001G031082F03LogP6 = N3.frac (9574030528711593544265512904422258925884967028377620785868000931197507965815770607236083364623770143932813860769157680961) (311646528030234234204761180253691366739577507778318313810521031183074168668589093237354361317626343716885064440175631885358931035932659521) := rfl
  have hBridge2 : q11EdgeS001G031082F03LogP5 = N3.frac (65702063049599755551191711628416652232590599831243514242466636159523997471643778448479418688004484449) (3784878222519098566986557215333708112909528748771407327766029661416676395805251734969331410854967033904552012213601) := rfl
  have hBridge3 : q11EdgeS001G031082F03LogY = N3.frac (12071407217) (286949314161) := rfl
  have hInt4 : (286949314161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (286949314161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (82339908897468275133921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12071407217 : Int) * (12071407217 : Int) * (82339908897468275133921 : Int) = (145718872198639685089 : Int) * 286949314161 * 286949314161 := rfl
  have hBridge8 : (q11EdgeS001G031082F03LogY * q11EdgeS001G031082F03LogY) = N3.frac (145718872198639685089) (82339908897468275133921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082F03LogY ^ 2) = (q11EdgeS001G031082F03LogY * q11EdgeS001G031082F03LogY) := pow_two q11EdgeS001G031082F03LogY
  have hBridge10 : (q11EdgeS001G031082F03LogY ^ 2) = N3.frac (145718872198639685089) (82339908897468275133921) := hBridge9.trans hBridge8
  have hInt11 : (3784878222519098566986557215333708112909528748771407327766029661416676395805251734969331410854967033904552012213601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (82339908897468275133921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (311646528030234234204761180253691366739577507778318313810521031183074168668589093237354361317626343716885064440175631885358931035932659521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (65702063049599755551191711628416652232590599831243514242466636159523997471643778448479418688004484449 : Int) * (145718872198639685089 : Int) * (311646528030234234204761180253691366739577507778318313810521031183074168668589093237354361317626343716885064440175631885358931035932659521 : Int) = (9574030528711593544265512904422258925884967028377620785868000931197507965815770607236083364623770143932813860769157680961 : Int) * 3784878222519098566986557215333708112909528748771407327766029661416676395805251734969331410854967033904552012213601 * 82339908897468275133921 := rfl
  have hBridge15 : (q11EdgeS001G031082F03LogP5 * (q11EdgeS001G031082F03LogY ^ 2)) = N3.frac (9574030528711593544265512904422258925884967028377620785868000931197507965815770607236083364623770143932813860769157680961) (311646528030234234204761180253691366739577507778318313810521031183074168668589093237354361317626343716885064440175631885358931035932659521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (311646528030234234204761180253691366739577507778318313810521031183074168668589093237354361317626343716885064440175631885358931035932659521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (311646528030234234204761180253691366739577507778318313810521031183074168668589093237354361317626343716885064440175631885358931035932659521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9574030528711593544265512904422258925884967028377620785868000931197507965815770607236083364623770143932813860769157680961 : Int) * 311646528030234234204761180253691366739577507778318313810521031183074168668589093237354361317626343716885064440175631885358931035932659521 = (9574030528711593544265512904422258925884967028377620785868000931197507965815770607236083364623770143932813860769157680961 : Int) * 311646528030234234204761180253691366739577507778318313810521031183074168668589093237354361317626343716885064440175631885358931035932659521 := rfl
  have hBridge19 : (q11EdgeS001G031082F03LogP5 * (q11EdgeS001G031082F03LogY ^ 2)) = q11EdgeS001G031082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082F03LogY ^ 2) 5 q11EdgeS001G031082F03LogP5 q11EdgeS001G031082F03LogP6 q11EdgeS001G031082F03LogP5_exact hBridge19
def q11EdgeS001G031082F03LogPositive : QI := ⟨((975795060929 : Rat) / 274877906944), ((1951590121859 : Rat) / 549755813888)⟩
theorem q11EdgeS001G031082F03LogPositive_exact : logPos q11EdgeS001G031082F03LogArgument q11EdgeS001G031082F03LogK = q11EdgeS001G031082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G031082F03LogArgument q11EdgeS001G031082F03LogK q11EdgeS001G031082F03LogDown q11EdgeS001G031082F03LogUp q11EdgeS001G031082F03LogY q11EdgeS001G031082F03LogH0 q11EdgeS001G031082F03LogP6 q11EdgeS001G031082F03LogPositive
    q11EdgeS001G031082F03LogDown_exact q11EdgeS001G031082F03LogUp_exact q11EdgeS001G031082F03LogY_exact q11EdgeS001G031082F03LogH0_exact q11EdgeS001G031082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082F03LogDown = N3.frac (149510360689) (137438953472) := rfl
  have hBridge5 : q11EdgeS001G031082F03LogUp = N3.frac (1196082885513) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G031082F03LogY = N3.frac (12071407217) (286949314161) := rfl
  have hBridge7 : q11EdgeS001G031082F03LogH0 = N3.frac (1458038630366236826792194740343896019024755042102002334607030349063248169733430437112520891153763407100603968088314252) (1457178115669852948289824527903477623470168568276991821189921419645420412385021917963192593179162308053252524702236385) := rfl
  have hBridge8 : q11EdgeS001G031082F03LogP6 = N3.frac (9574030528711593544265512904422258925884967028377620785868000931197507965815770607236083364623770143932813860769157680961) (311646528030234234204761180253691366739577507778318313810521031183074168668589093237354361317626343716885064440175631885358931035932659521) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (149510360689 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 149510360688 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G031082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (286949314161 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 286949314160 rfl
  have hInt15 : (0 : Int) * 286949314161 ≤ (12071407217 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12071407217 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G031082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (286949314161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1457178115669852948289824527903477623470168568276991821189921419645420412385021917963192593179162308053252524702236385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (418136260901882630615488946136938511261575067510142104566654298292736859138391829628490920654715710892382619028648441418649947985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12071407217 : Int) * (1458038630366236826792194740343896019024755042102002334607030349063248169733430437112520891153763407100603968088314252 : Int) * (418136260901882630615488946136938511261575067510142104566654298292736859138391829628490920654715710892382619028648441418649947985 : Int) = (17600578045267786584070478547856747465952997316887249832126155014620123145582173144727549326536811049184739785440114354956756684 : Int) * 286949314161 * 1457178115669852948289824527903477623470168568276991821189921419645420412385021917963192593179162308053252524702236385 := rfl
  have hBridge21 : (q11EdgeS001G031082F03LogY * q11EdgeS001G031082F03LogH0) = N3.frac (17600578045267786584070478547856747465952997316887249832126155014620123145582173144727549326536811049184739785440114354956756684) (418136260901882630615488946136938511261575067510142104566654298292736859138391829628490920654715710892382619028648441418649947985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (418136260901882630615488946136938511261575067510142104566654298292736859138391829628490920654715710892382619028648441418649947985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (418136260901882630615488946136938511261575067510142104566654298292736859138391829628490920654715710892382619028648441418649947985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (17600578045267786584070478547856747465952997316887249832126155014620123145582173144727549326536811049184739785440114354956756684 : Int) * (418136260901882630615488946136938511261575067510142104566654298292736859138391829628490920654715710892382619028648441418649947985 : Int) = (35201156090535573168140957095713494931905994633774499664252310029240246291164346289455098653073622098369479570880228709913513368 : Int) * 1 * 418136260901882630615488946136938511261575067510142104566654298292736859138391829628490920654715710892382619028648441418649947985 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G031082F03LogY * q11EdgeS001G031082F03LogH0)) = N3.frac (35201156090535573168140957095713494931905994633774499664252310029240246291164346289455098653073622098369479570880228709913513368) (418136260901882630615488946136938511261575067510142104566654298292736859138391829628490920654715710892382619028648441418649947985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (286949314161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (311646528030234234204761180253691366739577507778318313810521031183074168668589093237354361317626343716885064440175631885358931035932659521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (89426757478932575777239267914593633674488492551890082973874984404049627131046874807983717166215067610026220796372686983888548638076973896531676776881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12071407217 : Int) * (9574030528711593544265512904422258925884967028377620785868000931197507965815770607236083364623770143932813860769157680961 : Int) * (89426757478932575777239267914593633674488492551890082973874984404049627131046874807983717166215067610026220796372686983888548638076973896531676776881 : Int) = (115572021220067456021817321438649487613370459098164655355816198050220318110963482600606129150533021405219698002006443200963598895537 : Int) * 286949314161 * 311646528030234234204761180253691366739577507778318313810521031183074168668589093237354361317626343716885064440175631885358931035932659521 := rfl
  have hBridge31 : (q11EdgeS001G031082F03LogY * q11EdgeS001G031082F03LogP6) = N3.frac (115572021220067456021817321438649487613370459098164655355816198050220318110963482600606129150533021405219698002006443200963598895537) (89426757478932575777239267914593633674488492551890082973874984404049627131046874807983717166215067610026220796372686983888548638076973896531676776881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (286949314161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (286949314161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (82339908897468275133921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (12071407217 : Int) * (12071407217 : Int) * (82339908897468275133921 : Int) = (145718872198639685089 : Int) * 286949314161 * 286949314161 := rfl
  have hBridge36 : (q11EdgeS001G031082F03LogY * q11EdgeS001G031082F03LogY) = N3.frac (145718872198639685089) (82339908897468275133921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G031082F03LogY ^ 2) = (q11EdgeS001G031082F03LogY * q11EdgeS001G031082F03LogY) := pow_two q11EdgeS001G031082F03LogY
  have hBridge38 : (q11EdgeS001G031082F03LogY ^ 2) = N3.frac (145718872198639685089) (82339908897468275133921) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (82339908897468275133921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (82339908897468275133921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 82339908897468275133921 - (145718872198639685089 : Int) * 1) * (82339908897468275133921 : Int) = (82194190025269635448832 : Int) * 1 * 82339908897468275133921 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G031082F03LogY ^ 2)) = N3.frac (82194190025269635448832) (82339908897468275133921) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (89426757478932575777239267914593633674488492551890082973874984404049627131046874807983717166215067610026220796372686983888548638076973896531676776881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (82339908897468275133921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (89268496844220943323214531229315080240979926409738245291917822180345915288112675147353397735234962022459819437536988186016258935074573473156958257152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (82194190025269635448832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (115572021220067456021817321438649487613370459098164655355816198050220318110963482600606129150533021405219698002006443200963598895537 : Int) * 82339908897468275133921 * (89268496844220943323214531229315080240979926409738245291917822180345915288112675147353397735234962022459819437536988186016258935074573473156958257152 : Int) = (115572021220067456021817321438649487613370459098164655355816198050220318110963482600606129150533021405219698002006443200963598895537 : Int) * 89426757478932575777239267914593633674488492551890082973874984404049627131046874807983717166215067610026220796372686983888548638076973896531676776881 * (82194190025269635448832 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G031082F03LogY * q11EdgeS001G031082F03LogP6) / ((1 : Rat) - (q11EdgeS001G031082F03LogY ^ 2))) = N3.frac (115572021220067456021817321438649487613370459098164655355816198050220318110963482600606129150533021405219698002006443200963598895537) (89268496844220943323214531229315080240979926409738245291917822180345915288112675147353397735234962022459819437536988186016258935074573473156958257152) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (89268496844220943323214531229315080240979926409738245291917822180345915288112675147353397735234962022459819437536988186016258935074573473156958257152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (44634248422110471661607265614657540120489963204869122645958911090172957644056337573676698867617481011229909718768494093008129467537286736578479128576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (115572021220067456021817321438649487613370459098164655355816198050220318110963482600606129150533021405219698002006443200963598895537 : Int) * (44634248422110471661607265614657540120489963204869122645958911090172957644056337573676698867617481011229909718768494093008129467537286736578479128576 : Int) = (115572021220067456021817321438649487613370459098164655355816198050220318110963482600606129150533021405219698002006443200963598895537 : Int) * 1 * 89268496844220943323214531229315080240979926409738245291917822180345915288112675147353397735234962022459819437536988186016258935074573473156958257152 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G031082F03LogY * q11EdgeS001G031082F03LogP6) / ((1 : Rat) - (q11EdgeS001G031082F03LogY ^ 2)))) = N3.frac (115572021220067456021817321438649487613370459098164655355816198050220318110963482600606129150533021405219698002006443200963598895537) (44634248422110471661607265614657540120489963204869122645958911090172957644056337573676698867617481011229909718768494093008129467537286736578479128576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS001G031082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS001G031082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G031082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G031082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1196082885513 : Int) * 137438953472 - (149510360689 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge70 : (q11EdgeS001G031082F03LogUp - q11EdgeS001G031082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1196082885512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (149510360689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 137438953472 * (1196082885512 : Int) = (1 : Int) * 1099511627776 * (149510360689 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G031082F03LogUp - q11EdgeS001G031082F03LogDown) / q11EdgeS001G031082F03LogDown) = N3.frac (1) (1196082885512) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (418136260901882630615488946136938511261575067510142104566654298292736859138391829628490920654715710892382619028648441418649947985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (44634248422110471661607265614657540120489963204869122645958911090172957644056337573676698867617481011229909718768494093008129467537286736578479128576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (5728061880837510529906265753881050982129545277958204072898060256572196230987229988621843021344243396441171747241956741936043281667285131194238154833920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((35201156090535573168140957095713494931905994633774499664252310029240246291164346289455098653073622098369479570880228709913513368 : Int) * 44634248422110471661607265614657540120489963204869122645958911090172957644056337573676698867617481011229909718768494093008129467537286736578479128576 - (115572021220067456021817321438649487613370459098164655355816198050220318110963482600606129150533021405219698002006443200963598895537 : Int) * 418136260901882630615488946136938511261575067510142104566654298292736859138391829628490920654715710892382619028648441418649947985) * (5728061880837510529906265753881050982129545277958204072898060256572196230987229988621843021344243396441171747241956741936043281667285131194238154833920 : Int) = (482221752135776399255981602292826673626693835665704979374651455864174731829286377933901234803601056985955524224948716893064833794220138660485260403781 : Int) * 418136260901882630615488946136938511261575067510142104566654298292736859138391829628490920654715710892382619028648441418649947985 * 44634248422110471661607265614657540120489963204869122645958911090172957644056337573676698867617481011229909718768494093008129467537286736578479128576 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G031082F03LogY * q11EdgeS001G031082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G031082F03LogY * q11EdgeS001G031082F03LogP6) / ((1 : Rat) - (q11EdgeS001G031082F03LogY ^ 2))))) = N3.frac (482221752135776399255981602292826673626693835665704979374651455864174731829286377933901234803601056985955524224948716893064833794220138660485260403781) (5728061880837510529906265753881050982129545277958204072898060256572196230987229988621843021344243396441171747241956741936043281667285131194238154833920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G031082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (5728061880837510529906265753881050982129545277958204072898060256572196230987229988621843021344243396441171747241956741936043281667285131194238154833920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (109254109970808230016827883794423122065153985556758958299599843150562214488739585659443722178349368981193003601874480093689790376039221404919398400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((482221752135776399255981602292826673626693835665704979374651455864174731829286377933901234803601056985955524224948716893064833794220138660485260403781 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 5728061880837510529906265753881050982129545277958204072898060256572196230987229988621843021344243396441171747241956741936043281667285131194238154833920) * (109254109970808230016827883794423122065153985556758958299599843150562214488739585659443722178349368981193003601874480093689790376039221404919398400000000000000000000 : Int) = (387843541450745880518084803472533177183973248675715091239219001300665207342788046319086887642170106016675552485793661821461209491002596822090656069298967235724114289 : Int) * 5728061880837510529906265753881050982129545277958204072898060256572196230987229988621843021344243396441171747241956741936043281667285131194238154833920 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G031082F03LogY * q11EdgeS001G031082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G031082F03LogY * q11EdgeS001G031082F03LogP6) / ((1 : Rat) - (q11EdgeS001G031082F03LogY ^ 2))))) + ((q11EdgeS001G031082F03LogK : Rat) * L2.lo)) = N3.frac (387843541450745880518084803472533177183973248675715091239219001300665207342788046319086887642170106016675552485793661821461209491002596822090656069298967235724114289) (109254109970808230016827883794423122065153985556758958299599843150562214488739585659443722178349368981193003601874480093689790376039221404919398400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (418136260901882630615488946136938511261575067510142104566654298292736859138391829628490920654715710892382619028648441418649947985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (44634248422110471661607265614657540120489963204869122645958911090172957644056337573676698867617481011229909718768494093008129467537286736578479128576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (17184185642512531589718797261643152946388635833874612218694180769716588692961689965865529064032730189323515241725870225808129845001855393582714464501760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((35201156090535573168140957095713494931905994633774499664252310029240246291164346289455098653073622098369479570880228709913513368 : Int) * 44634248422110471661607265614657540120489963204869122645958911090172957644056337573676698867617481011229909718768494093008129467537286736578479128576 + (115572021220067456021817321438649487613370459098164655355816198050220318110963482600606129150533021405219698002006443200963598895537 : Int) * 418136260901882630615488946136938511261575067510142104566654298292736859138391829628490920654715710892382619028648441418649947985) * (17184185642512531589718797261643152946388635833874612218694180769716588692961689965865529064032730189323515241725870225808129845001855393582714464501760 : Int) = (1446665256407329286758401146330421157679419014757220400419207873179308819466331632471348649852684773424586018585272632698361962927621680723426930774833 : Int) * 418136260901882630615488946136938511261575067510142104566654298292736859138391829628490920654715710892382619028648441418649947985 * 44634248422110471661607265614657540120489963204869122645958911090172957644056337573676698867617481011229909718768494093008129467537286736578479128576 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G031082F03LogY * q11EdgeS001G031082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G031082F03LogY * q11EdgeS001G031082F03LogP6) / ((1 : Rat) - (q11EdgeS001G031082F03LogY ^ 2))))) = N3.frac (1446665256407329286758401146330421157679419014757220400419207873179308819466331632471348649852684773424586018585272632698361962927621680723426930774833) (17184185642512531589718797261643152946388635833874612218694180769716588692961689965865529064032730189323515241725870225808129845001855393582714464501760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (17184185642512531589718797261643152946388635833874612218694180769716588692961689965865529064032730189323515241725870225808129845001855393582714464501760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1196082885512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (17184185642512531589718797261643152946388635833874612218694180769716588692961689965865529064032730189323515241725870225808129845001855393582714464501760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1446665256407329286758401146330421157679419014757220400419207873179308819466331632471348649852684773424586018585272632698361962927621680723426930774833 : Int) * 1196082885512 + (1 : Int) * 17184185642512531589718797261643152946388635833874612218694180769716588692961689965865529064032730189323515241725870225808129845001855393582714464501760) * (17184185642512531589718797261643152946388635833874612218694180769716588692961689965865529064032730189323515241725870225808129845001855393582714464501760 : Int) = (1446665256421696339285163621237012944677080266304671541350448293078719959172772700026013863022988552096945497676954027292336941671417467691968339563313 : Int) * 17184185642512531589718797261643152946388635833874612218694180769716588692961689965865529064032730189323515241725870225808129845001855393582714464501760 * 1196082885512 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G031082F03LogY * q11EdgeS001G031082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G031082F03LogY * q11EdgeS001G031082F03LogP6) / ((1 : Rat) - (q11EdgeS001G031082F03LogY ^ 2))))) + ((q11EdgeS001G031082F03LogUp - q11EdgeS001G031082F03LogDown) / q11EdgeS001G031082F03LogDown)) = N3.frac (1446665256421696339285163621237012944677080266304671541350448293078719959172772700026013863022988552096945497676954027292336941671417467691968339563313) (17184185642512531589718797261643152946388635833874612218694180769716588692961689965865529064032730189323515241725870225808129845001855393582714464501760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G031082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (17184185642512531589718797261643152946388635833874612218694180769716588692961689965865529064032730189323515241725870225808129845001855393582714464501760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (327762329912424690050483651383269366195461956670276874898799529451686643466218756978331166535048106943579010805623440281069371128117664214758195200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1446665256421696339285163621237012944677080266304671541350448293078719959172772700026013863022988552096945497676954027292336941671417467691968339563313 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 17184185642512531589718797261643152946388635833874612218694180769716588692961689965865529064032730189323515241725870225808129845001855393582714464501760) * (327762329912424690050483651383269366195461956670276874898799529451686643466218756978331166535048106943579010805623440281069371128117664214758195200000000000000000000 : Int) = (1163530624352511673033196132192103155166146902582621889012274410835886323794919628880220812731140479926102527405239252820488670291576714470627459990599906104906290093 : Int) * 17184185642512531589718797261643152946388635833874612218694180769716588692961689965865529064032730189323515241725870225808129845001855393582714464501760 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G031082F03LogY * q11EdgeS001G031082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G031082F03LogY * q11EdgeS001G031082F03LogP6) / ((1 : Rat) - (q11EdgeS001G031082F03LogY ^ 2))))) + ((q11EdgeS001G031082F03LogUp - q11EdgeS001G031082F03LogDown) / q11EdgeS001G031082F03LogDown)) + ((q11EdgeS001G031082F03LogK : Rat) * L2.hi)) = N3.frac (1163530624352511673033196132192103155166146902582621889012274410835886323794919628880220812731140479926102527405239252820488670291576714470627459990599906104906290093) (327762329912424690050483651383269366195461956670276874898799529451686643466218756978331166535048106943579010805623440281069371128117664214758195200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (109254109970808230016827883794423122065153985556758958299599843150562214488739585659443722178349368981193003601874480093689790376039221404919398400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3903180243716 : Int) * 109254109970808230016827883794423122065153985556758958299599843150562214488739585659443722178349368981193003601874480093689790376039221404919398400000000000000000000 ≤ (387843541450745880518084803472533177183973248675715091239219001300665207342788046319086887642170106016675552485793661821461209491002596822090656069298967235724114289 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 84198735184982222153042527822099894175161522343644397356665686498190130569702820344187448873709694520613178049573024644286168071760561946580870146711999954250891264 rfl
  have hInt114 : (387843541450745880518084803472533177183973248675715091239219001300665207342788046319086887642170106016675552485793661821461209491002596822090656069298967235724114289 : Int) * 1099511627776 < ((3903180243716 : Int)+1) * 109254109970808230016827883794423122065153985556758958299599843150562214488739585659443722178349368981193003601874480093689790376039221404919398400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25055374785826007863785355972323227889992463213114560942934156652372083919036765315256273304639674460579825552301455449403622304278659458338528253288000045749108735 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G031082F03LogY * q11EdgeS001G031082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G031082F03LogY * q11EdgeS001G031082F03LogP6) / ((1 : Rat) - (q11EdgeS001G031082F03LogY ^ 2))))) + ((q11EdgeS001G031082F03LogK : Rat) * L2.lo))) = N3.frac (3903180243716) 1099511627776 := root129_rdn_cert (3903180243716 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (327762329912424690050483651383269366195461956670276874898799529451686643466218756978331166535048106943579010805623440281069371128117664214758195200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3903180243718 : Int)-1) * 327762329912424690050483651383269366195461956670276874898799529451686643466218756978331166535048106943579010805623440281069371128117664214758195200000000000000000000 < (1163530624352511673033196132192103155166146902582621889012274410835886323794919628880220812731140479926102527405239252820488670291576714470627459990599906104906290093 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 226134673115599150533226346572363492866105140448379226197552250259269230065968852123948846116638734263184308993154014827058027964910905389756861758274840095692423167 rfl
  have hInt118 : (1163530624352511673033196132192103155166146902582621889012274410835886323794919628880220812731140479926102527405239252820488670291576714470627459990599906104906290093 : Int) * 1099511627776 ≤ (3903180243718 : Int) * 327762329912424690050483651383269366195461956670276874898799529451686643466218756978331166535048106943579010805623440281069371128117664214758195200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 101627656796825539517257304810905873329356816221897648701247279192417413400249904854382320418409372680394701812469425454011343163206758825001333441725159904307576832 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G031082F03LogY * q11EdgeS001G031082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G031082F03LogY * q11EdgeS001G031082F03LogP6) / ((1 : Rat) - (q11EdgeS001G031082F03LogY ^ 2))))) + ((q11EdgeS001G031082F03LogUp - q11EdgeS001G031082F03LogDown) / q11EdgeS001G031082F03LogDown)) + ((q11EdgeS001G031082F03LogK : Rat) * L2.hi))) = N3.frac (3903180243718) 1099511627776 := root129_rup_cert (3903180243718 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G031082F03LogPositive.lo = N3.frac (975795060929) (274877906944) := rfl
  have hBridge121 : q11EdgeS001G031082F03LogPositive.hi = N3.frac (1951590121859) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3903180243716 : Int) * 274877906944 = (975795060929 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G031082F03LogY * q11EdgeS001G031082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G031082F03LogY * q11EdgeS001G031082F03LogP6) / ((1 : Rat) - (q11EdgeS001G031082F03LogY ^ 2))))) + ((q11EdgeS001G031082F03LogK : Rat) * L2.lo))) = q11EdgeS001G031082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3903180243718 : Int) * 549755813888 = (1951590121859 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G031082F03LogY * q11EdgeS001G031082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G031082F03LogY * q11EdgeS001G031082F03LogP6) / ((1 : Rat) - (q11EdgeS001G031082F03LogY ^ 2))))) + ((q11EdgeS001G031082F03LogUp - q11EdgeS001G031082F03LogDown) / q11EdgeS001G031082F03LogDown)) + ((q11EdgeS001G031082F03LogK : Rat) * L2.hi))) = q11EdgeS001G031082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G031082F03LogValue : QI := ⟨((975795060929 : Rat) / 274877906944), ((1951590121859 : Rat) / 549755813888)⟩
theorem q11EdgeS001G031082F03LogValue_exact : logI q11EdgeS001G031082F03LogArgument = q11EdgeS001G031082F03LogValue := by
  refine q11LogI082_exact q11EdgeS001G031082F03LogArgument q11EdgeS001G031082F03LogK q11EdgeS001G031082F03LogPositive q11EdgeS001G031082F03LogValue q11EdgeS001G031082F03LogK_exact q11EdgeS001G031082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082F03LogArgument = N3.frac (1400828369890600986798434082348550655032281) (40241438842493829491079455484582025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40241438842493829491079455484582025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40241438842493829491079455484582024999999 rfl
  have hInt7 : (0 : Int) * 40241438842493829491079455484582025000000 < (1400828369890600986798434082348550655032281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1400828369890600986798434082348550655032280 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G031082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G031082F03LogPositive.lo = N3.frac (975795060929) (274877906944) := rfl
  have hBridge10 : q11EdgeS001G031082F03LogPositive.hi = N3.frac (1951590121859) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G031082F03LogValue.lo = N3.frac (975795060929) (274877906944) := rfl
  have hBridge12 : q11EdgeS001G031082F03LogValue.hi = N3.frac (1951590121859) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (975795060929 : Int) * 274877906944 = (975795060929 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS001G031082F03LogPositive.lo = q11EdgeS001G031082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1951590121859 : Int) * 549755813888 = (1951590121859 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G031082F03LogPositive.hi = q11EdgeS001G031082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G031082F03AtanMagnitude : Rat := ((394432962560953789303 : Rat) / 8380614530000000000)
def q11EdgeS001G031082F03AtanReduced : Rat := ((8380614530000000000 : Rat) / 394432962560953789303)
def q11EdgeS001G031082F03AtanRatio : Rat := ((8380614530000000000 : Rat) / 394432962560953789303)
def q11EdgeS001G031082F03AtanDown : Rat := ((11680797497 : Rat) / 549755813888)
def q11EdgeS001G031082F03AtanUp : Rat := ((23361594995 : Rat) / 1099511627776)
def q11EdgeS001G031082F03AtanIndex : Nat := 0
theorem q11EdgeS001G031082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G031082F03AtanArgument = q11EdgeS001G031082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS001G031082F03AtanArgument = N3.frac (394432962560953789303) (8380614530000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (8380614530000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8380614529999999999 rfl
  have hInt5 : (0 : Int) * 8380614530000000000 ≤ (394432962560953789303 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 394432962560953789303 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G031082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G031082F03AtanMagnitude = N3.frac (394432962560953789303) (8380614530000000000) := rfl
  have hInt8 : (8380614530000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8380614530000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (394432962560953789303 : Int) * 8380614530000000000 = (394432962560953789303 : Int) * 8380614530000000000 := rfl
  have hBridge11 : q11EdgeS001G031082F03AtanArgument = q11EdgeS001G031082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G031082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS001G031082F03AtanMagnitude = q11EdgeS001G031082F03AtanReduced := by
  have hBridge1 : q11EdgeS001G031082F03AtanMagnitude = N3.frac (394432962560953789303) (8380614530000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (8380614530000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8380614529999999999 rfl
  have hInt5 : (1 : Int) * 8380614530000000000 < (394432962560953789303 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 386052348030953789302 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G031082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (8380614530000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (394432962560953789303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (394432962560953789303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 8380614530000000000 * (394432962560953789303 : Int) = (8380614530000000000 : Int) * 1 * (394432962560953789303 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G031082F03AtanMagnitude) = N3.frac (8380614530000000000) (394432962560953789303) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G031082F03AtanReduced = N3.frac (8380614530000000000) (394432962560953789303) := rfl
  have hInt14 : (394432962560953789303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (394432962560953789303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (8380614530000000000 : Int) * 394432962560953789303 = (8380614530000000000 : Int) * 394432962560953789303 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G031082F03AtanMagnitude) = q11EdgeS001G031082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G031082F03AtanIndex_exact : atIdx q11EdgeS001G031082F03AtanReduced = q11EdgeS001G031082F03AtanIndex := by
  have hBridge1 : q11EdgeS001G031082F03AtanReduced = N3.frac (8380614530000000000) (394432962560953789303) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (394432962560953789303 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 394432962560953789302 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (8380614530000000000 : Int) * 8 < (1 : Int) * 394432962560953789303 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 327388046320953789302 rfl
  have hBridge13 : q11EdgeS001G031082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G031082F03AtanIndex]
theorem q11EdgeS001G031082F03AtanRatio_exact : (q11EdgeS001G031082F03AtanReduced - (q11EdgeS001G031082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS001G031082F03AtanReduced * ((q11EdgeS001G031082F03AtanIndex : Rat) / 4)) = q11EdgeS001G031082F03AtanRatio := by
  have hBridge1 : q11EdgeS001G031082F03AtanReduced = N3.frac (8380614530000000000) (394432962560953789303) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G031082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G031082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G031082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G031082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (394432962560953789303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (394432962560953789303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((8380614530000000000 : Int) * 1 - (0 : Int) * 394432962560953789303) * (394432962560953789303 : Int) = (8380614530000000000 : Int) * 394432962560953789303 * 1 := rfl
  have hBridge16 : (q11EdgeS001G031082F03AtanReduced - ((q11EdgeS001G031082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (8380614530000000000) (394432962560953789303) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (394432962560953789303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8380614530000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 394432962560953789303 * 1 := rfl
  have hBridge22 : (q11EdgeS001G031082F03AtanReduced * ((q11EdgeS001G031082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G031082F03AtanReduced * ((q11EdgeS001G031082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (394432962560953789303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (394432962560953789303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (8380614530000000000 : Int) * 1 * (394432962560953789303 : Int) = (8380614530000000000 : Int) * 394432962560953789303 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G031082F03AtanReduced - ((q11EdgeS001G031082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G031082F03AtanReduced * ((q11EdgeS001G031082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (8380614530000000000) (394432962560953789303) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G031082F03AtanRatio = N3.frac (8380614530000000000) (394432962560953789303) := rfl
  have hInt35 : (394432962560953789303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (394432962560953789303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (8380614530000000000 : Int) * 394432962560953789303 = (8380614530000000000 : Int) * 394432962560953789303 := rfl
  have hBridge38 : ((q11EdgeS001G031082F03AtanReduced - ((q11EdgeS001G031082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G031082F03AtanReduced * ((q11EdgeS001G031082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G031082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G031082F03AtanDown_exact : rdn q11EdgeS001G031082F03AtanRatio = q11EdgeS001G031082F03AtanDown := by
  have hBridge1 : q11EdgeS001G031082F03AtanRatio = N3.frac (8380614530000000000) (394432962560953789303) := rfl
  have hInt2 : 0 < (394432962560953789303 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (23361594994 : Int) * 394432962560953789303 ≤ (8380614530000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10929721233704450818 rfl
  have hInt4 : (8380614530000000000 : Int) * 1099511627776 < ((23361594994 : Int)+1) * 394432962560953789303 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 383503241327249338484 rfl
  have hBridge5 : (rdn q11EdgeS001G031082F03AtanRatio) = N3.frac (23361594994) 1099511627776 := root129_rdn_cert (23361594994 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G031082F03AtanDown = N3.frac (11680797497) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (23361594994 : Int) * 549755813888 = (11680797497 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G031082F03AtanRatio) = q11EdgeS001G031082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G031082F03AtanUp_exact : rup q11EdgeS001G031082F03AtanRatio = q11EdgeS001G031082F03AtanUp := by
  have hBridge1 : q11EdgeS001G031082F03AtanRatio = N3.frac (8380614530000000000) (394432962560953789303) := rfl
  have hInt2 : 0 < (394432962560953789303 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((23361594995 : Int)-1) * 394432962560953789303 < (8380614530000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10929721233704450817 rfl
  have hInt4 : (8380614530000000000 : Int) * 1099511627776 ≤ (23361594995 : Int) * 394432962560953789303 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 383503241327249338485 rfl
  have hBridge5 : (rup q11EdgeS001G031082F03AtanRatio) = N3.frac (23361594995) 1099511627776 := root129_rup_cert (23361594995 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G031082F03AtanUp = N3.frac (23361594995) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (23361594995 : Int) * 1099511627776 = (23361594995 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G031082F03AtanRatio) = q11EdgeS001G031082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G031082F03AtanH0 : Rat := ((8736474371664202173471847498157469772825533297873908188946694357979723593928716069272781363086104075516213840107393742837 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS001G031082F03AtanH1 : Rat := ((9634363260369618849718604293721414717645182494162653092230096430748173945874470307027623671713147 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS001G031082F03AtanH2 : Rat := ((19125473829253263848265100333420778043530968699284358067082273075137583637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS001G031082F03AtanH3 : Rat := ((9039867322431427490570649789500001474704175159775 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G031082F03AtanH4 : Rat := ((3323318034668736937256903 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G031082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G031082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G031082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G031082F03AtanP1 : Rat := ((136441030165921465009 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G031082F03AtanP2 : Rat := ((18616154712737891197403771090732811370081 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G031082F03AtanP3 : Rat := ((2540007326734131657773374314402287154805232749339091990995729 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G031082F03AtanP4 : Rat := ((346561216288593196327527554133835982916353858615144122345775010020699992341946561 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G031082F03AtanP5 : Rat := ((47285169365970377679824373709694669736870344656325566177378327208771151600263499132848684283909384049 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G031082F03AtanP6 : Rat := ((6451637219863069854524740503589156152146862470184000392638954223053752963951175361221735844392263598215489557212896241441 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G031082F03AtanH6_exact : hsum (-q11EdgeS001G031082F03AtanDown ^ 2) 6 0 = q11EdgeS001G031082F03AtanH6 := by
  have hBridge1 : q11EdgeS001G031082F03AtanDown = N3.frac (11680797497) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11680797497 : Int) * (11680797497 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (136441030165921465009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G031082F03AtanDown * q11EdgeS001G031082F03AtanDown) = N3.frac (136441030165921465009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082F03AtanDown ^ 2) = (q11EdgeS001G031082F03AtanDown * q11EdgeS001G031082F03AtanDown) := pow_two q11EdgeS001G031082F03AtanDown
  have hBridge8 : (q11EdgeS001G031082F03AtanDown ^ 2) = N3.frac (136441030165921465009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082F03AtanDown ^ 2)) = N3.frac (-136441030165921465009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (136441030165921465009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G031082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G031082F03AtanH5_exact : hsum (-q11EdgeS001G031082F03AtanDown ^ 2) 5 1 = q11EdgeS001G031082F03AtanH5 := by
  have hBridge1 : q11EdgeS001G031082F03AtanDown = N3.frac (11680797497) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11680797497 : Int) * (11680797497 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (136441030165921465009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G031082F03AtanDown * q11EdgeS001G031082F03AtanDown) = N3.frac (136441030165921465009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082F03AtanDown ^ 2) = (q11EdgeS001G031082F03AtanDown * q11EdgeS001G031082F03AtanDown) := pow_two q11EdgeS001G031082F03AtanDown
  have hBridge8 : (q11EdgeS001G031082F03AtanDown ^ 2) = N3.frac (136441030165921465009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082F03AtanDown ^ 2)) = N3.frac (-136441030165921465009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (136441030165921465009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-136441030165921465009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G031082F03AtanDown ^ 2)) * q11EdgeS001G031082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G031082F03AtanDown ^ 2)) * q11EdgeS001G031082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G031082F03AtanDown ^ 2)) * q11EdgeS001G031082F03AtanH6)) = q11EdgeS001G031082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082F03AtanDown ^ 2) 5 0 q11EdgeS001G031082F03AtanH6 q11EdgeS001G031082F03AtanH5 q11EdgeS001G031082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_37fe78a365d4d40f : q11EdgeS001G031082F03AtanH4 = N3.frac (3323318034668736937256903) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G031082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082F03AtanH4_exact : hsum (-q11EdgeS001G031082F03AtanDown ^ 2) 4 2 = q11EdgeS001G031082F03AtanH4 := by
  have hBridge1 : q11EdgeS001G031082F03AtanDown = N3.frac (11680797497) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11680797497 : Int) * (11680797497 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (136441030165921465009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G031082F03AtanDown * q11EdgeS001G031082F03AtanDown) = N3.frac (136441030165921465009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082F03AtanDown ^ 2) = (q11EdgeS001G031082F03AtanDown * q11EdgeS001G031082F03AtanDown) := pow_two q11EdgeS001G031082F03AtanDown
  have hBridge8 : (q11EdgeS001G031082F03AtanDown ^ 2) = N3.frac (136441030165921465009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082F03AtanDown ^ 2)) = N3.frac (-136441030165921465009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (136441030165921465009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082F03AtanH4 = N3.frac (3323318034668736937256903) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_37fe78a365d4d40f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-136441030165921465009 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-136441030165921465009 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G031082F03AtanDown ^ 2)) * q11EdgeS001G031082F03AtanH5) = N3.frac (-136441030165921465009) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-136441030165921465009 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3323318034668736937256903 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G031082F03AtanDown ^ 2)) * q11EdgeS001G031082F03AtanH5)) = N3.frac (3323318034668736937256903) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3323318034668736937256903 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3323318034668736937256903 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G031082F03AtanDown ^ 2)) * q11EdgeS001G031082F03AtanH5)) = q11EdgeS001G031082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082F03AtanDown ^ 2) 4 1 q11EdgeS001G031082F03AtanH5 q11EdgeS001G031082F03AtanH4 q11EdgeS001G031082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3f19fbc78d8fb8e3 : q11EdgeS001G031082F03AtanH3 = N3.frac (9039867322431427490570649789500001474704175159775) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G031082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082F03AtanH3_exact : hsum (-q11EdgeS001G031082F03AtanDown ^ 2) 3 3 = q11EdgeS001G031082F03AtanH3 := by
  have hBridge1 : q11EdgeS001G031082F03AtanDown = N3.frac (11680797497) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11680797497 : Int) * (11680797497 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (136441030165921465009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G031082F03AtanDown * q11EdgeS001G031082F03AtanDown) = N3.frac (136441030165921465009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082F03AtanDown ^ 2) = (q11EdgeS001G031082F03AtanDown * q11EdgeS001G031082F03AtanDown) := pow_two q11EdgeS001G031082F03AtanDown
  have hBridge8 : (q11EdgeS001G031082F03AtanDown ^ 2) = N3.frac (136441030165921465009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082F03AtanDown ^ 2)) = N3.frac (-136441030165921465009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (136441030165921465009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082F03AtanH3 = N3.frac (9039867322431427490570649789500001474704175159775) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3f19fbc78d8fb8e3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082F03AtanH4 = N3.frac (3323318034668736937256903) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_37fe78a365d4d40f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-136441030165921465009 : Int) * (3323318034668736937256903 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-453436936219187973521444704571387059558207127 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G031082F03AtanDown ^ 2)) * q11EdgeS001G031082F03AtanH4) = N3.frac (-453436936219187973521444704571387059558207127) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-453436936219187973521444704571387059558207127 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9039867322431427490570649789500001474704175159775 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G031082F03AtanDown ^ 2)) * q11EdgeS001G031082F03AtanH4)) = N3.frac (9039867322431427490570649789500001474704175159775) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9039867322431427490570649789500001474704175159775 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9039867322431427490570649789500001474704175159775 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G031082F03AtanDown ^ 2)) * q11EdgeS001G031082F03AtanH4)) = q11EdgeS001G031082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082F03AtanDown ^ 2) 3 2 q11EdgeS001G031082F03AtanH4 q11EdgeS001G031082F03AtanH3 q11EdgeS001G031082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2033bef70190582f : q11EdgeS001G031082F03AtanH2 = N3.frac (19125473829253263848265100333420778043530968699284358067082273075137583637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G031082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082F03AtanH2_exact : hsum (-q11EdgeS001G031082F03AtanDown ^ 2) 2 4 = q11EdgeS001G031082F03AtanH2 := by
  have hBridge1 : q11EdgeS001G031082F03AtanDown = N3.frac (11680797497) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11680797497 : Int) * (11680797497 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (136441030165921465009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G031082F03AtanDown * q11EdgeS001G031082F03AtanDown) = N3.frac (136441030165921465009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082F03AtanDown ^ 2) = (q11EdgeS001G031082F03AtanDown * q11EdgeS001G031082F03AtanDown) := pow_two q11EdgeS001G031082F03AtanDown
  have hBridge8 : (q11EdgeS001G031082F03AtanDown ^ 2) = N3.frac (136441030165921465009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082F03AtanDown ^ 2)) = N3.frac (-136441030165921465009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (136441030165921465009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082F03AtanH2 = N3.frac (19125473829253263848265100333420778043530968699284358067082273075137583637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2033bef70190582f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082F03AtanH3 = N3.frac (9039867322431427490570649789500001474704175159775) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3f19fbc78d8fb8e3
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-136441030165921465009 : Int) * (9039867322431427490570649789500001474704175159775 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-1233408810035794100808583362227302132701074314390692765648814646812975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G031082F03AtanDown ^ 2)) * q11EdgeS001G031082F03AtanH3) = N3.frac (-1233408810035794100808583362227302132701074314390692765648814646812975) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-1233408810035794100808583362227302132701074314390692765648814646812975 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19125473829253263848265100333420778043530968699284358067082273075137583637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G031082F03AtanDown ^ 2)) * q11EdgeS001G031082F03AtanH3)) = N3.frac (19125473829253263848265100333420778043530968699284358067082273075137583637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19125473829253263848265100333420778043530968699284358067082273075137583637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19125473829253263848265100333420778043530968699284358067082273075137583637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G031082F03AtanDown ^ 2)) * q11EdgeS001G031082F03AtanH3)) = q11EdgeS001G031082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082F03AtanDown ^ 2) 2 3 q11EdgeS001G031082F03AtanH3 q11EdgeS001G031082F03AtanH2 q11EdgeS001G031082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b507088b86301183 : q11EdgeS001G031082F03AtanH1 = N3.frac (9634363260369618849718604293721414717645182494162653092230096430748173945874470307027623671713147) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G031082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082F03AtanH1_exact : hsum (-q11EdgeS001G031082F03AtanDown ^ 2) 1 5 = q11EdgeS001G031082F03AtanH1 := by
  have hBridge1 : q11EdgeS001G031082F03AtanDown = N3.frac (11680797497) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11680797497 : Int) * (11680797497 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (136441030165921465009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G031082F03AtanDown * q11EdgeS001G031082F03AtanDown) = N3.frac (136441030165921465009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082F03AtanDown ^ 2) = (q11EdgeS001G031082F03AtanDown * q11EdgeS001G031082F03AtanDown) := pow_two q11EdgeS001G031082F03AtanDown
  have hBridge8 : (q11EdgeS001G031082F03AtanDown ^ 2) = N3.frac (136441030165921465009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082F03AtanDown ^ 2)) = N3.frac (-136441030165921465009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (136441030165921465009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082F03AtanH1 = N3.frac (9634363260369618849718604293721414717645182494162653092230096430748173945874470307027623671713147) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b507088b86301183
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082F03AtanH2 = N3.frac (19125473829253263848265100333420778043530968699284358067082273075137583637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2033bef70190582f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-136441030165921465009 : Int) * (19125473829253263848265100333420778043530968699284358067082273075137583637 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-2609499351674686087060044660744236909988300063651397179407698293481457549904049521287306457733 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G031082F03AtanDown ^ 2)) * q11EdgeS001G031082F03AtanH2) = N3.frac (-2609499351674686087060044660744236909988300063651397179407698293481457549904049521287306457733) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-2609499351674686087060044660744236909988300063651397179407698293481457549904049521287306457733 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9634363260369618849718604293721414717645182494162653092230096430748173945874470307027623671713147 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G031082F03AtanDown ^ 2)) * q11EdgeS001G031082F03AtanH2)) = N3.frac (9634363260369618849718604293721414717645182494162653092230096430748173945874470307027623671713147) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9634363260369618849718604293721414717645182494162653092230096430748173945874470307027623671713147 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9634363260369618849718604293721414717645182494162653092230096430748173945874470307027623671713147 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G031082F03AtanDown ^ 2)) * q11EdgeS001G031082F03AtanH2)) = q11EdgeS001G031082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082F03AtanDown ^ 2) 1 4 q11EdgeS001G031082F03AtanH2 q11EdgeS001G031082F03AtanH1 q11EdgeS001G031082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5225439c1ef5ac6a : q11EdgeS001G031082F03AtanH0 = N3.frac (8736474371664202173471847498157469772825533297873908188946694357979723593928716069272781363086104075516213840107393742837) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G031082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082F03AtanH0_exact : hsum (-q11EdgeS001G031082F03AtanDown ^ 2) 0 6 = q11EdgeS001G031082F03AtanH0 := by
  have hBridge1 : q11EdgeS001G031082F03AtanDown = N3.frac (11680797497) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11680797497 : Int) * (11680797497 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (136441030165921465009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G031082F03AtanDown * q11EdgeS001G031082F03AtanDown) = N3.frac (136441030165921465009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082F03AtanDown ^ 2) = (q11EdgeS001G031082F03AtanDown * q11EdgeS001G031082F03AtanDown) := pow_two q11EdgeS001G031082F03AtanDown
  have hBridge8 : (q11EdgeS001G031082F03AtanDown ^ 2) = N3.frac (136441030165921465009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082F03AtanDown ^ 2)) = N3.frac (-136441030165921465009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (136441030165921465009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082F03AtanH0 = N3.frac (8736474371664202173471847498157469772825533297873908188946694357979723593928716069272781363086104075516213840107393742837) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5225439c1ef5ac6a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082F03AtanH1 = N3.frac (9634363260369618849718604293721414717645182494162653092230096430748173945874470307027623671713147) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b507088b86301183
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-136441030165921465009 : Int) * (9634363260369618849718604293721414717645182494162653092230096430748173945874470307027623671713147 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-1314522448237536643152434450378024588949682744509264137519187345807666118505355914446321597174816989063983023045773323 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G031082F03AtanDown ^ 2)) * q11EdgeS001G031082F03AtanH1) = N3.frac (-1314522448237536643152434450378024588949682744509264137519187345807666118505355914446321597174816989063983023045773323) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-1314522448237536643152434450378024588949682744509264137519187345807666118505355914446321597174816989063983023045773323 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8736474371664202173471847498157469772825533297873908188946694357979723593928716069272781363086104075516213840107393742837 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G031082F03AtanDown ^ 2)) * q11EdgeS001G031082F03AtanH1)) = N3.frac (8736474371664202173471847498157469772825533297873908188946694357979723593928716069272781363086104075516213840107393742837) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8736474371664202173471847498157469772825533297873908188946694357979723593928716069272781363086104075516213840107393742837 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8736474371664202173471847498157469772825533297873908188946694357979723593928716069272781363086104075516213840107393742837 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G031082F03AtanDown ^ 2)) * q11EdgeS001G031082F03AtanH1)) = q11EdgeS001G031082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082F03AtanDown ^ 2) 0 5 q11EdgeS001G031082F03AtanH1 q11EdgeS001G031082F03AtanH0 q11EdgeS001G031082F03AtanH1_exact hBridge33
theorem q11EdgeS001G031082F03AtanP0_exact : (q11EdgeS001G031082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G031082F03AtanP0 := by
  have hBridge1 : q11EdgeS001G031082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G031082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_32ce2c6a58792182 : q11EdgeS001G031082F03AtanP1 = N3.frac (136441030165921465009) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G031082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082F03AtanP1_exact : (q11EdgeS001G031082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G031082F03AtanP1 := by
  have hBridge1 : q11EdgeS001G031082F03AtanP1 = N3.frac (136441030165921465009) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_32ce2c6a58792182
  have hBridge2 : q11EdgeS001G031082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G031082F03AtanDown = N3.frac (11680797497) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11680797497 : Int) * (11680797497 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (136441030165921465009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G031082F03AtanDown * q11EdgeS001G031082F03AtanDown) = N3.frac (136441030165921465009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082F03AtanDown ^ 2) = (q11EdgeS001G031082F03AtanDown * q11EdgeS001G031082F03AtanDown) := pow_two q11EdgeS001G031082F03AtanDown
  have hBridge10 : (q11EdgeS001G031082F03AtanDown ^ 2) = N3.frac (136441030165921465009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (136441030165921465009 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (136441030165921465009 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082F03AtanP0 * (q11EdgeS001G031082F03AtanDown ^ 2)) = N3.frac (136441030165921465009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (136441030165921465009 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (136441030165921465009 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082F03AtanP0 * (q11EdgeS001G031082F03AtanDown ^ 2)) = q11EdgeS001G031082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082F03AtanDown ^ 2) 0 q11EdgeS001G031082F03AtanP0 q11EdgeS001G031082F03AtanP1 q11EdgeS001G031082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_33d0106c643a024e : q11EdgeS001G031082F03AtanP2 = N3.frac (18616154712737891197403771090732811370081) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G031082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082F03AtanP2_exact : (q11EdgeS001G031082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G031082F03AtanP2 := by
  have hBridge1 : q11EdgeS001G031082F03AtanP2 = N3.frac (18616154712737891197403771090732811370081) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_33d0106c643a024e
  have hBridge2 : q11EdgeS001G031082F03AtanP1 = N3.frac (136441030165921465009) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_32ce2c6a58792182
  have hBridge3 : q11EdgeS001G031082F03AtanDown = N3.frac (11680797497) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11680797497 : Int) * (11680797497 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (136441030165921465009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G031082F03AtanDown * q11EdgeS001G031082F03AtanDown) = N3.frac (136441030165921465009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082F03AtanDown ^ 2) = (q11EdgeS001G031082F03AtanDown * q11EdgeS001G031082F03AtanDown) := pow_two q11EdgeS001G031082F03AtanDown
  have hBridge10 : (q11EdgeS001G031082F03AtanDown ^ 2) = N3.frac (136441030165921465009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (136441030165921465009 : Int) * (136441030165921465009 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (18616154712737891197403771090732811370081 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082F03AtanP1 * (q11EdgeS001G031082F03AtanDown ^ 2)) = N3.frac (18616154712737891197403771090732811370081) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18616154712737891197403771090732811370081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (18616154712737891197403771090732811370081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082F03AtanP1 * (q11EdgeS001G031082F03AtanDown ^ 2)) = q11EdgeS001G031082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082F03AtanDown ^ 2) 1 q11EdgeS001G031082F03AtanP1 q11EdgeS001G031082F03AtanP2 q11EdgeS001G031082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_893f4f24ec8e5025 : q11EdgeS001G031082F03AtanP3 = N3.frac (2540007326734131657773374314402287154805232749339091990995729) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G031082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082F03AtanP3_exact : (q11EdgeS001G031082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G031082F03AtanP3 := by
  have hBridge1 : q11EdgeS001G031082F03AtanP3 = N3.frac (2540007326734131657773374314402287154805232749339091990995729) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_893f4f24ec8e5025
  have hBridge2 : q11EdgeS001G031082F03AtanP2 = N3.frac (18616154712737891197403771090732811370081) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_33d0106c643a024e
  have hBridge3 : q11EdgeS001G031082F03AtanDown = N3.frac (11680797497) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11680797497 : Int) * (11680797497 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (136441030165921465009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G031082F03AtanDown * q11EdgeS001G031082F03AtanDown) = N3.frac (136441030165921465009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082F03AtanDown ^ 2) = (q11EdgeS001G031082F03AtanDown * q11EdgeS001G031082F03AtanDown) := pow_two q11EdgeS001G031082F03AtanDown
  have hBridge10 : (q11EdgeS001G031082F03AtanDown ^ 2) = N3.frac (136441030165921465009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18616154712737891197403771090732811370081 : Int) * (136441030165921465009 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (2540007326734131657773374314402287154805232749339091990995729 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082F03AtanP2 * (q11EdgeS001G031082F03AtanDown ^ 2)) = N3.frac (2540007326734131657773374314402287154805232749339091990995729) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2540007326734131657773374314402287154805232749339091990995729 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (2540007326734131657773374314402287154805232749339091990995729 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082F03AtanP2 * (q11EdgeS001G031082F03AtanDown ^ 2)) = q11EdgeS001G031082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082F03AtanDown ^ 2) 2 q11EdgeS001G031082F03AtanP2 q11EdgeS001G031082F03AtanP3 q11EdgeS001G031082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c83bb7d83604f653 : q11EdgeS001G031082F03AtanP4 = N3.frac (346561216288593196327527554133835982916353858615144122345775010020699992341946561) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G031082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082F03AtanP4_exact : (q11EdgeS001G031082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G031082F03AtanP4 := by
  have hBridge1 : q11EdgeS001G031082F03AtanP4 = N3.frac (346561216288593196327527554133835982916353858615144122345775010020699992341946561) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c83bb7d83604f653
  have hBridge2 : q11EdgeS001G031082F03AtanP3 = N3.frac (2540007326734131657773374314402287154805232749339091990995729) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_893f4f24ec8e5025
  have hBridge3 : q11EdgeS001G031082F03AtanDown = N3.frac (11680797497) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11680797497 : Int) * (11680797497 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (136441030165921465009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G031082F03AtanDown * q11EdgeS001G031082F03AtanDown) = N3.frac (136441030165921465009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082F03AtanDown ^ 2) = (q11EdgeS001G031082F03AtanDown * q11EdgeS001G031082F03AtanDown) := pow_two q11EdgeS001G031082F03AtanDown
  have hBridge10 : (q11EdgeS001G031082F03AtanDown ^ 2) = N3.frac (136441030165921465009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2540007326734131657773374314402287154805232749339091990995729 : Int) * (136441030165921465009 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (346561216288593196327527554133835982916353858615144122345775010020699992341946561 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082F03AtanP3 * (q11EdgeS001G031082F03AtanDown ^ 2)) = N3.frac (346561216288593196327527554133835982916353858615144122345775010020699992341946561) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (346561216288593196327527554133835982916353858615144122345775010020699992341946561 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (346561216288593196327527554133835982916353858615144122345775010020699992341946561 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082F03AtanP3 * (q11EdgeS001G031082F03AtanDown ^ 2)) = q11EdgeS001G031082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082F03AtanDown ^ 2) 3 q11EdgeS001G031082F03AtanP3 q11EdgeS001G031082F03AtanP4 q11EdgeS001G031082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8b7d04fc34c5fb57 : q11EdgeS001G031082F03AtanP5 = N3.frac (47285169365970377679824373709694669736870344656325566177378327208771151600263499132848684283909384049) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G031082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082F03AtanP5_exact : (q11EdgeS001G031082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G031082F03AtanP5 := by
  have hBridge1 : q11EdgeS001G031082F03AtanP5 = N3.frac (47285169365970377679824373709694669736870344656325566177378327208771151600263499132848684283909384049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8b7d04fc34c5fb57
  have hBridge2 : q11EdgeS001G031082F03AtanP4 = N3.frac (346561216288593196327527554133835982916353858615144122345775010020699992341946561) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c83bb7d83604f653
  have hBridge3 : q11EdgeS001G031082F03AtanDown = N3.frac (11680797497) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11680797497 : Int) * (11680797497 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (136441030165921465009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G031082F03AtanDown * q11EdgeS001G031082F03AtanDown) = N3.frac (136441030165921465009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082F03AtanDown ^ 2) = (q11EdgeS001G031082F03AtanDown * q11EdgeS001G031082F03AtanDown) := pow_two q11EdgeS001G031082F03AtanDown
  have hBridge10 : (q11EdgeS001G031082F03AtanDown ^ 2) = N3.frac (136441030165921465009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (346561216288593196327527554133835982916353858615144122345775010020699992341946561 : Int) * (136441030165921465009 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (47285169365970377679824373709694669736870344656325566177378327208771151600263499132848684283909384049 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082F03AtanP4 * (q11EdgeS001G031082F03AtanDown ^ 2)) = N3.frac (47285169365970377679824373709694669736870344656325566177378327208771151600263499132848684283909384049) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (47285169365970377679824373709694669736870344656325566177378327208771151600263499132848684283909384049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (47285169365970377679824373709694669736870344656325566177378327208771151600263499132848684283909384049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082F03AtanP4 * (q11EdgeS001G031082F03AtanDown ^ 2)) = q11EdgeS001G031082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082F03AtanDown ^ 2) 4 q11EdgeS001G031082F03AtanP4 q11EdgeS001G031082F03AtanP5 q11EdgeS001G031082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_add93d039b52f693 : q11EdgeS001G031082F03AtanP6 = N3.frac (6451637219863069854524740503589156152146862470184000392638954223053752963951175361221735844392263598215489557212896241441) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G031082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082F03AtanP6_exact : (q11EdgeS001G031082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G031082F03AtanP6 := by
  have hBridge1 : q11EdgeS001G031082F03AtanP6 = N3.frac (6451637219863069854524740503589156152146862470184000392638954223053752963951175361221735844392263598215489557212896241441) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_add93d039b52f693
  have hBridge2 : q11EdgeS001G031082F03AtanP5 = N3.frac (47285169365970377679824373709694669736870344656325566177378327208771151600263499132848684283909384049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8b7d04fc34c5fb57
  have hBridge3 : q11EdgeS001G031082F03AtanDown = N3.frac (11680797497) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11680797497 : Int) * (11680797497 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (136441030165921465009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G031082F03AtanDown * q11EdgeS001G031082F03AtanDown) = N3.frac (136441030165921465009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082F03AtanDown ^ 2) = (q11EdgeS001G031082F03AtanDown * q11EdgeS001G031082F03AtanDown) := pow_two q11EdgeS001G031082F03AtanDown
  have hBridge10 : (q11EdgeS001G031082F03AtanDown ^ 2) = N3.frac (136441030165921465009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (47285169365970377679824373709694669736870344656325566177378327208771151600263499132848684283909384049 : Int) * (136441030165921465009 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (6451637219863069854524740503589156152146862470184000392638954223053752963951175361221735844392263598215489557212896241441 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082F03AtanP5 * (q11EdgeS001G031082F03AtanDown ^ 2)) = N3.frac (6451637219863069854524740503589156152146862470184000392638954223053752963951175361221735844392263598215489557212896241441) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6451637219863069854524740503589156152146862470184000392638954223053752963951175361221735844392263598215489557212896241441 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (6451637219863069854524740503589156152146862470184000392638954223053752963951175361221735844392263598215489557212896241441 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082F03AtanP5 * (q11EdgeS001G031082F03AtanDown ^ 2)) = q11EdgeS001G031082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082F03AtanDown ^ 2) 5 q11EdgeS001G031082F03AtanP5 q11EdgeS001G031082F03AtanP6 q11EdgeS001G031082F03AtanP5_exact hBridge19
def q11EdgeS001G031082F03AtanSeries : QI := ⟨((400951383385382508511895436164697743819480506308724695873804155548555495360273053158258437276184234633069603832023069871233511885222327625451236711241783903 : Rat) / (45045 * 2 ^ 507)), ((400951383402547933738123721647169820114979949531989974668782155330222411723729953420678670749183441074628945654795534336211745293566028619228010037577082273 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G031082F03AtanShifted : QI := ⟨((400951383385382508511895436164697743819480506308724695873804155548555495360273053158258437276184234633069603832023069871233511885222327625451236711241783903 : Rat) / (45045 * 2 ^ 507)), ((400951383402547933738123721647169820114979949531989974668782155330222411723729953420678670749183441074628945654795534336211745293566028619228010037577082273 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G031082F03AtanPositive : QI := ⟨((557815666752374422771974108162318042845815545125978012455512604194845724976209414709440935941823432327810619194459084062745697984597989149129196512127877163518155999319971 : Rat) / (859165191650390625 * 2 ^ 507)), ((557815666752701827277142950642775126949165911458130737088431937271296706546768207023111858325375798360399161344201544127264621085026003995337526585901171978376703161493597 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS001G031082F03AtanValue : QI := ⟨((1703750745727 : Rat) / 1099511627776), ((1703750745729 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_6813e4132080372b : q11EdgeS001G031082F03AtanSeries.lo = N3.frac (400951383385382508511895436164697743819480506308724695873804155548555495360273053158258437276184234633069603832023069871233511885222327625451236711241783903) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G031082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d773d2c834bb91e6 : q11EdgeS001G031082F03AtanSeries.hi = N3.frac (400951383402547933738123721647169820114979949531989974668782155330222411723729953420678670749183441074628945654795534336211745293566028619228010037577082273) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G031082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082F03AtanSeries_exact : atser q11EdgeS001G031082F03AtanRatio = q11EdgeS001G031082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G031082F03AtanRatio q11EdgeS001G031082F03AtanDown q11EdgeS001G031082F03AtanUp q11EdgeS001G031082F03AtanH0 q11EdgeS001G031082F03AtanP6 q11EdgeS001G031082F03AtanSeries
    q11EdgeS001G031082F03AtanDown_exact q11EdgeS001G031082F03AtanUp_exact q11EdgeS001G031082F03AtanH0_exact q11EdgeS001G031082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082F03AtanDown = N3.frac (11680797497) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G031082F03AtanUp = N3.frac (23361594995) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G031082F03AtanH0 = N3.frac (8736474371664202173471847498157469772825533297873908188946694357979723593928716069272781363086104075516213840107393742837) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5225439c1ef5ac6a
  have hBridge7 : q11EdgeS001G031082F03AtanP6 = N3.frac (6451637219863069854524740503589156152146862470184000392638954223053752963951175361221735844392263598215489557212896241441) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_add93d039b52f693
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (11680797497 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11680797497 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G031082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (11680797497 : Int) * (8736474371664202173471847498157469772825533297873908188946694357979723593928716069272781363086104075516213840107393742837 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (102048987973139860472391916056443485034273647963495702195056350523113577332714391058385183156164412680771289606443203042523891278989 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G031082F03AtanDown * q11EdgeS001G031082F03AtanH0) = N3.frac (102048987973139860472391916056443485034273647963495702195056350523113577332714391058385183156164412680771289606443203042523891278989) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (11680797497 : Int) * (6451637219863069854524740503589156152146862470184000392638954223053752963951175361221735844392263598215489557212896241441 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (75360267889328585039468742998898734698339222318128508915784113713343857317777220389566922913172334124199704086522036713144740473177 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G031082F03AtanDown * q11EdgeS001G031082F03AtanP6) = N3.frac (75360267889328585039468742998898734698339222318128508915784113713343857317777220389566922913172334124199704086522036713144740473177) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (75360267889328585039468742998898734698339222318128508915784113713343857317777220389566922913172334124199704086522036713144740473177 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (75360267889328585039468742998898734698339222318128508915784113713343857317777220389566922913172334124199704086522036713144740473177 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G031082F03AtanDown * q11EdgeS001G031082F03AtanP6) / (13 : Rat)) = N3.frac (75360267889328585039468742998898734698339222318128508915784113713343857317777220389566922913172334124199704086522036713144740473177) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((102048987973139860472391916056443485034273647963495702195056350523113577332714391058385183156164412680771289606443203042523891278989 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (75360267889328585039468742998898734698339222318128508915784113713343857317777220389566922913172334124199704086522036713144740473177 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (400951383385382508511895436164697743819480506308724695873804155548555495360273053158258437276184234633069603832023069871233511885222327625451236711241783903 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G031082F03AtanDown * q11EdgeS001G031082F03AtanH0) - ((q11EdgeS001G031082F03AtanDown * q11EdgeS001G031082F03AtanP6) / (13 : Rat))) = N3.frac (400951383385382508511895436164697743819480506308724695873804155548555495360273053158258437276184234633069603832023069871233511885222327625451236711241783903) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((102048987973139860472391916056443485034273647963495702195056350523113577332714391058385183156164412680771289606443203042523891278989 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (75360267889328585039468742998898734698339222318128508915784113713343857317777220389566922913172334124199704086522036713144740473177 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (400951383385382508512417682821170790913804024697707064105263646359220125927059437066291910207396430770369302607811354146714215834541925339873329762720900513 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G031082F03AtanDown * q11EdgeS001G031082F03AtanH0) + ((q11EdgeS001G031082F03AtanDown * q11EdgeS001G031082F03AtanP6) / (13 : Rat))) = N3.frac (400951383385382508512417682821170790913804024697707064105263646359220125927059437066291910207396430770369302607811354146714215834541925339873329762720900513) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((23361594995 : Int) * 549755813888 - (11680797497 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G031082F03AtanUp - q11EdgeS001G031082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((400951383385382508512417682821170790913804024697707064105263646359220125927059437066291910207396430770369302607811354146714215834541925339873329762720900513 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (400951383402547933738123721647169820114979949531989974668782155330222411723729953420678670749183441074628945654795534336211745293566028619228010037577082273 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G031082F03AtanDown * q11EdgeS001G031082F03AtanH0) + ((q11EdgeS001G031082F03AtanDown * q11EdgeS001G031082F03AtanP6) / (13 : Rat))) + (q11EdgeS001G031082F03AtanUp - q11EdgeS001G031082F03AtanDown)) = N3.frac (400951383402547933738123721647169820114979949531989974668782155330222411723729953420678670749183441074628945654795534336211745293566028619228010037577082273) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G031082F03AtanSeries.lo = N3.frac (400951383385382508511895436164697743819480506308724695873804155548555495360273053158258437276184234633069603832023069871233511885222327625451236711241783903) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6813e4132080372b
  have hBridge52 : q11EdgeS001G031082F03AtanSeries.hi = N3.frac (400951383402547933738123721647169820114979949531989974668782155330222411723729953420678670749183441074628945654795534336211745293566028619228010037577082273) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d773d2c834bb91e6
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (400951383385382508511895436164697743819480506308724695873804155548555495360273053158258437276184234633069603832023069871233511885222327625451236711241783903 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (400951383385382508511895436164697743819480506308724695873804155548555495360273053158258437276184234633069603832023069871233511885222327625451236711241783903 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G031082F03AtanDown * q11EdgeS001G031082F03AtanH0) - ((q11EdgeS001G031082F03AtanDown * q11EdgeS001G031082F03AtanP6) / (13 : Rat))) = q11EdgeS001G031082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (400951383402547933738123721647169820114979949531989974668782155330222411723729953420678670749183441074628945654795534336211745293566028619228010037577082273 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (400951383402547933738123721647169820114979949531989974668782155330222411723729953420678670749183441074628945654795534336211745293566028619228010037577082273 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G031082F03AtanDown * q11EdgeS001G031082F03AtanH0) + ((q11EdgeS001G031082F03AtanDown * q11EdgeS001G031082F03AtanP6) / (13 : Rat))) + (q11EdgeS001G031082F03AtanUp - q11EdgeS001G031082F03AtanDown)) = q11EdgeS001G031082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_cc4305a0d752c4b1 : q11EdgeS001G031082F03AtanShifted.lo = N3.frac (400951383385382508511895436164697743819480506308724695873804155548555495360273053158258437276184234633069603832023069871233511885222327625451236711241783903) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G031082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bbdc8dd0b4fd7d1c : q11EdgeS001G031082F03AtanShifted.hi = N3.frac (400951383402547933738123721647169820114979949531989974668782155330222411723729953420678670749183441074628945654795534336211745293566028619228010037577082273) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G031082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082F03AtanShifted_exact : atanS q11EdgeS001G031082F03AtanReduced = q11EdgeS001G031082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G031082F03AtanReduced q11EdgeS001G031082F03AtanRatio q11EdgeS001G031082F03AtanIndex q11EdgeS001G031082F03AtanSeries q11EdgeS001G031082F03AtanShifted
    q11EdgeS001G031082F03AtanIndex_exact q11EdgeS001G031082F03AtanRatio_exact q11EdgeS001G031082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082F03AtanSeries.lo = N3.frac (400951383385382508511895436164697743819480506308724695873804155548555495360273053158258437276184234633069603832023069871233511885222327625451236711241783903) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6813e4132080372b
  have hBridge5 : q11EdgeS001G031082F03AtanSeries.hi = N3.frac (400951383402547933738123721647169820114979949531989974668782155330222411723729953420678670749183441074628945654795534336211745293566028619228010037577082273) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d773d2c834bb91e6
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (400951383385382508511895436164697743819480506308724695873804155548555495360273053158258437276184234633069603832023069871233511885222327625451236711241783903 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (400951383385382508511895436164697743819480506308724695873804155548555495360273053158258437276184234633069603832023069871233511885222327625451236711241783903 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G031082F03AtanSeries.lo) = N3.frac (400951383385382508511895436164697743819480506308724695873804155548555495360273053158258437276184234633069603832023069871233511885222327625451236711241783903) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (400951383402547933738123721647169820114979949531989974668782155330222411723729953420678670749183441074628945654795534336211745293566028619228010037577082273 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (400951383402547933738123721647169820114979949531989974668782155330222411723729953420678670749183441074628945654795534336211745293566028619228010037577082273 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G031082F03AtanSeries.hi) = N3.frac (400951383402547933738123721647169820114979949531989974668782155330222411723729953420678670749183441074628945654795534336211745293566028619228010037577082273) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G031082F03AtanShifted.lo = N3.frac (400951383385382508511895436164697743819480506308724695873804155548555495360273053158258437276184234633069603832023069871233511885222327625451236711241783903) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cc4305a0d752c4b1
  have hBridge17 : q11EdgeS001G031082F03AtanShifted.hi = N3.frac (400951383402547933738123721647169820114979949531989974668782155330222411723729953420678670749183441074628945654795534336211745293566028619228010037577082273) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bbdc8dd0b4fd7d1c
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (400951383385382508511895436164697743819480506308724695873804155548555495360273053158258437276184234633069603832023069871233511885222327625451236711241783903 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (400951383385382508511895436164697743819480506308724695873804155548555495360273053158258437276184234633069603832023069871233511885222327625451236711241783903 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G031082F03AtanSeries.lo) = q11EdgeS001G031082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (400951383402547933738123721647169820114979949531989974668782155330222411723729953420678670749183441074628945654795534336211745293566028619228010037577082273 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (400951383402547933738123721647169820114979949531989974668782155330222411723729953420678670749183441074628945654795534336211745293566028619228010037577082273 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G031082F03AtanSeries.hi) = q11EdgeS001G031082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G031082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a6664b223fd20e8e : q11EdgeS001G031082F03AtanPositive.lo = N3.frac (557815666752374422771974108162318042845815545125978012455512604194845724976209414709440935941823432327810619194459084062745697984597989149129196512127877163518155999319971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G031082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_509d259d9ca12695 : q11EdgeS001G031082F03AtanPositive.hi = N3.frac (557815666752701827277142950642775126949165911458130737088431937271296706546768207023111858325375798360399161344201544127264621085026003995337526585901171978376703161493597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G031082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082F03AtanPositive_exact : atanP q11EdgeS001G031082F03AtanMagnitude = q11EdgeS001G031082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G031082F03AtanMagnitude q11EdgeS001G031082F03AtanReduced q11EdgeS001G031082F03AtanShifted q11EdgeS001G031082F03AtanPositive
    q11EdgeS001G031082F03AtanReduced_exact q11EdgeS001G031082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082F03AtanMagnitude = N3.frac (394432962560953789303) (8380614530000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (8380614530000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8380614529999999999 rfl
  have hInt7 : (1 : Int) * 8380614530000000000 < (394432962560953789303 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 386052348030953789302 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G031082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G031082F03AtanShifted.lo = N3.frac (400951383385382508511895436164697743819480506308724695873804155548555495360273053158258437276184234633069603832023069871233511885222327625451236711241783903) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cc4305a0d752c4b1
  have hBridge24 : q11EdgeS001G031082F03AtanShifted.hi = N3.frac (400951383402547933738123721647169820114979949531989974668782155330222411723729953420678670749183441074628945654795534336211745293566028619228010037577082273) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bbdc8dd0b4fd7d1c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (400951383402547933738123721647169820114979949531989974668782155330222411723729953420678670749183441074628945654795534336211745293566028619228010037577082273 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (557815666752374422771974108162318042845815545125978012455512604194845724976209414709440935941823432327810619194459084062745697984597989149129196512127877163518155999319971 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G031082F03AtanShifted.hi) = N3.frac (557815666752374422771974108162318042845815545125978012455512604194845724976209414709440935941823432327810619194459084062745697984597989149129196512127877163518155999319971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (400951383385382508511895436164697743819480506308724695873804155548555495360273053158258437276184234633069603832023069871233511885222327625451236711241783903 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (557815666752701827277142950642775126949165911458130737088431937271296706546768207023111858325375798360399161344201544127264621085026003995337526585901171978376703161493597 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G031082F03AtanShifted.lo) = N3.frac (557815666752701827277142950642775126949165911458130737088431937271296706546768207023111858325375798360399161344201544127264621085026003995337526585901171978376703161493597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G031082F03AtanPositive.lo = N3.frac (557815666752374422771974108162318042845815545125978012455512604194845724976209414709440935941823432327810619194459084062745697984597989149129196512127877163518155999319971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a6664b223fd20e8e
  have hBridge46 : q11EdgeS001G031082F03AtanPositive.hi = N3.frac (557815666752701827277142950642775126949165911458130737088431937271296706546768207023111858325375798360399161344201544127264621085026003995337526585901171978376703161493597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_509d259d9ca12695
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (557815666752374422771974108162318042845815545125978012455512604194845724976209414709440935941823432327810619194459084062745697984597989149129196512127877163518155999319971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (557815666752374422771974108162318042845815545125978012455512604194845724976209414709440935941823432327810619194459084062745697984597989149129196512127877163518155999319971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G031082F03AtanShifted.hi) = q11EdgeS001G031082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (557815666752701827277142950642775126949165911458130737088431937271296706546768207023111858325375798360399161344201544127264621085026003995337526585901171978376703161493597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (557815666752701827277142950642775126949165911458130737088431937271296706546768207023111858325375798360399161344201544127264621085026003995337526585901171978376703161493597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G031082F03AtanShifted.lo) = q11EdgeS001G031082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G031082F03AtanValue_exact : atanI q11EdgeS001G031082F03AtanArgument = q11EdgeS001G031082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G031082F03AtanArgument q11EdgeS001G031082F03AtanMagnitude q11EdgeS001G031082F03AtanPositive q11EdgeS001G031082F03AtanValue
    q11EdgeS001G031082F03AtanMagnitude_exact q11EdgeS001G031082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082F03AtanArgument = N3.frac (394432962560953789303) (8380614530000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (8380614530000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8380614529999999999 rfl
  have hInt7 : (0 : Int) * 8380614530000000000 ≤ (394432962560953789303 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 394432962560953789303 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G031082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G031082F03AtanPositive.lo = N3.frac (557815666752374422771974108162318042845815545125978012455512604194845724976209414709440935941823432327810619194459084062745697984597989149129196512127877163518155999319971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a6664b223fd20e8e
  have hBridge10 : q11EdgeS001G031082F03AtanPositive.hi = N3.frac (557815666752701827277142950642775126949165911458130737088431937271296706546768207023111858325375798360399161344201544127264621085026003995337526585901171978376703161493597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_509d259d9ca12695
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1703750745727 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (557815666752374422771974108162318042845815545125978012455512604194845724976209414709440935941823432327810619194459084062745697984597989149129196512127877163518155999319971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 192250049865229789854625442589023339317466163897599327978232493000003023230774096113903607966647355059479506267192397699761189955574260180078175676755025742201263275114496 rfl
  have hInt13 : (557815666752374422771974108162318042845815545125978012455512604194845724976209414709440935941823432327810619194459084062745697984597989149129196512127877163518155999319971 : Int) * 1099511627776 < ((1703750745727 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 167735008564168917505589718284021591863194580643440353277321363630588643905574940323393514369339834293210168260458831300751972449478004297673737226720174257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS001G031082F03AtanPositive.lo) = N3.frac (1703750745727) 1099511627776 := root129_rdn_cert (1703750745727 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1703750745729 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (557815666752701827277142950642775126949165911458130737088431937271296706546768207023111858325375798360399161344201544127264621085026003995337526585901171978376703161493597 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 192250051855220883899516292701273109247954366731187632511615236087486090807458107615622271458259207616908436461416289205423353417337296727495811057141567210190240871350271 rfl
  have hInt17 : (557815666752701827277142950642775126949165911458130737088431937271296706546768207023111858325375798360399161344201544127264621085026003995337526585901171978376703161493597 : Int) * 1099511627776 ≤ (1703750745729 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 167735006574177823460698868171771821932706377809852048743938620543105576328890928821674850877727981735781238066234939795089808987714967750256101846333632789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS001G031082F03AtanPositive.hi) = N3.frac (1703750745729) 1099511627776 := root129_rup_cert (1703750745729 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G031082F03AtanValue.lo = N3.frac (1703750745727) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G031082F03AtanValue.hi = N3.frac (1703750745729) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1703750745727 : Int) * 1099511627776 = (1703750745727 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G031082F03AtanPositive.lo) = q11EdgeS001G031082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1703750745729 : Int) * 1099511627776 = (1703750745729 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G031082F03AtanPositive.hi) = q11EdgeS001G031082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G031082F03 : EV := ⟨⟨((2619852640461 : Rat) / 549755813888), ((5239705280929 : Rat) / 1099511627776)⟩, ⟨((975795060929 : Rat) / 549755813888), ((1951590121859 : Rat) / 1099511627776)⟩, ⟨((1703750745727 : Rat) / 1099511627776), ((1703750745729 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G031082F03AtU_exact : edge q11EdgeS001G031082F03U q11EdgeS001G031082Y = q11EdgeS001G031082F03 := by
  refine q11Edge082_exact q11EdgeS001G031082F03U q11EdgeS001G031082Y q11EdgeS001G031082F03LogArgument q11EdgeS001G031082F03AtanArgument q11EdgeS001G031082F03LogValue q11EdgeS001G031082F03AtanValue q11EdgeS001G031082F03
    q11EdgeS001G031082F03LogArgument_exact q11EdgeS001G031082F03AtanArgument_exact q11EdgeS001G031082F03LogValue_exact q11EdgeS001G031082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082F03U = N3.frac (1183298887682861367909) (200602689021094205000) := rfl
  have hBridge5 : q11EdgeS001G031082Y = N3.frac (5028368718000000) (40120537804218841) := rfl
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
  have hInt17 : 0 < (200602689021094205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200602689021094204999 rfl
  have hInt18 : (0 : Int) * 200602689021094205000 ≤ (1183298887682861367909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1183298887682861367909 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G031082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40120537804218841 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40120537804218840 rfl
  have hInt22 : (0 : Int) * 40120537804218841 ≤ (5028368718000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5028368718000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G031082F03LogValue.lo = N3.frac (975795060929) (274877906944) := rfl
  have hBridge25 : q11EdgeS001G031082F03LogValue.hi = N3.frac (1951590121859) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (975795060929 : Int) * (549755813888 : Int) = (975795060929 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082F03LogValue.lo) = N3.frac (975795060929) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1951590121859 : Int) * (1099511627776 : Int) = (1951590121859 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082F03LogValue.hi) = N3.frac (1951590121859) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G031082F03AtanValue.lo = N3.frac (1703750745727) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G031082F03AtanValue.hi = N3.frac (1703750745729) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((975795060929 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (426039247041 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082F03LogValue.lo) - (1 : Rat)) = N3.frac (426039247041) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (110282494570913006670095319040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1183298887682861367909 : Int) * (426039247041 : Int) * (110282494570913006670095319040000 : Int) = (504131767132859086384337640607269 : Int) * 200602689021094205000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS001G031082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082F03LogValue.lo) - (1 : Rat))) = N3.frac (504131767132859086384337640607269) (110282494570913006670095319040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40120537804218841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (344632795534103145844047872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5028368718000000 : Int) * (1703750745727 : Int) * (344632795534103145844047872 : Int) = (66930366820959523187390625 : Int) * 40120537804218841 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G031082Y * q11EdgeS001G031082F03AtanValue.lo) = N3.frac (66930366820959523187390625) (344632795534103145844047872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (110282494570913006670095319040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (344632795534103145844047872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (110282494570913006670095319040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((504131767132859086384337640607269 : Int) * 344632795534103145844047872 + (66930366820959523187390625 : Int) * 110282494570913006670095319040000) * (110282494570913006670095319040000 : Int) = (525549484515566133804302640607269 : Int) * 110282494570913006670095319040000 * 344632795534103145844047872 := rfl
  have hBridge57 : ((q11EdgeS001G031082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082F03AtanValue.lo)) = N3.frac (525549484515566133804302640607269) (110282494570913006670095319040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1951590121859 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (852078494083 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082F03LogValue.hi) - (1 : Rat)) = N3.frac (852078494083) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (220564989141826013340190638080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1183298887682861367909 : Int) * (852078494083 : Int) * (220564989141826013340190638080000 : Int) = (1008263534266901471656358142582447 : Int) * 200602689021094205000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G031082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082F03LogValue.hi) - (1 : Rat))) = N3.frac (1008263534266901471656358142582447) (220564989141826013340190638080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40120537804218841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (344632795534103145844047872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5028368718000000 : Int) * (1703750745729 : Int) * (344632795534103145844047872 : Int) = (66930366821038091448609375 : Int) * 40120537804218841 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G031082Y * q11EdgeS001G031082F03AtanValue.hi) = N3.frac (66930366821038091448609375) (344632795534103145844047872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (220564989141826013340190638080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (344632795534103145844047872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (220564989141826013340190638080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1008263534266901471656358142582447 : Int) * 344632795534103145844047872 + (66930366821038091448609375 : Int) * 220564989141826013340190638080000) * (220564989141826013340190638080000 : Int) = (1051098969032365850183468142582447 : Int) * 220564989141826013340190638080000 * 344632795534103145844047872 := rfl
  have hBridge77 : ((q11EdgeS001G031082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082F03AtanValue.hi)) = N3.frac (1051098969032365850183468142582447) (220564989141826013340190638080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (110282494570913006670095319040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5239705280922 : Int) * 110282494570913006670095319040000 ≤ (525549484515566133804302640607269 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83151124992362379633039973023744 rfl
  have hInt80 : (525549484515566133804302640607269 : Int) * 1099511627776 < ((5239705280922 : Int)+1) * 110282494570913006670095319040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27131369578550627037055346016255 rfl
  have hBridge81 : (rdn ((q11EdgeS001G031082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082F03AtanValue.lo))) = N3.frac (5239705280922) 1099511627776 := root129_rdn_cert (5239705280922 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (220564989141826013340190638080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5239705280929 : Int)-1) * 220564989141826013340190638080000 < (1051098969032365850183468142582447 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199250700017342761823586717007871 rfl
  have hInt84 : (1051098969032365850183468142582447 : Int) * 1099511627776 ≤ (5239705280929 : Int) * 220564989141826013340190638080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21314289124483251516603921072128 rfl
  have hBridge85 : (rup ((q11EdgeS001G031082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082F03AtanValue.hi))) = N3.frac (5239705280929) 1099511627776 := root129_rup_cert (5239705280929 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G031082F03.g.lo = N3.frac (2619852640461) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5239705280922 : Int) * 549755813888 = (2619852640461 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G031082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082F03AtanValue.lo))) = q11EdgeS001G031082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G031082F03.g.hi = N3.frac (5239705280929) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5239705280929 : Int) * 1099511627776 = (5239705280929 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G031082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082F03AtanValue.hi))) = q11EdgeS001G031082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G031082F03.l.lo = N3.frac (975795060929) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (975795060929 : Int) * 549755813888 = (975795060929 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082F03LogValue.lo) = q11EdgeS001G031082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G031082F03.l.hi = N3.frac (1951590121859) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1951590121859 : Int) * 1099511627776 = (1951590121859 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082F03LogValue.hi) = q11EdgeS001G031082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G031082F03.a.lo = N3.frac (1703750745727) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1703750745727 : Int) * 1099511627776 = (1703750745727 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G031082F03AtanValue.lo = q11EdgeS001G031082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G031082F03.a.hi = N3.frac (1703750745729) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1703750745729 : Int) * 1099511627776 = (1703750745729 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G031082F03AtanValue.hi = q11EdgeS001G031082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G031082F03_exact : edge (q11EdgeS001G031082X + frequencyEdge 3) q11EdgeS001G031082Y = q11EdgeS001G031082F03 := by
  rw [q11EdgeS001G031082F03U_exact]
  exact q11EdgeS001G031082F03AtU_exact

end Li2Lean.P0.Q11Data
end
