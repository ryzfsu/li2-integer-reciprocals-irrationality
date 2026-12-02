/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G033.Coordinates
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
def q11EdgeS004G033082F00U : Rat := ((942336738802831999581 : Rat) / 409946365931480845000)
def q11EdgeS004G033082F00LogArgument : Rat := ((1047691806666706413459049283107226784175561 : Rat) / 168056022940427598817413414601914025000000)
def q11EdgeS004G033082F00AtanArgument : Rat := ((942336738802831999581 : Rat) / 399616412787500000000)
theorem q11EdgeS004G033082F00U_exact : q11EdgeS004G033082X + frequencyEdge 0 = q11EdgeS004G033082F00U := by
  have hBridge1 : q11EdgeS004G033082X = N3.frac (737363555837091577081) (409946365931480845000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((737363555837091577081 : Int) * 2 + (1 : Int) * 409946365931480845000) * (409946365931480845000 : Int) = (942336738802831999581 : Int) * 409946365931480845000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G033082X + frequencyEdge 0) = N3.frac (942336738802831999581) (409946365931480845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G033082F00U = N3.frac (942336738802831999581) (409946365931480845000) := rfl
  have hInt9 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (942336738802831999581 : Int) * 409946365931480845000 = (942336738802831999581 : Int) * 409946365931480845000 := rfl
  have hBridge12 : (q11EdgeS004G033082X + frequencyEdge 0) = q11EdgeS004G033082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G033082F00LogArgument_exact : q11EdgeS004G033082F00U ^ 2 + q11EdgeS004G033082Y ^ 2 = q11EdgeS004G033082F00LogArgument := by
  have hBridge1 : q11EdgeS004G033082F00U = N3.frac (942336738802831999581) (409946365931480845000) := rfl
  have hInt2 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (168056022940427598817413414601914025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (942336738802831999581 : Int) * (942336738802831999581 : Int) * (168056022940427598817413414601914025000000 : Int) = (887998529297556819938893033107226784175561 : Int) * 409946365931480845000 * 409946365931480845000 := rfl
  have hBridge6 : (q11EdgeS004G033082F00U * q11EdgeS004G033082F00U) = N3.frac (887998529297556819938893033107226784175561) (168056022940427598817413414601914025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082F00U ^ 2) = (q11EdgeS004G033082F00U * q11EdgeS004G033082F00U) := pow_two q11EdgeS004G033082F00U
  have hBridge8 : (q11EdgeS004G033082F00U ^ 2) = N3.frac (887998529297556819938893033107226784175561) (168056022940427598817413414601914025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082Y = N3.frac (79923282557500000) (81989273186296169) := rfl
  have hInt10 : (81989273186296169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (81989273186296169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6722240917617103952696536584076561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (79923282557500000 : Int) * (79923282557500000 : Int) * (6722240917617103952696536584076561 : Int) = (6387731094765983740806250000000000 : Int) * 81989273186296169 * 81989273186296169 := rfl
  have hBridge14 : (q11EdgeS004G033082Y * q11EdgeS004G033082Y) = N3.frac (6387731094765983740806250000000000) (6722240917617103952696536584076561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G033082Y ^ 2) = (q11EdgeS004G033082Y * q11EdgeS004G033082Y) := pow_two q11EdgeS004G033082Y
  have hBridge16 : (q11EdgeS004G033082Y ^ 2) = N3.frac (6387731094765983740806250000000000) (6722240917617103952696536584076561) := hBridge15.trans hBridge14
  have hInt17 : (168056022940427598817413414601914025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6722240917617103952696536584076561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (168056022940427598817413414601914025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((887998529297556819938893033107226784175561 : Int) * 6722240917617103952696536584076561 + (6387731094765983740806250000000000 : Int) * 168056022940427598817413414601914025000000) * (168056022940427598817413414601914025000000 : Int) = (1047691806666706413459049283107226784175561 : Int) * 168056022940427598817413414601914025000000 * 6722240917617103952696536584076561 := rfl
  have hBridge21 : ((q11EdgeS004G033082F00U ^ 2) + (q11EdgeS004G033082Y ^ 2)) = N3.frac (1047691806666706413459049283107226784175561) (168056022940427598817413414601914025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G033082F00LogArgument = N3.frac (1047691806666706413459049283107226784175561) (168056022940427598817413414601914025000000) := rfl
  have hInt23 : (168056022940427598817413414601914025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (168056022940427598817413414601914025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1047691806666706413459049283107226784175561 : Int) * 168056022940427598817413414601914025000000 = (1047691806666706413459049283107226784175561 : Int) * 168056022940427598817413414601914025000000 := rfl
  have hBridge26 : ((q11EdgeS004G033082F00U ^ 2) + (q11EdgeS004G033082Y ^ 2)) = q11EdgeS004G033082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G033082F00AtanArgument_exact : q11EdgeS004G033082F00U / q11EdgeS004G033082Y = q11EdgeS004G033082F00AtanArgument := by
  have hBridge1 : q11EdgeS004G033082F00U = N3.frac (942336738802831999581) (409946365931480845000) := rfl
  have hBridge2 : q11EdgeS004G033082Y = N3.frac (79923282557500000) (81989273186296169) := rfl
  have hInt3 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (81989273186296169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (399616412787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79923282557500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (942336738802831999581 : Int) * 81989273186296169 * (399616412787500000000 : Int) = (942336738802831999581 : Int) * 409946365931480845000 * (79923282557500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G033082F00U / q11EdgeS004G033082Y) = N3.frac (942336738802831999581) (399616412787500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G033082F00AtanArgument = N3.frac (942336738802831999581) (399616412787500000000) := rfl
  have hInt10 : (399616412787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (399616412787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (942336738802831999581 : Int) * 399616412787500000000 = (942336738802831999581 : Int) * 399616412787500000000 := rfl
  have hBridge13 : (q11EdgeS004G033082F00U / q11EdgeS004G033082Y) = q11EdgeS004G033082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G033082F00LogK : Int := 3
def q11EdgeS004G033082F00LogDown : Rat := ((856819428129 : Rat) / 1099511627776)
def q11EdgeS004G033082F00LogUp : Rat := ((428409714065 : Rat) / 549755813888)
def q11EdgeS004G033082F00LogY : Rat := ((-242692199647 : Rat) / 1956331055905)
theorem q11EdgeS004G033082F00LogK_exact : logRed q11EdgeS004G033082F00LogArgument = q11EdgeS004G033082F00LogK := by
  have hBridge1 : q11EdgeS004G033082F00LogArgument = N3.frac (1047691806666706413459049283107226784175561) (168056022940427598817413414601914025000000) := rfl
  have hInt2 : (168056022940427598817413414601914025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (79062040186809180620647398859676064882041 : Int) * 1047691806666706413459049283107226784175561 + (-492887135330081726610586999332294043393156 : Int) * 168056022940427598817413414601914025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G033082F00LogArgument.num = (1047691806666706413459049283107226784175561 : Int) ∧ q11EdgeS004G033082F00LogArgument.den = (168056022940427598817413414601914025000000 : Nat) := N3.canonical hInt2 (79062040186809180620647398859676064882041) (-492887135330081726610586999332294043393156) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 1047691806666706413459049283107226784175561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1047691806666706413459049283107226784175561 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1047691806666706413459049283107226784175561 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 168056022940427598817413414601914025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (168056022940427598817413414601914025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 168056022940427598817413414601914025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (168056022940427598817413414601914025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1344448183523420790539307316815312200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1047691806666706413459049283107226784175561 : Int) * 1 * (1344448183523420790539307316815312200000000 : Int) = (1047691806666706413459049283107226784175561 : Int) * 168056022940427598817413414601914025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS004G033082F00LogArgument / pow2z (3 : Int)) = N3.frac (1047691806666706413459049283107226784175561) (1344448183523420790539307316815312200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1344448183523420790539307316815312200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1344448183523420790539307316815312199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1047691806666706413459049283107226784175561 : Int) * 3 ≤ (4 : Int) * 1344448183523420790539307316815312200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2234717314093563921780081417939568447473317 rfl
  have hBridge42 : (q11EdgeS004G033082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1344448183523420790539307316815312200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1344448183523420790539307316815312199999999 rfl
  have hInt45 : (2 : Int) * 1344448183523420790539307316815312200000000 ≤ (1047691806666706413459049283107226784175561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 454179052953277659298533215691055952526683 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G033082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 136 = 3 := rfl
  have he : (Nat.log2 q11EdgeS004G033082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G033082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1047691806666706413459049283107226784175561 : Int) - (Nat.log2 168056022940427598817413414601914025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G033082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS004G033082F00LogDown_exact : rdn (q11EdgeS004G033082F00LogArgument / pow2z q11EdgeS004G033082F00LogK) = q11EdgeS004G033082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G033082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS004G033082F00LogK]
  have hBridge8 : pow2z q11EdgeS004G033082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082F00LogArgument = N3.frac (1047691806666706413459049283107226784175561) (168056022940427598817413414601914025000000) := rfl
  have hInt10 : (168056022940427598817413414601914025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1344448183523420790539307316815312200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1047691806666706413459049283107226784175561 : Int) * 1 * (1344448183523420790539307316815312200000000 : Int) = (1047691806666706413459049283107226784175561 : Int) * 168056022940427598817413414601914025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082F00LogArgument / pow2z q11EdgeS004G033082F00LogK) = N3.frac (1047691806666706413459049283107226784175561) (1344448183523420790539307316815312200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1344448183523420790539307316815312200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (856819428129 : Int) * 1344448183523420790539307316815312200000000 ≤ (1047691806666706413459049283107226784175561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 78415339339763297151555903460039467982336 rfl
  have hInt18 : (1047691806666706413459049283107226784175561 : Int) * 1099511627776 < ((856819428129 : Int)+1) * 1344448183523420790539307316815312200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1266032844183657493387751413355272732017663 rfl
  have hBridge19 : (rdn (q11EdgeS004G033082F00LogArgument / pow2z q11EdgeS004G033082F00LogK)) = N3.frac (856819428129) 1099511627776 := root129_rdn_cert (856819428129 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G033082F00LogDown = N3.frac (856819428129) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (856819428129 : Int) * 1099511627776 = (856819428129 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G033082F00LogArgument / pow2z q11EdgeS004G033082F00LogK)) = q11EdgeS004G033082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G033082F00LogUp_exact : rup (q11EdgeS004G033082F00LogArgument / pow2z q11EdgeS004G033082F00LogK) = q11EdgeS004G033082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G033082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS004G033082F00LogK]
  have hBridge8 : pow2z q11EdgeS004G033082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082F00LogArgument = N3.frac (1047691806666706413459049283107226784175561) (168056022940427598817413414601914025000000) := rfl
  have hInt10 : (168056022940427598817413414601914025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1344448183523420790539307316815312200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1047691806666706413459049283107226784175561 : Int) * 1 * (1344448183523420790539307316815312200000000 : Int) = (1047691806666706413459049283107226784175561 : Int) * 168056022940427598817413414601914025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082F00LogArgument / pow2z q11EdgeS004G033082F00LogK) = N3.frac (1047691806666706413459049283107226784175561) (1344448183523420790539307316815312200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1344448183523420790539307316815312200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((856819428130 : Int)-1) * 1344448183523420790539307316815312200000000 < (1047691806666706413459049283107226784175561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78415339339763297151555903460039467982335 rfl
  have hInt18 : (1047691806666706413459049283107226784175561 : Int) * 1099511627776 ≤ (856819428130 : Int) * 1344448183523420790539307316815312200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1266032844183657493387751413355272732017664 rfl
  have hBridge19 : (rup (q11EdgeS004G033082F00LogArgument / pow2z q11EdgeS004G033082F00LogK)) = N3.frac (856819428130) 1099511627776 := root129_rup_cert (856819428130 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G033082F00LogUp = N3.frac (428409714065) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (856819428130 : Int) * 549755813888 = (428409714065 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G033082F00LogArgument / pow2z q11EdgeS004G033082F00LogK)) = q11EdgeS004G033082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G033082F00LogY_exact : logCoordinate q11EdgeS004G033082F00LogDown = q11EdgeS004G033082F00LogY := by
  have hBridge1 : q11EdgeS004G033082F00LogDown = N3.frac (856819428129) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((856819428129 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-242692199647 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G033082F00LogDown - (1 : Rat)) = N3.frac (-242692199647) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((856819428129 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1956331055905 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G033082F00LogDown + (1 : Rat)) = N3.frac (1956331055905) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1956331055905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1956331055905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-242692199647 : Int) * 1099511627776 * (1956331055905 : Int) = (-242692199647 : Int) * 1099511627776 * (1956331055905 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G033082F00LogDown - (1 : Rat)) / (q11EdgeS004G033082F00LogDown + (1 : Rat))) = N3.frac (-242692199647) (1956331055905) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G033082F00LogDown = ((q11EdgeS004G033082F00LogDown - (1 : Rat)) / (q11EdgeS004G033082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G033082F00LogDown = N3.frac (-242692199647) (1956331055905) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G033082F00LogY = N3.frac (-242692199647) (1956331055905) := rfl
  have hInt23 : (1956331055905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1956331055905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-242692199647 : Int) * 1956331055905 = (-242692199647 : Int) * 1956331055905 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G033082F00LogDown = q11EdgeS004G033082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G033082F00LogH0 : Rat := ((572004698989637341180994554897901669622567633878342910450103334819463565071179953429482286504553339218333156865157275102822012 : Rat) / 569058253699731107128333148858567131417472079241825495437984961767280430012060534830569767463969993139431612034865157158203125)
def q11EdgeS004G033082F00LogH1 : Rat := ((50024959487553950974034489907821516674119268964532089042293765388492796403412695322712960216375142343 : Rat) / 148686667702585392206340012215270221052736500279794008697315858795492123565144994952365252018833203125)
def q11EdgeS004G033082F00LogH2 : Rat := ((7856380621412161357998193993960719745693066687972127389654790788527503478752 : Rat) / 38849669623040732276002882213491570091742382782892225651027707146987580203125)
def q11EdgeS004G033082F00LogH3 : Rat := ((1467698219365656450806760953869505281056775033582703 : Rat) / 10150855171752362106449148338753382435252305109283125)
def q11EdgeS004G033082F00LogH4 : Rat := ((42629638737207588351380756 : Rat) / 378895888829538851301533475)
def q11EdgeS004G033082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G033082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G033082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G033082F00LogP1 : Rat := ((58899503769499306924609 : Rat) / 3827231200298372235369025)
def q11EdgeS004G033082F00LogP2 : Rat := ((3469151544293263065537040496107604497609802881 : Rat) / 14647698660537319056925177977999108853177929450625)
def q11EdgeS004G033082F00LogP3 : Rat := ((204331304460065389758491042935246188241616915917646205656802817998529 : Rat) / 56060129326177102851375010409078744721128979484692966307399288812391890625)
def q11EdgeS004G033082F00LogP4 : Rat := ((12035012437272331969297997678132626775172469772326770423403757965254796025930171267675900161 : Rat) / 214555076049906770860519498146133075112173882077624832175058959300854435158939386655649714312890625)
def q11EdgeS004G033082F00LogP5 : Rat := ((708856260415092757952772120127521795455471223505333361610450862237599540762125103992086978237535115449334637962049 : Rat) / 821151881240593228179412913215825586460998671344625534542546842377028037535440887201399375849884549984749800916111337890625)
def q11EdgeS004G033082F00LogP6 : Rat := ((41751281982351938240901602604189957426226244017112913012787536943647835848129224853975891342579123767453355206771606595698810109446163841 : Rat) / 3142738100067702031780204246335066346194806466030720749062809413279323710367200385978172535689385166399025444603852555122009670178333953261962890625)
theorem q11EdgeS004G033082F00LogH6_exact : hsum (q11EdgeS004G033082F00LogY ^ 2) 6 0 = q11EdgeS004G033082F00LogH6 := by
  have hBridge1 : q11EdgeS004G033082F00LogY = N3.frac (-242692199647) (1956331055905) := rfl
  have hInt2 : (1956331055905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1956331055905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3827231200298372235369025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-242692199647 : Int) * (-242692199647 : Int) * (3827231200298372235369025 : Int) = (58899503769499306924609 : Int) * 1956331055905 * 1956331055905 := rfl
  have hBridge6 : (q11EdgeS004G033082F00LogY * q11EdgeS004G033082F00LogY) = N3.frac (58899503769499306924609) (3827231200298372235369025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082F00LogY ^ 2) = (q11EdgeS004G033082F00LogY * q11EdgeS004G033082F00LogY) := pow_two q11EdgeS004G033082F00LogY
  have hBridge8 : (q11EdgeS004G033082F00LogY ^ 2) = N3.frac (58899503769499306924609) (3827231200298372235369025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G033082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G033082F00LogH5_exact : hsum (q11EdgeS004G033082F00LogY ^ 2) 5 1 = q11EdgeS004G033082F00LogH5 := by
  have hBridge1 : q11EdgeS004G033082F00LogY = N3.frac (-242692199647) (1956331055905) := rfl
  have hInt2 : (1956331055905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1956331055905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3827231200298372235369025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-242692199647 : Int) * (-242692199647 : Int) * (3827231200298372235369025 : Int) = (58899503769499306924609 : Int) * 1956331055905 * 1956331055905 := rfl
  have hBridge6 : (q11EdgeS004G033082F00LogY * q11EdgeS004G033082F00LogY) = N3.frac (58899503769499306924609) (3827231200298372235369025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082F00LogY ^ 2) = (q11EdgeS004G033082F00LogY * q11EdgeS004G033082F00LogY) := pow_two q11EdgeS004G033082F00LogY
  have hBridge8 : (q11EdgeS004G033082F00LogY ^ 2) = N3.frac (58899503769499306924609) (3827231200298372235369025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3827231200298372235369025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (58899503769499306924609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3827231200298372235369025 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G033082F00LogY ^ 2) * q11EdgeS004G033082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G033082F00LogY ^ 2) * q11EdgeS004G033082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G033082F00LogY ^ 2) * q11EdgeS004G033082F00LogH6)) = q11EdgeS004G033082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082F00LogY ^ 2) 5 0 q11EdgeS004G033082F00LogH6 q11EdgeS004G033082F00LogH5 q11EdgeS004G033082F00LogH6_exact hBridge32
theorem q11EdgeS004G033082F00LogH4_exact : hsum (q11EdgeS004G033082F00LogY ^ 2) 4 2 = q11EdgeS004G033082F00LogH4 := by
  have hBridge1 : q11EdgeS004G033082F00LogY = N3.frac (-242692199647) (1956331055905) := rfl
  have hInt2 : (1956331055905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1956331055905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3827231200298372235369025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-242692199647 : Int) * (-242692199647 : Int) * (3827231200298372235369025 : Int) = (58899503769499306924609 : Int) * 1956331055905 * 1956331055905 := rfl
  have hBridge6 : (q11EdgeS004G033082F00LogY * q11EdgeS004G033082F00LogY) = N3.frac (58899503769499306924609) (3827231200298372235369025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082F00LogY ^ 2) = (q11EdgeS004G033082F00LogY * q11EdgeS004G033082F00LogY) := pow_two q11EdgeS004G033082F00LogY
  have hBridge8 : (q11EdgeS004G033082F00LogY ^ 2) = N3.frac (58899503769499306924609) (3827231200298372235369025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082F00LogH4 = N3.frac (42629638737207588351380756) (378895888829538851301533475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3827231200298372235369025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42099543203282094589059275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (58899503769499306924609 : Int) * (1 : Int) * (42099543203282094589059275 : Int) = (58899503769499306924609 : Int) * 3827231200298372235369025 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G033082F00LogY ^ 2) * q11EdgeS004G033082F00LogH5) = N3.frac (58899503769499306924609) (42099543203282094589059275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42099543203282094589059275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (378895888829538851301533475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42099543203282094589059275 + (58899503769499306924609 : Int) * 9) * (378895888829538851301533475 : Int) = (42629638737207588351380756 : Int) * 9 * 42099543203282094589059275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G033082F00LogY ^ 2) * q11EdgeS004G033082F00LogH5)) = N3.frac (42629638737207588351380756) (378895888829538851301533475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (378895888829538851301533475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (378895888829538851301533475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (42629638737207588351380756 : Int) * 378895888829538851301533475 = (42629638737207588351380756 : Int) * 378895888829538851301533475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G033082F00LogY ^ 2) * q11EdgeS004G033082F00LogH5)) = q11EdgeS004G033082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082F00LogY ^ 2) 4 1 q11EdgeS004G033082F00LogH5 q11EdgeS004G033082F00LogH4 q11EdgeS004G033082F00LogH5_exact hBridge32
theorem q11EdgeS004G033082F00LogH3_exact : hsum (q11EdgeS004G033082F00LogY ^ 2) 3 3 = q11EdgeS004G033082F00LogH3 := by
  have hBridge1 : q11EdgeS004G033082F00LogY = N3.frac (-242692199647) (1956331055905) := rfl
  have hInt2 : (1956331055905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1956331055905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3827231200298372235369025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-242692199647 : Int) * (-242692199647 : Int) * (3827231200298372235369025 : Int) = (58899503769499306924609 : Int) * 1956331055905 * 1956331055905 := rfl
  have hBridge6 : (q11EdgeS004G033082F00LogY * q11EdgeS004G033082F00LogY) = N3.frac (58899503769499306924609) (3827231200298372235369025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082F00LogY ^ 2) = (q11EdgeS004G033082F00LogY * q11EdgeS004G033082F00LogY) := pow_two q11EdgeS004G033082F00LogY
  have hBridge8 : (q11EdgeS004G033082F00LogY ^ 2) = N3.frac (58899503769499306924609) (3827231200298372235369025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082F00LogH3 = N3.frac (1467698219365656450806760953869505281056775033582703) (10150855171752362106449148338753382435252305109283125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082F00LogH4 = N3.frac (42629638737207588351380756) (378895888829538851301533475) := rfl
  have hInt19 : (3827231200298372235369025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (378895888829538851301533475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1450122167393194586635592619821911776464615015611875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (58899503769499306924609 : Int) * (42629638737207588351380756 : Int) * (1450122167393194586635592619821911776464615015611875 : Int) = (2510864567494552024452619149656214941737145424404 : Int) * 3827231200298372235369025 * 378895888829538851301533475 := rfl
  have hBridge23 : ((q11EdgeS004G033082F00LogY ^ 2) * q11EdgeS004G033082F00LogH4) = N3.frac (2510864567494552024452619149656214941737145424404) (1450122167393194586635592619821911776464615015611875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1450122167393194586635592619821911776464615015611875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10150855171752362106449148338753382435252305109283125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1450122167393194586635592619821911776464615015611875 + (2510864567494552024452619149656214941737145424404 : Int) * 7) * (10150855171752362106449148338753382435252305109283125 : Int) = (1467698219365656450806760953869505281056775033582703 : Int) * 7 * 1450122167393194586635592619821911776464615015611875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G033082F00LogY ^ 2) * q11EdgeS004G033082F00LogH4)) = N3.frac (1467698219365656450806760953869505281056775033582703) (10150855171752362106449148338753382435252305109283125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10150855171752362106449148338753382435252305109283125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10150855171752362106449148338753382435252305109283125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1467698219365656450806760953869505281056775033582703 : Int) * 10150855171752362106449148338753382435252305109283125 = (1467698219365656450806760953869505281056775033582703 : Int) * 10150855171752362106449148338753382435252305109283125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G033082F00LogY ^ 2) * q11EdgeS004G033082F00LogH4)) = q11EdgeS004G033082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082F00LogY ^ 2) 3 2 q11EdgeS004G033082F00LogH4 q11EdgeS004G033082F00LogH3 q11EdgeS004G033082F00LogH4_exact hBridge32
theorem q11EdgeS004G033082F00LogH2_exact : hsum (q11EdgeS004G033082F00LogY ^ 2) 2 4 = q11EdgeS004G033082F00LogH2 := by
  have hBridge1 : q11EdgeS004G033082F00LogY = N3.frac (-242692199647) (1956331055905) := rfl
  have hInt2 : (1956331055905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1956331055905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3827231200298372235369025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-242692199647 : Int) * (-242692199647 : Int) * (3827231200298372235369025 : Int) = (58899503769499306924609 : Int) * 1956331055905 * 1956331055905 := rfl
  have hBridge6 : (q11EdgeS004G033082F00LogY * q11EdgeS004G033082F00LogY) = N3.frac (58899503769499306924609) (3827231200298372235369025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082F00LogY ^ 2) = (q11EdgeS004G033082F00LogY * q11EdgeS004G033082F00LogY) := pow_two q11EdgeS004G033082F00LogY
  have hBridge8 : (q11EdgeS004G033082F00LogY ^ 2) = N3.frac (58899503769499306924609) (3827231200298372235369025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082F00LogH2 = N3.frac (7856380621412161357998193993960719745693066687972127389654790788527503478752) (38849669623040732276002882213491570091742382782892225651027707146987580203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082F00LogH3 = N3.frac (1467698219365656450806760953869505281056775033582703) (10150855171752362106449148338753382435252305109283125) := rfl
  have hInt19 : (3827231200298372235369025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10150855171752362106449148338753382435252305109283125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38849669623040732276002882213491570091742382782892225651027707146987580203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (58899503769499306924609 : Int) * (1467698219365656450806760953869505281056775033582703 : Int) * (38849669623040732276002882213491570091742382782892225651027707146987580203125 : Int) = (86446696804014902797617551262405727344590131393682259449249359129987438127 : Int) * 3827231200298372235369025 * 10150855171752362106449148338753382435252305109283125 := rfl
  have hBridge23 : ((q11EdgeS004G033082F00LogY ^ 2) * q11EdgeS004G033082F00LogH3) = N3.frac (86446696804014902797617551262405727344590131393682259449249359129987438127) (38849669623040732276002882213491570091742382782892225651027707146987580203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38849669623040732276002882213491570091742382782892225651027707146987580203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (38849669623040732276002882213491570091742382782892225651027707146987580203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 38849669623040732276002882213491570091742382782892225651027707146987580203125 + (86446696804014902797617551262405727344590131393682259449249359129987438127 : Int) * 5) * (38849669623040732276002882213491570091742382782892225651027707146987580203125 : Int) = (7856380621412161357998193993960719745693066687972127389654790788527503478752 : Int) * 5 * 38849669623040732276002882213491570091742382782892225651027707146987580203125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G033082F00LogY ^ 2) * q11EdgeS004G033082F00LogH3)) = N3.frac (7856380621412161357998193993960719745693066687972127389654790788527503478752) (38849669623040732276002882213491570091742382782892225651027707146987580203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (38849669623040732276002882213491570091742382782892225651027707146987580203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (38849669623040732276002882213491570091742382782892225651027707146987580203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7856380621412161357998193993960719745693066687972127389654790788527503478752 : Int) * 38849669623040732276002882213491570091742382782892225651027707146987580203125 = (7856380621412161357998193993960719745693066687972127389654790788527503478752 : Int) * 38849669623040732276002882213491570091742382782892225651027707146987580203125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G033082F00LogY ^ 2) * q11EdgeS004G033082F00LogH3)) = q11EdgeS004G033082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082F00LogY ^ 2) 2 3 q11EdgeS004G033082F00LogH3 q11EdgeS004G033082F00LogH2 q11EdgeS004G033082F00LogH3_exact hBridge32
theorem q11EdgeS004G033082F00LogH1_exact : hsum (q11EdgeS004G033082F00LogY ^ 2) 1 5 = q11EdgeS004G033082F00LogH1 := by
  have hBridge1 : q11EdgeS004G033082F00LogY = N3.frac (-242692199647) (1956331055905) := rfl
  have hInt2 : (1956331055905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1956331055905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3827231200298372235369025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-242692199647 : Int) * (-242692199647 : Int) * (3827231200298372235369025 : Int) = (58899503769499306924609 : Int) * 1956331055905 * 1956331055905 := rfl
  have hBridge6 : (q11EdgeS004G033082F00LogY * q11EdgeS004G033082F00LogY) = N3.frac (58899503769499306924609) (3827231200298372235369025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082F00LogY ^ 2) = (q11EdgeS004G033082F00LogY * q11EdgeS004G033082F00LogY) := pow_two q11EdgeS004G033082F00LogY
  have hBridge8 : (q11EdgeS004G033082F00LogY ^ 2) = N3.frac (58899503769499306924609) (3827231200298372235369025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082F00LogH1 = N3.frac (50024959487553950974034489907821516674119268964532089042293765388492796403412695322712960216375142343) (148686667702585392206340012215270221052736500279794008697315858795492123565144994952365252018833203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082F00LogH2 = N3.frac (7856380621412161357998193993960719745693066687972127389654790788527503478752) (38849669623040732276002882213491570091742382782892225651027707146987580203125) := rfl
  have hInt19 : (3827231200298372235369025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (38849669623040732276002882213491570091742382782892225651027707146987580203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (148686667702585392206340012215270221052736500279794008697315858795492123565144994952365252018833203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (58899503769499306924609 : Int) * (7856380621412161357998193993960719745693066687972127389654790788527503478752 : Int) * (148686667702585392206340012215270221052736500279794008697315858795492123565144994952365252018833203125 : Int) = (462736920025486905254485836064776323207102204600752809855145789995421881697697005257876210097407968 : Int) * 3827231200298372235369025 * 38849669623040732276002882213491570091742382782892225651027707146987580203125 := rfl
  have hBridge23 : ((q11EdgeS004G033082F00LogY ^ 2) * q11EdgeS004G033082F00LogH2) = N3.frac (462736920025486905254485836064776323207102204600752809855145789995421881697697005257876210097407968) (148686667702585392206340012215270221052736500279794008697315858795492123565144994952365252018833203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (148686667702585392206340012215270221052736500279794008697315858795492123565144994952365252018833203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (148686667702585392206340012215270221052736500279794008697315858795492123565144994952365252018833203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 148686667702585392206340012215270221052736500279794008697315858795492123565144994952365252018833203125 + (462736920025486905254485836064776323207102204600752809855145789995421881697697005257876210097407968 : Int) * 3) * (148686667702585392206340012215270221052736500279794008697315858795492123565144994952365252018833203125 : Int) = (50024959487553950974034489907821516674119268964532089042293765388492796403412695322712960216375142343 : Int) * 3 * 148686667702585392206340012215270221052736500279794008697315858795492123565144994952365252018833203125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G033082F00LogY ^ 2) * q11EdgeS004G033082F00LogH2)) = N3.frac (50024959487553950974034489907821516674119268964532089042293765388492796403412695322712960216375142343) (148686667702585392206340012215270221052736500279794008697315858795492123565144994952365252018833203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (148686667702585392206340012215270221052736500279794008697315858795492123565144994952365252018833203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (148686667702585392206340012215270221052736500279794008697315858795492123565144994952365252018833203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50024959487553950974034489907821516674119268964532089042293765388492796403412695322712960216375142343 : Int) * 148686667702585392206340012215270221052736500279794008697315858795492123565144994952365252018833203125 = (50024959487553950974034489907821516674119268964532089042293765388492796403412695322712960216375142343 : Int) * 148686667702585392206340012215270221052736500279794008697315858795492123565144994952365252018833203125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G033082F00LogY ^ 2) * q11EdgeS004G033082F00LogH2)) = q11EdgeS004G033082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082F00LogY ^ 2) 1 4 q11EdgeS004G033082F00LogH2 q11EdgeS004G033082F00LogH1 q11EdgeS004G033082F00LogH2_exact hBridge32
theorem q11EdgeS004G033082F00LogH0_exact : hsum (q11EdgeS004G033082F00LogY ^ 2) 0 6 = q11EdgeS004G033082F00LogH0 := by
  have hBridge1 : q11EdgeS004G033082F00LogY = N3.frac (-242692199647) (1956331055905) := rfl
  have hInt2 : (1956331055905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1956331055905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3827231200298372235369025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-242692199647 : Int) * (-242692199647 : Int) * (3827231200298372235369025 : Int) = (58899503769499306924609 : Int) * 1956331055905 * 1956331055905 := rfl
  have hBridge6 : (q11EdgeS004G033082F00LogY * q11EdgeS004G033082F00LogY) = N3.frac (58899503769499306924609) (3827231200298372235369025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082F00LogY ^ 2) = (q11EdgeS004G033082F00LogY * q11EdgeS004G033082F00LogY) := pow_two q11EdgeS004G033082F00LogY
  have hBridge8 : (q11EdgeS004G033082F00LogY ^ 2) = N3.frac (58899503769499306924609) (3827231200298372235369025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082F00LogH0 = N3.frac (572004698989637341180994554897901669622567633878342910450103334819463565071179953429482286504553339218333156865157275102822012) (569058253699731107128333148858567131417472079241825495437984961767280430012060534830569767463969993139431612034865157158203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082F00LogH1 = N3.frac (50024959487553950974034489907821516674119268964532089042293765388492796403412695322712960216375142343) (148686667702585392206340012215270221052736500279794008697315858795492123565144994952365252018833203125) := rfl
  have hInt19 : (3827231200298372235369025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (148686667702585392206340012215270221052736500279794008697315858795492123565144994952365252018833203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (569058253699731107128333148858567131417472079241825495437984961767280430012060534830569767463969993139431612034865157158203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (58899503769499306924609 : Int) * (50024959487553950974034489907821516674119268964532089042293765388492796403412695322712960216375142343 : Int) * (569058253699731107128333148858567131417472079241825495437984961767280430012060534830569767463969993139431612034865157158203125 : Int) = (2946445289906234052661406039334538205095554636517415012118373052183135059119418598912519040583346078901544830292117944618887 : Int) * 3827231200298372235369025 * 148686667702585392206340012215270221052736500279794008697315858795492123565144994952365252018833203125 := rfl
  have hBridge23 : ((q11EdgeS004G033082F00LogY ^ 2) * q11EdgeS004G033082F00LogH1) = N3.frac (2946445289906234052661406039334538205095554636517415012118373052183135059119418598912519040583346078901544830292117944618887) (569058253699731107128333148858567131417472079241825495437984961767280430012060534830569767463969993139431612034865157158203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (569058253699731107128333148858567131417472079241825495437984961767280430012060534830569767463969993139431612034865157158203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (569058253699731107128333148858567131417472079241825495437984961767280430012060534830569767463969993139431612034865157158203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 569058253699731107128333148858567131417472079241825495437984961767280430012060534830569767463969993139431612034865157158203125 + (2946445289906234052661406039334538205095554636517415012118373052183135059119418598912519040583346078901544830292117944618887 : Int) * 1) * (569058253699731107128333148858567131417472079241825495437984961767280430012060534830569767463969993139431612034865157158203125 : Int) = (572004698989637341180994554897901669622567633878342910450103334819463565071179953429482286504553339218333156865157275102822012 : Int) * 1 * 569058253699731107128333148858567131417472079241825495437984961767280430012060534830569767463969993139431612034865157158203125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G033082F00LogY ^ 2) * q11EdgeS004G033082F00LogH1)) = N3.frac (572004698989637341180994554897901669622567633878342910450103334819463565071179953429482286504553339218333156865157275102822012) (569058253699731107128333148858567131417472079241825495437984961767280430012060534830569767463969993139431612034865157158203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (569058253699731107128333148858567131417472079241825495437984961767280430012060534830569767463969993139431612034865157158203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (569058253699731107128333148858567131417472079241825495437984961767280430012060534830569767463969993139431612034865157158203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (572004698989637341180994554897901669622567633878342910450103334819463565071179953429482286504553339218333156865157275102822012 : Int) * 569058253699731107128333148858567131417472079241825495437984961767280430012060534830569767463969993139431612034865157158203125 = (572004698989637341180994554897901669622567633878342910450103334819463565071179953429482286504553339218333156865157275102822012 : Int) * 569058253699731107128333148858567131417472079241825495437984961767280430012060534830569767463969993139431612034865157158203125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G033082F00LogY ^ 2) * q11EdgeS004G033082F00LogH1)) = q11EdgeS004G033082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082F00LogY ^ 2) 0 5 q11EdgeS004G033082F00LogH1 q11EdgeS004G033082F00LogH0 q11EdgeS004G033082F00LogH1_exact hBridge32
theorem q11EdgeS004G033082F00LogP0_exact : (q11EdgeS004G033082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G033082F00LogP0 := by
  have hBridge1 : q11EdgeS004G033082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G033082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G033082F00LogP1_exact : (q11EdgeS004G033082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G033082F00LogP1 := by
  have hBridge1 : q11EdgeS004G033082F00LogP1 = N3.frac (58899503769499306924609) (3827231200298372235369025) := rfl
  have hBridge2 : q11EdgeS004G033082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G033082F00LogY = N3.frac (-242692199647) (1956331055905) := rfl
  have hInt4 : (1956331055905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1956331055905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3827231200298372235369025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-242692199647 : Int) * (-242692199647 : Int) * (3827231200298372235369025 : Int) = (58899503769499306924609 : Int) * 1956331055905 * 1956331055905 := rfl
  have hBridge8 : (q11EdgeS004G033082F00LogY * q11EdgeS004G033082F00LogY) = N3.frac (58899503769499306924609) (3827231200298372235369025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082F00LogY ^ 2) = (q11EdgeS004G033082F00LogY * q11EdgeS004G033082F00LogY) := pow_two q11EdgeS004G033082F00LogY
  have hBridge10 : (q11EdgeS004G033082F00LogY ^ 2) = N3.frac (58899503769499306924609) (3827231200298372235369025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3827231200298372235369025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3827231200298372235369025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (58899503769499306924609 : Int) * (3827231200298372235369025 : Int) = (58899503769499306924609 : Int) * 1 * 3827231200298372235369025 := rfl
  have hBridge15 : (q11EdgeS004G033082F00LogP0 * (q11EdgeS004G033082F00LogY ^ 2)) = N3.frac (58899503769499306924609) (3827231200298372235369025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3827231200298372235369025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3827231200298372235369025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (58899503769499306924609 : Int) * 3827231200298372235369025 = (58899503769499306924609 : Int) * 3827231200298372235369025 := rfl
  have hBridge19 : (q11EdgeS004G033082F00LogP0 * (q11EdgeS004G033082F00LogY ^ 2)) = q11EdgeS004G033082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082F00LogY ^ 2) 0 q11EdgeS004G033082F00LogP0 q11EdgeS004G033082F00LogP1 q11EdgeS004G033082F00LogP0_exact hBridge19
theorem q11EdgeS004G033082F00LogP2_exact : (q11EdgeS004G033082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G033082F00LogP2 := by
  have hBridge1 : q11EdgeS004G033082F00LogP2 = N3.frac (3469151544293263065537040496107604497609802881) (14647698660537319056925177977999108853177929450625) := rfl
  have hBridge2 : q11EdgeS004G033082F00LogP1 = N3.frac (58899503769499306924609) (3827231200298372235369025) := rfl
  have hBridge3 : q11EdgeS004G033082F00LogY = N3.frac (-242692199647) (1956331055905) := rfl
  have hInt4 : (1956331055905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1956331055905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3827231200298372235369025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-242692199647 : Int) * (-242692199647 : Int) * (3827231200298372235369025 : Int) = (58899503769499306924609 : Int) * 1956331055905 * 1956331055905 := rfl
  have hBridge8 : (q11EdgeS004G033082F00LogY * q11EdgeS004G033082F00LogY) = N3.frac (58899503769499306924609) (3827231200298372235369025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082F00LogY ^ 2) = (q11EdgeS004G033082F00LogY * q11EdgeS004G033082F00LogY) := pow_two q11EdgeS004G033082F00LogY
  have hBridge10 : (q11EdgeS004G033082F00LogY ^ 2) = N3.frac (58899503769499306924609) (3827231200298372235369025) := hBridge9.trans hBridge8
  have hInt11 : (3827231200298372235369025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3827231200298372235369025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14647698660537319056925177977999108853177929450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (58899503769499306924609 : Int) * (58899503769499306924609 : Int) * (14647698660537319056925177977999108853177929450625 : Int) = (3469151544293263065537040496107604497609802881 : Int) * 3827231200298372235369025 * 3827231200298372235369025 := rfl
  have hBridge15 : (q11EdgeS004G033082F00LogP1 * (q11EdgeS004G033082F00LogY ^ 2)) = N3.frac (3469151544293263065537040496107604497609802881) (14647698660537319056925177977999108853177929450625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14647698660537319056925177977999108853177929450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14647698660537319056925177977999108853177929450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3469151544293263065537040496107604497609802881 : Int) * 14647698660537319056925177977999108853177929450625 = (3469151544293263065537040496107604497609802881 : Int) * 14647698660537319056925177977999108853177929450625 := rfl
  have hBridge19 : (q11EdgeS004G033082F00LogP1 * (q11EdgeS004G033082F00LogY ^ 2)) = q11EdgeS004G033082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082F00LogY ^ 2) 1 q11EdgeS004G033082F00LogP1 q11EdgeS004G033082F00LogP2 q11EdgeS004G033082F00LogP1_exact hBridge19
theorem q11EdgeS004G033082F00LogP3_exact : (q11EdgeS004G033082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G033082F00LogP3 := by
  have hBridge1 : q11EdgeS004G033082F00LogP3 = N3.frac (204331304460065389758491042935246188241616915917646205656802817998529) (56060129326177102851375010409078744721128979484692966307399288812391890625) := rfl
  have hBridge2 : q11EdgeS004G033082F00LogP2 = N3.frac (3469151544293263065537040496107604497609802881) (14647698660537319056925177977999108853177929450625) := rfl
  have hBridge3 : q11EdgeS004G033082F00LogY = N3.frac (-242692199647) (1956331055905) := rfl
  have hInt4 : (1956331055905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1956331055905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3827231200298372235369025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-242692199647 : Int) * (-242692199647 : Int) * (3827231200298372235369025 : Int) = (58899503769499306924609 : Int) * 1956331055905 * 1956331055905 := rfl
  have hBridge8 : (q11EdgeS004G033082F00LogY * q11EdgeS004G033082F00LogY) = N3.frac (58899503769499306924609) (3827231200298372235369025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082F00LogY ^ 2) = (q11EdgeS004G033082F00LogY * q11EdgeS004G033082F00LogY) := pow_two q11EdgeS004G033082F00LogY
  have hBridge10 : (q11EdgeS004G033082F00LogY ^ 2) = N3.frac (58899503769499306924609) (3827231200298372235369025) := hBridge9.trans hBridge8
  have hInt11 : (14647698660537319056925177977999108853177929450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3827231200298372235369025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (56060129326177102851375010409078744721128979484692966307399288812391890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3469151544293263065537040496107604497609802881 : Int) * (58899503769499306924609 : Int) * (56060129326177102851375010409078744721128979484692966307399288812391890625 : Int) = (204331304460065389758491042935246188241616915917646205656802817998529 : Int) * 14647698660537319056925177977999108853177929450625 * 3827231200298372235369025 := rfl
  have hBridge15 : (q11EdgeS004G033082F00LogP2 * (q11EdgeS004G033082F00LogY ^ 2)) = N3.frac (204331304460065389758491042935246188241616915917646205656802817998529) (56060129326177102851375010409078744721128979484692966307399288812391890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (56060129326177102851375010409078744721128979484692966307399288812391890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (56060129326177102851375010409078744721128979484692966307399288812391890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (204331304460065389758491042935246188241616915917646205656802817998529 : Int) * 56060129326177102851375010409078744721128979484692966307399288812391890625 = (204331304460065389758491042935246188241616915917646205656802817998529 : Int) * 56060129326177102851375010409078744721128979484692966307399288812391890625 := rfl
  have hBridge19 : (q11EdgeS004G033082F00LogP2 * (q11EdgeS004G033082F00LogY ^ 2)) = q11EdgeS004G033082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082F00LogY ^ 2) 2 q11EdgeS004G033082F00LogP2 q11EdgeS004G033082F00LogP3 q11EdgeS004G033082F00LogP2_exact hBridge19
theorem q11EdgeS004G033082F00LogP4_exact : (q11EdgeS004G033082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G033082F00LogP4 := by
  have hBridge1 : q11EdgeS004G033082F00LogP4 = N3.frac (12035012437272331969297997678132626775172469772326770423403757965254796025930171267675900161) (214555076049906770860519498146133075112173882077624832175058959300854435158939386655649714312890625) := rfl
  have hBridge2 : q11EdgeS004G033082F00LogP3 = N3.frac (204331304460065389758491042935246188241616915917646205656802817998529) (56060129326177102851375010409078744721128979484692966307399288812391890625) := rfl
  have hBridge3 : q11EdgeS004G033082F00LogY = N3.frac (-242692199647) (1956331055905) := rfl
  have hInt4 : (1956331055905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1956331055905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3827231200298372235369025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-242692199647 : Int) * (-242692199647 : Int) * (3827231200298372235369025 : Int) = (58899503769499306924609 : Int) * 1956331055905 * 1956331055905 := rfl
  have hBridge8 : (q11EdgeS004G033082F00LogY * q11EdgeS004G033082F00LogY) = N3.frac (58899503769499306924609) (3827231200298372235369025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082F00LogY ^ 2) = (q11EdgeS004G033082F00LogY * q11EdgeS004G033082F00LogY) := pow_two q11EdgeS004G033082F00LogY
  have hBridge10 : (q11EdgeS004G033082F00LogY ^ 2) = N3.frac (58899503769499306924609) (3827231200298372235369025) := hBridge9.trans hBridge8
  have hInt11 : (56060129326177102851375010409078744721128979484692966307399288812391890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3827231200298372235369025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (214555076049906770860519498146133075112173882077624832175058959300854435158939386655649714312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (204331304460065389758491042935246188241616915917646205656802817998529 : Int) * (58899503769499306924609 : Int) * (214555076049906770860519498146133075112173882077624832175058959300854435158939386655649714312890625 : Int) = (12035012437272331969297997678132626775172469772326770423403757965254796025930171267675900161 : Int) * 56060129326177102851375010409078744721128979484692966307399288812391890625 * 3827231200298372235369025 := rfl
  have hBridge15 : (q11EdgeS004G033082F00LogP3 * (q11EdgeS004G033082F00LogY ^ 2)) = N3.frac (12035012437272331969297997678132626775172469772326770423403757965254796025930171267675900161) (214555076049906770860519498146133075112173882077624832175058959300854435158939386655649714312890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (214555076049906770860519498146133075112173882077624832175058959300854435158939386655649714312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (214555076049906770860519498146133075112173882077624832175058959300854435158939386655649714312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12035012437272331969297997678132626775172469772326770423403757965254796025930171267675900161 : Int) * 214555076049906770860519498146133075112173882077624832175058959300854435158939386655649714312890625 = (12035012437272331969297997678132626775172469772326770423403757965254796025930171267675900161 : Int) * 214555076049906770860519498146133075112173882077624832175058959300854435158939386655649714312890625 := rfl
  have hBridge19 : (q11EdgeS004G033082F00LogP3 * (q11EdgeS004G033082F00LogY ^ 2)) = q11EdgeS004G033082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082F00LogY ^ 2) 3 q11EdgeS004G033082F00LogP3 q11EdgeS004G033082F00LogP4 q11EdgeS004G033082F00LogP3_exact hBridge19
theorem q11EdgeS004G033082F00LogP5_exact : (q11EdgeS004G033082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G033082F00LogP5 := by
  have hBridge1 : q11EdgeS004G033082F00LogP5 = N3.frac (708856260415092757952772120127521795455471223505333361610450862237599540762125103992086978237535115449334637962049) (821151881240593228179412913215825586460998671344625534542546842377028037535440887201399375849884549984749800916111337890625) := rfl
  have hBridge2 : q11EdgeS004G033082F00LogP4 = N3.frac (12035012437272331969297997678132626775172469772326770423403757965254796025930171267675900161) (214555076049906770860519498146133075112173882077624832175058959300854435158939386655649714312890625) := rfl
  have hBridge3 : q11EdgeS004G033082F00LogY = N3.frac (-242692199647) (1956331055905) := rfl
  have hInt4 : (1956331055905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1956331055905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3827231200298372235369025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-242692199647 : Int) * (-242692199647 : Int) * (3827231200298372235369025 : Int) = (58899503769499306924609 : Int) * 1956331055905 * 1956331055905 := rfl
  have hBridge8 : (q11EdgeS004G033082F00LogY * q11EdgeS004G033082F00LogY) = N3.frac (58899503769499306924609) (3827231200298372235369025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082F00LogY ^ 2) = (q11EdgeS004G033082F00LogY * q11EdgeS004G033082F00LogY) := pow_two q11EdgeS004G033082F00LogY
  have hBridge10 : (q11EdgeS004G033082F00LogY ^ 2) = N3.frac (58899503769499306924609) (3827231200298372235369025) := hBridge9.trans hBridge8
  have hInt11 : (214555076049906770860519498146133075112173882077624832175058959300854435158939386655649714312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3827231200298372235369025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (821151881240593228179412913215825586460998671344625534542546842377028037535440887201399375849884549984749800916111337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12035012437272331969297997678132626775172469772326770423403757965254796025930171267675900161 : Int) * (58899503769499306924609 : Int) * (821151881240593228179412913215825586460998671344625534542546842377028037535440887201399375849884549984749800916111337890625 : Int) = (708856260415092757952772120127521795455471223505333361610450862237599540762125103992086978237535115449334637962049 : Int) * 214555076049906770860519498146133075112173882077624832175058959300854435158939386655649714312890625 * 3827231200298372235369025 := rfl
  have hBridge15 : (q11EdgeS004G033082F00LogP4 * (q11EdgeS004G033082F00LogY ^ 2)) = N3.frac (708856260415092757952772120127521795455471223505333361610450862237599540762125103992086978237535115449334637962049) (821151881240593228179412913215825586460998671344625534542546842377028037535440887201399375849884549984749800916111337890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (821151881240593228179412913215825586460998671344625534542546842377028037535440887201399375849884549984749800916111337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (821151881240593228179412913215825586460998671344625534542546842377028037535440887201399375849884549984749800916111337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (708856260415092757952772120127521795455471223505333361610450862237599540762125103992086978237535115449334637962049 : Int) * 821151881240593228179412913215825586460998671344625534542546842377028037535440887201399375849884549984749800916111337890625 = (708856260415092757952772120127521795455471223505333361610450862237599540762125103992086978237535115449334637962049 : Int) * 821151881240593228179412913215825586460998671344625534542546842377028037535440887201399375849884549984749800916111337890625 := rfl
  have hBridge19 : (q11EdgeS004G033082F00LogP4 * (q11EdgeS004G033082F00LogY ^ 2)) = q11EdgeS004G033082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082F00LogY ^ 2) 4 q11EdgeS004G033082F00LogP4 q11EdgeS004G033082F00LogP5 q11EdgeS004G033082F00LogP4_exact hBridge19
theorem q11EdgeS004G033082F00LogP6_exact : (q11EdgeS004G033082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G033082F00LogP6 := by
  have hBridge1 : q11EdgeS004G033082F00LogP6 = N3.frac (41751281982351938240901602604189957426226244017112913012787536943647835848129224853975891342579123767453355206771606595698810109446163841) (3142738100067702031780204246335066346194806466030720749062809413279323710367200385978172535689385166399025444603852555122009670178333953261962890625) := rfl
  have hBridge2 : q11EdgeS004G033082F00LogP5 = N3.frac (708856260415092757952772120127521795455471223505333361610450862237599540762125103992086978237535115449334637962049) (821151881240593228179412913215825586460998671344625534542546842377028037535440887201399375849884549984749800916111337890625) := rfl
  have hBridge3 : q11EdgeS004G033082F00LogY = N3.frac (-242692199647) (1956331055905) := rfl
  have hInt4 : (1956331055905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1956331055905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3827231200298372235369025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-242692199647 : Int) * (-242692199647 : Int) * (3827231200298372235369025 : Int) = (58899503769499306924609 : Int) * 1956331055905 * 1956331055905 := rfl
  have hBridge8 : (q11EdgeS004G033082F00LogY * q11EdgeS004G033082F00LogY) = N3.frac (58899503769499306924609) (3827231200298372235369025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082F00LogY ^ 2) = (q11EdgeS004G033082F00LogY * q11EdgeS004G033082F00LogY) := pow_two q11EdgeS004G033082F00LogY
  have hBridge10 : (q11EdgeS004G033082F00LogY ^ 2) = N3.frac (58899503769499306924609) (3827231200298372235369025) := hBridge9.trans hBridge8
  have hInt11 : (821151881240593228179412913215825586460998671344625534542546842377028037535440887201399375849884549984749800916111337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3827231200298372235369025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3142738100067702031780204246335066346194806466030720749062809413279323710367200385978172535689385166399025444603852555122009670178333953261962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (708856260415092757952772120127521795455471223505333361610450862237599540762125103992086978237535115449334637962049 : Int) * (58899503769499306924609 : Int) * (3142738100067702031780204246335066346194806466030720749062809413279323710367200385978172535689385166399025444603852555122009670178333953261962890625 : Int) = (41751281982351938240901602604189957426226244017112913012787536943647835848129224853975891342579123767453355206771606595698810109446163841 : Int) * 821151881240593228179412913215825586460998671344625534542546842377028037535440887201399375849884549984749800916111337890625 * 3827231200298372235369025 := rfl
  have hBridge15 : (q11EdgeS004G033082F00LogP5 * (q11EdgeS004G033082F00LogY ^ 2)) = N3.frac (41751281982351938240901602604189957426226244017112913012787536943647835848129224853975891342579123767453355206771606595698810109446163841) (3142738100067702031780204246335066346194806466030720749062809413279323710367200385978172535689385166399025444603852555122009670178333953261962890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3142738100067702031780204246335066346194806466030720749062809413279323710367200385978172535689385166399025444603852555122009670178333953261962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3142738100067702031780204246335066346194806466030720749062809413279323710367200385978172535689385166399025444603852555122009670178333953261962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41751281982351938240901602604189957426226244017112913012787536943647835848129224853975891342579123767453355206771606595698810109446163841 : Int) * 3142738100067702031780204246335066346194806466030720749062809413279323710367200385978172535689385166399025444603852555122009670178333953261962890625 = (41751281982351938240901602604189957426226244017112913012787536943647835848129224853975891342579123767453355206771606595698810109446163841 : Int) * 3142738100067702031780204246335066346194806466030720749062809413279323710367200385978172535689385166399025444603852555122009670178333953261962890625 := rfl
  have hBridge19 : (q11EdgeS004G033082F00LogP5 * (q11EdgeS004G033082F00LogY ^ 2)) = q11EdgeS004G033082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082F00LogY ^ 2) 5 q11EdgeS004G033082F00LogP5 q11EdgeS004G033082F00LogP6 q11EdgeS004G033082F00LogP5_exact hBridge19
def q11EdgeS004G033082F00LogPositive : QI := ⟨((503039585265 : Rat) / 274877906944), ((2012158341069 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G033082F00LogPositive_exact : logPos q11EdgeS004G033082F00LogArgument q11EdgeS004G033082F00LogK = q11EdgeS004G033082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G033082F00LogArgument q11EdgeS004G033082F00LogK q11EdgeS004G033082F00LogDown q11EdgeS004G033082F00LogUp q11EdgeS004G033082F00LogY q11EdgeS004G033082F00LogH0 q11EdgeS004G033082F00LogP6 q11EdgeS004G033082F00LogPositive
    q11EdgeS004G033082F00LogDown_exact q11EdgeS004G033082F00LogUp_exact q11EdgeS004G033082F00LogY_exact q11EdgeS004G033082F00LogH0_exact q11EdgeS004G033082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082F00LogDown = N3.frac (856819428129) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G033082F00LogUp = N3.frac (428409714065) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G033082F00LogY = N3.frac (-242692199647) (1956331055905) := rfl
  have hBridge7 : q11EdgeS004G033082F00LogH0 = N3.frac (572004698989637341180994554897901669622567633878342910450103334819463565071179953429482286504553339218333156865157275102822012) (569058253699731107128333148858567131417472079241825495437984961767280430012060534830569767463969993139431612034865157158203125) := rfl
  have hBridge8 : q11EdgeS004G033082F00LogP6 = N3.frac (41751281982351938240901602604189957426226244017112913012787536943647835848129224853975891342579123767453355206771606595698810109446163841) (3142738100067702031780204246335066346194806466030720749062809413279323710367200385978172535689385166399025444603852555122009670178333953261962890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (856819428129 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 856819428128 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G033082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1956331055905 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1956331055904 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-242692199647 : Int) * 1 < (0 : Int) * 1956331055905 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 242692199646 rfl
  have hBridge16 : q11EdgeS004G033082F00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G033082F00LogY) = N3.frac (242692199647) (1956331055905) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-242692199647) (1956331055905))
  have hInt18 : (1956331055905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (569058253699731107128333148858567131417472079241825495437984961767280430012060534830569767463969993139431612034865157158203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1113266334331850329622946661449094181711270052149016303329942880699694778525736837989867583455558730721699851463704058577601288663720703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-242692199647 : Int) * (572004698989637341180994554897901669622567633878342910450103334819463565071179953429482286504553339218333156865157275102822012 : Int) * (1113266334331850329622946661449094181711270052149016303329942880699694778525736837989867583455558730721699851463704058577601288663720703125 : Int) = (-138821078606215204790024185279301453705414819337963198532483521165785738235697181023572077412213112776136225428478518067308582189410229764 : Int) * 1956331055905 * 569058253699731107128333148858567131417472079241825495437984961767280430012060534830569767463969993139431612034865157158203125 := rfl
  have hBridge22 : (q11EdgeS004G033082F00LogY * q11EdgeS004G033082F00LogH0) = N3.frac (-138821078606215204790024185279301453705414819337963198532483521165785738235697181023572077412213112776136225428478518067308582189410229764) (1113266334331850329622946661449094181711270052149016303329942880699694778525736837989867583455558730721699851463704058577601288663720703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1113266334331850329622946661449094181711270052149016303329942880699694778525736837989867583455558730721699851463704058577601288663720703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1113266334331850329622946661449094181711270052149016303329942880699694778525736837989867583455558730721699851463704058577601288663720703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-138821078606215204790024185279301453705414819337963198532483521165785738235697181023572077412213112776136225428478518067308582189410229764 : Int) * (1113266334331850329622946661449094181711270052149016303329942880699694778525736837989867583455558730721699851463704058577601288663720703125 : Int) = (-277642157212430409580048370558602907410829638675926397064967042331571476471394362047144154824426225552272450856957036134617164378820459528 : Int) * 1 * 1113266334331850329622946661449094181711270052149016303329942880699694778525736837989867583455558730721699851463704058577601288663720703125 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G033082F00LogY * q11EdgeS004G033082F00LogH0)) = N3.frac (-277642157212430409580048370558602907410829638675926397064967042331571476471394362047144154824426225552272450856957036134617164378820459528) (1113266334331850329622946661449094181711270052149016303329942880699694778525736837989867583455558730721699851463704058577601288663720703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1956331055905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3142738100067702031780204246335066346194806466030720749062809413279323710367200385978172535689385166399025444603852555122009670178333953261962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6148236145738321067819480840109245071479516012517001437182238478646512883006967526379401833027486179681649574604816953592773394165600852438688780889332275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (242692199647 : Int) * (41751281982351938240901602604189957426226244017112913012787536943647835848129224853975891342579123767453355206771606595698810109446163841 : Int) * (6148236145738321067819480840109245071479516012517001437182238478646512883006967526379401833027486179681649574604816953592773394165600852438688780889332275390625 : Int) = (10132710462379150526178305720498324266398129886792106369441177179921168766113661409716471443437991577265112482601821714254277634562050315498244364127 : Int) * 1956331055905 * 3142738100067702031780204246335066346194806466030720749062809413279323710367200385978172535689385166399025444603852555122009670178333953261962890625 := rfl
  have hBridge32 : ((-q11EdgeS004G033082F00LogY) * q11EdgeS004G033082F00LogP6) = N3.frac (10132710462379150526178305720498324266398129886792106369441177179921168766113661409716471443437991577265112482601821714254277634562050315498244364127) (6148236145738321067819480840109245071479516012517001437182238478646512883006967526379401833027486179681649574604816953592773394165600852438688780889332275390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1956331055905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1956331055905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3827231200298372235369025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-242692199647 : Int) * (-242692199647 : Int) * (3827231200298372235369025 : Int) = (58899503769499306924609 : Int) * 1956331055905 * 1956331055905 := rfl
  have hBridge37 : (q11EdgeS004G033082F00LogY * q11EdgeS004G033082F00LogY) = N3.frac (58899503769499306924609) (3827231200298372235369025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G033082F00LogY ^ 2) = (q11EdgeS004G033082F00LogY * q11EdgeS004G033082F00LogY) := pow_two q11EdgeS004G033082F00LogY
  have hBridge39 : (q11EdgeS004G033082F00LogY ^ 2) = N3.frac (58899503769499306924609) (3827231200298372235369025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3827231200298372235369025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3827231200298372235369025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3827231200298372235369025 - (58899503769499306924609 : Int) * 1) * (3827231200298372235369025 : Int) = (3768331696528872928444416 : Int) * 1 * 3827231200298372235369025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G033082F00LogY ^ 2)) = N3.frac (3768331696528872928444416) (3827231200298372235369025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6148236145738321067819480840109245071479516012517001437182238478646512883006967526379401833027486179681649574604816953592773394165600852438688780889332275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3827231200298372235369025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6053617336711718623121015313102279117387995792572402790760653447861337319326574949273143522564161526918674171761764126919198880368625140730623636275200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3768331696528872928444416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (10132710462379150526178305720498324266398129886792106369441177179921168766113661409716471443437991577265112482601821714254277634562050315498244364127 : Int) * 3827231200298372235369025 * (6053617336711718623121015313102279117387995792572402790760653447861337319326574949273143522564161526918674171761764126919198880368625140730623636275200000000000 : Int) = (10132710462379150526178305720498324266398129886792106369441177179921168766113661409716471443437991577265112482601821714254277634562050315498244364127 : Int) * 6148236145738321067819480840109245071479516012517001437182238478646512883006967526379401833027486179681649574604816953592773394165600852438688780889332275390625 * (3768331696528872928444416 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G033082F00LogY) * q11EdgeS004G033082F00LogP6) / ((1 : Rat) - (q11EdgeS004G033082F00LogY ^ 2))) = N3.frac (10132710462379150526178305720498324266398129886792106369441177179921168766113661409716471443437991577265112482601821714254277634562050315498244364127) (6053617336711718623121015313102279117387995792572402790760653447861337319326574949273143522564161526918674171761764126919198880368625140730623636275200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6053617336711718623121015313102279117387995792572402790760653447861337319326574949273143522564161526918674171761764126919198880368625140730623636275200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3026808668355859311560507656551139558693997896286201395380326723930668659663287474636571761282080763459337085880882063459599440184312570365311818137600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (10132710462379150526178305720498324266398129886792106369441177179921168766113661409716471443437991577265112482601821714254277634562050315498244364127 : Int) * (3026808668355859311560507656551139558693997896286201395380326723930668659663287474636571761282080763459337085880882063459599440184312570365311818137600000000000 : Int) = (10132710462379150526178305720498324266398129886792106369441177179921168766113661409716471443437991577265112482601821714254277634562050315498244364127 : Int) * 1 * 6053617336711718623121015313102279117387995792572402790760653447861337319326574949273143522564161526918674171761764126919198880368625140730623636275200000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G033082F00LogY) * q11EdgeS004G033082F00LogP6) / ((1 : Rat) - (q11EdgeS004G033082F00LogY ^ 2)))) = N3.frac (10132710462379150526178305720498324266398129886792106369441177179921168766113661409716471443437991577265112482601821714254277634562050315498244364127) (3026808668355859311560507656551139558693997896286201395380326723930668659663287474636571761282080763459337085880882063459599440184312570365311818137600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS004G033082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS004G033082F00LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G033082F00LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G033082F00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((428409714065 : Int) * 1099511627776 - (856819428129 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G033082F00LogUp - q11EdgeS004G033082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (856819428129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (856819428129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (856819428129 : Int) = (1 : Int) * 1099511627776 * (856819428129 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G033082F00LogUp - q11EdgeS004G033082F00LogDown) / q11EdgeS004G033082F00LogDown) = N3.frac (1) (856819428129) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1113266334331850329622946661449094181711270052149016303329942880699694778525736837989867583455558730721699851463704058577601288663720703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3026808668355859311560507656551139558693997896286201395380326723930668659663287474636571761282080763459337085880882063459599440184312570365311818137600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2219659690127630161811038948137502343042265123943214356612239597549157017086410814733485958273525893203513862979313513203706256135162551601228666634240000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-277642157212430409580048370558602907410829638675926397064967042331571476471394362047144154824426225552272450856957036134617164378820459528 : Int) * 3026808668355859311560507656551139558693997896286201395380326723930668659663287474636571761282080763459337085880882063459599440184312570365311818137600000000000 - (10132710462379150526178305720498324266398129886792106369441177179921168766113661409716471443437991577265112482601821714254277634562050315498244364127 : Int) * 1113266334331850329622946661449094181711270052149016303329942880699694778525736837989867583455558730721699851463704058577601288663720703125) * (2219659690127630161811038948137502343042265123943214356612239597549157017086410814733485958273525893203513862979313513203706256135162551601228666634240000000000 : Int) = (-553570233508094113788454408607925184246284333541692678233704252736254094935167671119218737251830735548413586378959767656441798222788316184675502945363649743003 : Int) * 1113266334331850329622946661449094181711270052149016303329942880699694778525736837989867583455558730721699851463704058577601288663720703125 * 3026808668355859311560507656551139558693997896286201395380326723930668659663287474636571761282080763459337085880882063459599440184312570365311818137600000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G033082F00LogY * q11EdgeS004G033082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G033082F00LogY) * q11EdgeS004G033082F00LogP6) / ((1 : Rat) - (q11EdgeS004G033082F00LogY ^ 2))))) = N3.frac (-553570233508094113788454408607925184246284333541692678233704252736254094935167671119218737251830735548413586378959767656441798222788316184675502945363649743003) (2219659690127630161811038948137502343042265123943214356612239597549157017086410814733485958273525893203513862979313513203706256135162551601228666634240000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G033082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2219659690127630161811038948137502343042265123943214356612239597549157017086410814733485958273525893203513862979313513203706256135162551601228666634240000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (108381820807013191494679636139526481593860601755039763506457011599079932474922403063158494056324506504077825340786792636899719537849733964903743488000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-553570233508094113788454408607925184246284333541692678233704252736254094935167671119218737251830735548413586378959767656441798222788316184675502945363649743003 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 2219659690127630161811038948137502343042265123943214356612239597549157017086410814733485958273525893203513862979313513203706256135162551601228666634240000000000) * (108381820807013191494679636139526481593860601755039763506457011599079932474922403063158494056324506504077825340786792636899719537849733964903743488000000000000000000000 : Int) = (198343863990990822383067199425574939571601935394930015714597338525035959101260331491344588468486145553420870919643628635521748662394745698030256351685089657921708120113 : Int) * 2219659690127630161811038948137502343042265123943214356612239597549157017086410814733485958273525893203513862979313513203706256135162551601228666634240000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G033082F00LogY * q11EdgeS004G033082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G033082F00LogY) * q11EdgeS004G033082F00LogP6) / ((1 : Rat) - (q11EdgeS004G033082F00LogY ^ 2))))) + ((q11EdgeS004G033082F00LogK : Rat) * L2.lo)) = N3.frac (198343863990990822383067199425574939571601935394930015714597338525035959101260331491344588468486145553420870919643628635521748662394745698030256351685089657921708120113) (108381820807013191494679636139526481593860601755039763506457011599079932474922403063158494056324506504077825340786792636899719537849733964903743488000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1113266334331850329622946661449094181711270052149016303329942880699694778525736837989867583455558730721699851463704058577601288663720703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3026808668355859311560507656551139558693997896286201395380326723930668659663287474636571761282080763459337085880882063459599440184312570365311818137600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (33294895351914452427165584222062535145633976859148215349183593963237355256296162221002289374102888398052707944689702698055593842027438274018429999513600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-277642157212430409580048370558602907410829638675926397064967042331571476471394362047144154824426225552272450856957036134617164378820459528 : Int) * 3026808668355859311560507656551139558693997896286201395380326723930668659663287474636571761282080763459337085880882063459599440184312570365311818137600000000000 + (10132710462379150526178305720498324266398129886792106369441177179921168766113661409716471443437991577265112482601821714254277634562050315498244364127 : Int) * 1113266334331850329622946661449094181711270052149016303329942880699694778525736837989867583455558730721699851463704058577601288663720703125) * (33294895351914452427165584222062535145633976859148215349183593963237355256296162221002289374102888398052707944689702698055593842027438274018429999513600000000000 : Int) = (-8303553502398492076654474817542955037843301869264631315996137450916105526069249353933780507763698661470567980984564040229386895628230634809767437239493370134251 : Int) * 1113266334331850329622946661449094181711270052149016303329942880699694778525736837989867583455558730721699851463704058577601288663720703125 * 3026808668355859311560507656551139558693997896286201395380326723930668659663287474636571761282080763459337085880882063459599440184312570365311818137600000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G033082F00LogY * q11EdgeS004G033082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G033082F00LogY) * q11EdgeS004G033082F00LogP6) / ((1 : Rat) - (q11EdgeS004G033082F00LogY ^ 2))))) = N3.frac (-8303553502398492076654474817542955037843301869264631315996137450916105526069249353933780507763698661470567980984564040229386895628230634809767437239493370134251) (33294895351914452427165584222062535145633976859148215349183593963237355256296162221002289374102888398052707944689702698055593842027438274018429999513600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (33294895351914452427165584222062535145633976859148215349183593963237355256296162221002289374102888398052707944689702698055593842027438274018429999513600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (856819428129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (4756413621702064632452226317437505020804853837021173621311941994748193608042308888714612767728984056864672563527100385436513406003919753431204285644800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-8303553502398492076654474817542955037843301869264631315996137450916105526069249353933780507763698661470567980984564040229386895628230634809767437239493370134251 : Int) * 856819428129 + (1 : Int) * 33294895351914452427165584222062535145633976859148215349183593963237355256296162221002289374102888398052707944689702698055593842027438274018429999513600000000000) * (4756413621702064632452226317437505020804853837021173621311941994748193608042308888714612767728984056864672563527100385436513406003919753431204285644800000000000 : Int) = (-1186221928908519052767376523189647870548809480957559170927871403089641072132526669701364559067158554802008954621507404101120782524536367112904813908727624304893 : Int) * 33294895351914452427165584222062535145633976859148215349183593963237355256296162221002289374102888398052707944689702698055593842027438274018429999513600000000000 * 856819428129 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G033082F00LogY * q11EdgeS004G033082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G033082F00LogY) * q11EdgeS004G033082F00LogP6) / ((1 : Rat) - (q11EdgeS004G033082F00LogY ^ 2))))) + ((q11EdgeS004G033082F00LogUp - q11EdgeS004G033082F00LogDown) / q11EdgeS004G033082F00LogDown)) = N3.frac (-1186221928908519052767376523189647870548809480957559170927871403089641072132526669701364559067158554802008954621507404101120782524536367112904813908727624304893) (4756413621702064632452226317437505020804853837021173621311941994748193608042308888714612767728984056864672563527100385436513406003919753431204285644800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G033082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (4756413621702064632452226317437505020804853837021173621311941994748193608042308888714612767728984056864672563527100385436513406003919753431204285644800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (46449351774434224926291272631225634968797400752159898645624433542462828203538172741353640309853359930319068003194339701528451230507028842101604352000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1186221928908519052767376523189647870548809480957559170927871403089641072132526669701364559067158554802008954621507404101120782524536367112904813908727624304893 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 4756413621702064632452226317437505020804853837021173621311941994748193608042308888714612767728984056864672563527100385436513406003919753431204285644800000000000) * (46449351774434224926291272631225634968797400752159898645624433542462828203538172741353640309853359930319068003194339701528451230507028842101604352000000000000000000000 : Int) = (85004513139361270889555397344285306171219600924122718205875653313176360492542624155844724872482119908323157823619804782596569208414906751546959234909463216722095458283 : Int) * 4756413621702064632452226317437505020804853837021173621311941994748193608042308888714612767728984056864672563527100385436513406003919753431204285644800000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G033082F00LogY * q11EdgeS004G033082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G033082F00LogY) * q11EdgeS004G033082F00LogP6) / ((1 : Rat) - (q11EdgeS004G033082F00LogY ^ 2))))) + ((q11EdgeS004G033082F00LogUp - q11EdgeS004G033082F00LogDown) / q11EdgeS004G033082F00LogDown)) + ((q11EdgeS004G033082F00LogK : Rat) * L2.hi)) = N3.frac (85004513139361270889555397344285306171219600924122718205875653313176360492542624155844724872482119908323157823619804782596569208414906751546959234909463216722095458283) (46449351774434224926291272631225634968797400752159898645624433542462828203538172741353640309853359930319068003194339701528451230507028842101604352000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (108381820807013191494679636139526481593860601755039763506457011599079932474922403063158494056324506504077825340786792636899719537849733964903743488000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2012158341060 : Int) * 108381820807013191494679636139526481593860601755039763506457011599079932474922403063158494056324506504077825340786792636899719537849733964903743488000000000000000000000 ≤ (198343863990990822383067199425574939571601935394930015714597338525035959101260331491344588468486145553420870919643628635521748662394745698030256351685089657921708120113 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14017106012433389333486075203706981677355964470910468649747569283426491391984317692251567677428987218966387447401079980606946327767758741978033050000308311801555058688 rfl
  have hInt115 : (198343863990990822383067199425574939571601935394930015714597338525035959101260331491344588468486145553420870919643628635521748662394745698030256351685089657921708120113 : Int) * 1099511627776 < ((2012158341060 : Int)+1) * 108381820807013191494679636139526481593860601755039763506457011599079932474922403063158494056324506504077825340786792636899719537849733964903743488000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 94364714794579802161193560935819499916504637284129294856709442315653441082938085370906926378895519285111437893385712656292773210081975222925710437999691688198444941311 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G033082F00LogY * q11EdgeS004G033082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G033082F00LogY) * q11EdgeS004G033082F00LogP6) / ((1 : Rat) - (q11EdgeS004G033082F00LogY ^ 2))))) + ((q11EdgeS004G033082F00LogK : Rat) * L2.lo))) = N3.frac (2012158341060) 1099511627776 := root129_rdn_cert (2012158341060 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (46449351774434224926291272631225634968797400752159898645624433542462828203538172741353640309853359930319068003194339701528451230507028842101604352000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2012158341069 : Int)-1) * 46449351774434224926291272631225634968797400752159898645624433542462828203538172741353640309853359930319068003194339701528451230507028842101604352000000000000000000000 < (85004513139361270889555397344285306171219600924122718205875653313176360492542624155844724872482119908323157823619804782596569208414906751546959234909463216722095458283 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35958730738516735528119485265893734782846682669409648048768701032065483401252622248379478118891200049359158428964914276947491739856426856810337468508240362398032068607 rfl
  have hInt119 : (85004513139361270889555397344285306171219600924122718205875653313176360492542624155844724872482119908323157823619804782596569208414906751546959234909463216722095458283 : Int) * 1099511627776 ≤ (2012158341069 : Int) * 46449351774434224926291272631225634968797400752159898645624433542462828203538172741353640309853359930319068003194339701528451230507028842101604352000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10490621035917489398171787365331900185950718082750250596855732510397344802285550492974162190962159880959909574229425424580959490650601985291266883491759637601967931392 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G033082F00LogY * q11EdgeS004G033082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G033082F00LogY) * q11EdgeS004G033082F00LogP6) / ((1 : Rat) - (q11EdgeS004G033082F00LogY ^ 2))))) + ((q11EdgeS004G033082F00LogUp - q11EdgeS004G033082F00LogDown) / q11EdgeS004G033082F00LogDown)) + ((q11EdgeS004G033082F00LogK : Rat) * L2.hi))) = N3.frac (2012158341069) 1099511627776 := root129_rup_cert (2012158341069 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G033082F00LogPositive.lo = N3.frac (503039585265) (274877906944) := rfl
  have hBridge122 : q11EdgeS004G033082F00LogPositive.hi = N3.frac (2012158341069) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2012158341060 : Int) * 274877906944 = (503039585265 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G033082F00LogY * q11EdgeS004G033082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G033082F00LogY) * q11EdgeS004G033082F00LogP6) / ((1 : Rat) - (q11EdgeS004G033082F00LogY ^ 2))))) + ((q11EdgeS004G033082F00LogK : Rat) * L2.lo))) = q11EdgeS004G033082F00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2012158341069 : Int) * 1099511627776 = (2012158341069 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G033082F00LogY * q11EdgeS004G033082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G033082F00LogY) * q11EdgeS004G033082F00LogP6) / ((1 : Rat) - (q11EdgeS004G033082F00LogY ^ 2))))) + ((q11EdgeS004G033082F00LogUp - q11EdgeS004G033082F00LogDown) / q11EdgeS004G033082F00LogDown)) + ((q11EdgeS004G033082F00LogK : Rat) * L2.hi))) = q11EdgeS004G033082F00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G033082F00LogValue : QI := ⟨((503039585265 : Rat) / 274877906944), ((2012158341069 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G033082F00LogValue_exact : logI q11EdgeS004G033082F00LogArgument = q11EdgeS004G033082F00LogValue := by
  refine q11LogI082_exact q11EdgeS004G033082F00LogArgument q11EdgeS004G033082F00LogK q11EdgeS004G033082F00LogPositive q11EdgeS004G033082F00LogValue q11EdgeS004G033082F00LogK_exact q11EdgeS004G033082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082F00LogArgument = N3.frac (1047691806666706413459049283107226784175561) (168056022940427598817413414601914025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (168056022940427598817413414601914025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 168056022940427598817413414601914024999999 rfl
  have hInt7 : (0 : Int) * 168056022940427598817413414601914025000000 < (1047691806666706413459049283107226784175561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1047691806666706413459049283107226784175560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G033082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G033082F00LogPositive.lo = N3.frac (503039585265) (274877906944) := rfl
  have hBridge10 : q11EdgeS004G033082F00LogPositive.hi = N3.frac (2012158341069) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G033082F00LogValue.lo = N3.frac (503039585265) (274877906944) := rfl
  have hBridge12 : q11EdgeS004G033082F00LogValue.hi = N3.frac (2012158341069) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (503039585265 : Int) * 274877906944 = (503039585265 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS004G033082F00LogPositive.lo = q11EdgeS004G033082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2012158341069 : Int) * 1099511627776 = (2012158341069 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G033082F00LogPositive.hi = q11EdgeS004G033082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G033082F00AtanMagnitude : Rat := ((942336738802831999581 : Rat) / 399616412787500000000)
def q11EdgeS004G033082F00AtanReduced : Rat := ((399616412787500000000 : Rat) / 942336738802831999581)
def q11EdgeS004G033082F00AtanRatio : Rat := ((-143103913227831999581 : Rat) / 2284289890393163999162)
def q11EdgeS004G033082F00AtanDown : Rat := ((-68881107095 : Rat) / 1099511627776)
def q11EdgeS004G033082F00AtanUp : Rat := ((-34440553547 : Rat) / 549755813888)
def q11EdgeS004G033082F00AtanIndex : Nat := 2
theorem q11EdgeS004G033082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G033082F00AtanArgument = q11EdgeS004G033082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS004G033082F00AtanArgument = N3.frac (942336738802831999581) (399616412787500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (399616412787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399616412787499999999 rfl
  have hInt5 : (0 : Int) * 399616412787500000000 ≤ (942336738802831999581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 942336738802831999581 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G033082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G033082F00AtanMagnitude = N3.frac (942336738802831999581) (399616412787500000000) := rfl
  have hInt8 : (399616412787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (399616412787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (942336738802831999581 : Int) * 399616412787500000000 = (942336738802831999581 : Int) * 399616412787500000000 := rfl
  have hBridge11 : q11EdgeS004G033082F00AtanArgument = q11EdgeS004G033082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G033082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS004G033082F00AtanMagnitude = q11EdgeS004G033082F00AtanReduced := by
  have hBridge1 : q11EdgeS004G033082F00AtanMagnitude = N3.frac (942336738802831999581) (399616412787500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (399616412787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399616412787499999999 rfl
  have hInt5 : (1 : Int) * 399616412787500000000 < (942336738802831999581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 542720326015331999580 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G033082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (399616412787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (942336738802831999581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (942336738802831999581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 399616412787500000000 * (942336738802831999581 : Int) = (399616412787500000000 : Int) * 1 * (942336738802831999581 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G033082F00AtanMagnitude) = N3.frac (399616412787500000000) (942336738802831999581) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G033082F00AtanReduced = N3.frac (399616412787500000000) (942336738802831999581) := rfl
  have hInt14 : (942336738802831999581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (942336738802831999581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (399616412787500000000 : Int) * 942336738802831999581 = (399616412787500000000 : Int) * 942336738802831999581 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G033082F00AtanMagnitude) = q11EdgeS004G033082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G033082F00AtanIndex_exact : atIdx q11EdgeS004G033082F00AtanReduced = q11EdgeS004G033082F00AtanIndex := by
  have hBridge1 : q11EdgeS004G033082F00AtanReduced = N3.frac (399616412787500000000) (942336738802831999581) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (942336738802831999581 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 942336738802831999580 rfl
  have hInt12 : (1 : Int) * 942336738802831999581 ≤ (399616412787500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2254594563497168000419 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G033082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (942336738802831999581 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 942336738802831999580 rfl
  have hInt24 : (3 : Int) * 942336738802831999581 ≤ (399616412787500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 369921085891504001257 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G033082F00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (942336738802831999581 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 942336738802831999580 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (399616412787500000000 : Int) * 8 < (5 : Int) * 942336738802831999581 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1514752391714159997904 rfl
  have hBridge37 : q11EdgeS004G033082F00AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G033082F00AtanIndex]
theorem q11EdgeS004G033082F00AtanRatio_exact : (q11EdgeS004G033082F00AtanReduced - (q11EdgeS004G033082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS004G033082F00AtanReduced * ((q11EdgeS004G033082F00AtanIndex : Rat) / 4)) = q11EdgeS004G033082F00AtanRatio := by
  have hBridge1 : q11EdgeS004G033082F00AtanReduced = N3.frac (399616412787500000000) (942336738802831999581) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G033082F00AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G033082F00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G033082F00AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G033082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (942336738802831999581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1884673477605663999162 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((399616412787500000000 : Int) * 2 - (1 : Int) * 942336738802831999581) * (1884673477605663999162 : Int) = (-143103913227831999581 : Int) * 942336738802831999581 * 2 := rfl
  have hBridge16 : (q11EdgeS004G033082F00AtanReduced - ((q11EdgeS004G033082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-143103913227831999581) (1884673477605663999162) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (942336738802831999581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (942336738802831999581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (399616412787500000000 : Int) * (1 : Int) * (942336738802831999581 : Int) = (199808206393750000000 : Int) * 942336738802831999581 * 2 := rfl
  have hBridge22 : (q11EdgeS004G033082F00AtanReduced * ((q11EdgeS004G033082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (199808206393750000000) (942336738802831999581) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (942336738802831999581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (942336738802831999581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 942336738802831999581 + (199808206393750000000 : Int) * 1) * (942336738802831999581 : Int) = (1142144945196581999581 : Int) * 1 * 942336738802831999581 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G033082F00AtanReduced * ((q11EdgeS004G033082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1142144945196581999581) (942336738802831999581) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1884673477605663999162 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (942336738802831999581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2284289890393163999162 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1142144945196581999581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-143103913227831999581 : Int) * 942336738802831999581 * (2284289890393163999162 : Int) = (-143103913227831999581 : Int) * 1884673477605663999162 * (1142144945196581999581 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G033082F00AtanReduced - ((q11EdgeS004G033082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G033082F00AtanReduced * ((q11EdgeS004G033082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-143103913227831999581) (2284289890393163999162) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G033082F00AtanRatio = N3.frac (-143103913227831999581) (2284289890393163999162) := rfl
  have hInt35 : (2284289890393163999162 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2284289890393163999162 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-143103913227831999581 : Int) * 2284289890393163999162 = (-143103913227831999581 : Int) * 2284289890393163999162 := rfl
  have hBridge38 : ((q11EdgeS004G033082F00AtanReduced - ((q11EdgeS004G033082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G033082F00AtanReduced * ((q11EdgeS004G033082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G033082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G033082F00AtanDown_exact : rdn q11EdgeS004G033082F00AtanRatio = q11EdgeS004G033082F00AtanDown := by
  have hBridge1 : q11EdgeS004G033082F00AtanRatio = N3.frac (-143103913227831999581) (2284289890393163999162) := rfl
  have hInt2 : 0 < (2284289890393163999162 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-68881107095 : Int) * 2284289890393163999162 ≤ (-143103913227831999581 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1948320875409952292534 rfl
  have hInt4 : (-143103913227831999581 : Int) * 1099511627776 < ((-68881107095 : Int)+1) * 2284289890393163999162 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 335969014983211706627 rfl
  have hBridge5 : (rdn q11EdgeS004G033082F00AtanRatio) = N3.frac (-68881107095) 1099511627776 := root129_rdn_cert (-68881107095 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G033082F00AtanDown = N3.frac (-68881107095) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-68881107095 : Int) * 1099511627776 = (-68881107095 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G033082F00AtanRatio) = q11EdgeS004G033082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G033082F00AtanUp_exact : rup q11EdgeS004G033082F00AtanRatio = q11EdgeS004G033082F00AtanUp := by
  have hBridge1 : q11EdgeS004G033082F00AtanRatio = N3.frac (-143103913227831999581) (2284289890393163999162) := rfl
  have hInt2 : 0 < (2284289890393163999162 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-68881107094 : Int)-1) * 2284289890393163999162 < (-143103913227831999581 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1948320875409952292533 rfl
  have hInt4 : (-143103913227831999581 : Int) * 1099511627776 ≤ (-68881107094 : Int) * 2284289890393163999162 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 335969014983211706628 rfl
  have hBridge5 : (rup q11EdgeS004G033082F00AtanRatio) = N3.frac (-68881107094) 1099511627776 := root129_rup_cert (-68881107094 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G033082F00AtanUp = N3.frac (-34440553547) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-68881107094 : Int) * 549755813888 = (-34440553547 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G033082F00AtanRatio) = q11EdgeS004G033082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G033082F00AtanH0 : Rat := ((1787163612029238564554183323161668961958489119615652782606925563620610352878515772403854574586944109305644809142242080555793 : Rat) / (693 * 2 ^ 400))
def q11EdgeS004G033082F00AtanH1 : Rat := ((492254369437012606961476740917221254991875813660982300617833045179688306008937997933650694645704191 : Rat) / (693 * 2 ^ 320))
def q11EdgeS004G033082F00AtanH2 : Rat := ((1221003005690807624982806576220693076351278089082045815502388856576337299893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G033082F00AtanH3 : Rat := ((144248417716497498952186885382291208513030473127199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G033082F00AtanH4 : Rat := ((13255482553529225187716711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G033082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G033082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G033082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G033082F00AtanP1 : Rat := ((4744606914632859339025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G033082F00AtanP2 : Rat := ((22511294774381940987455480980691159887950625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G033082F00AtanP3 : Rat := ((106807244843871110417333554004400409213103666899970275599335640625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G033082F00AtanP4 : Rat := ((506758392419115683385911816034477072867099942288396223006212333723936920505062437890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G033082F00AtanP5 : Rat := ((2404369372719968238430365254714095308192240746256715332792010983157684516317521051149182734391066052744140625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G033082F00AtanP6 : Rat := ((11407787551138631901908624460853902251091554407935526333204483843132222486952568828969143246498072575636210480368053873379150390625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G033082F00AtanH6_exact : hsum (-q11EdgeS004G033082F00AtanDown ^ 2) 6 0 = q11EdgeS004G033082F00AtanH6 := by
  have hBridge1 : q11EdgeS004G033082F00AtanDown = N3.frac (-68881107095) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-68881107095 : Int) * (-68881107095 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4744606914632859339025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G033082F00AtanDown * q11EdgeS004G033082F00AtanDown) = N3.frac (4744606914632859339025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082F00AtanDown ^ 2) = (q11EdgeS004G033082F00AtanDown * q11EdgeS004G033082F00AtanDown) := pow_two q11EdgeS004G033082F00AtanDown
  have hBridge8 : (q11EdgeS004G033082F00AtanDown ^ 2) = N3.frac (4744606914632859339025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082F00AtanDown ^ 2)) = N3.frac (-4744606914632859339025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4744606914632859339025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G033082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G033082F00AtanH5_exact : hsum (-q11EdgeS004G033082F00AtanDown ^ 2) 5 1 = q11EdgeS004G033082F00AtanH5 := by
  have hBridge1 : q11EdgeS004G033082F00AtanDown = N3.frac (-68881107095) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-68881107095 : Int) * (-68881107095 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4744606914632859339025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G033082F00AtanDown * q11EdgeS004G033082F00AtanDown) = N3.frac (4744606914632859339025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082F00AtanDown ^ 2) = (q11EdgeS004G033082F00AtanDown * q11EdgeS004G033082F00AtanDown) := pow_two q11EdgeS004G033082F00AtanDown
  have hBridge8 : (q11EdgeS004G033082F00AtanDown ^ 2) = N3.frac (4744606914632859339025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082F00AtanDown ^ 2)) = N3.frac (-4744606914632859339025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4744606914632859339025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4744606914632859339025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G033082F00AtanDown ^ 2)) * q11EdgeS004G033082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G033082F00AtanDown ^ 2)) * q11EdgeS004G033082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G033082F00AtanDown ^ 2)) * q11EdgeS004G033082F00AtanH6)) = q11EdgeS004G033082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082F00AtanDown ^ 2) 5 0 q11EdgeS004G033082F00AtanH6 q11EdgeS004G033082F00AtanH5 q11EdgeS004G033082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e2d9c30b75ed5dab : q11EdgeS004G033082F00AtanH4 = N3.frac (13255482553529225187716711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G033082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082F00AtanH4_exact : hsum (-q11EdgeS004G033082F00AtanDown ^ 2) 4 2 = q11EdgeS004G033082F00AtanH4 := by
  have hBridge1 : q11EdgeS004G033082F00AtanDown = N3.frac (-68881107095) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-68881107095 : Int) * (-68881107095 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4744606914632859339025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G033082F00AtanDown * q11EdgeS004G033082F00AtanDown) = N3.frac (4744606914632859339025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082F00AtanDown ^ 2) = (q11EdgeS004G033082F00AtanDown * q11EdgeS004G033082F00AtanDown) := pow_two q11EdgeS004G033082F00AtanDown
  have hBridge8 : (q11EdgeS004G033082F00AtanDown ^ 2) = N3.frac (4744606914632859339025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082F00AtanDown ^ 2)) = N3.frac (-4744606914632859339025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4744606914632859339025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082F00AtanH4 = N3.frac (13255482553529225187716711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e2d9c30b75ed5dab
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4744606914632859339025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4744606914632859339025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G033082F00AtanDown ^ 2)) * q11EdgeS004G033082F00AtanH5) = N3.frac (-4744606914632859339025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4744606914632859339025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13255482553529225187716711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G033082F00AtanDown ^ 2)) * q11EdgeS004G033082F00AtanH5)) = N3.frac (13255482553529225187716711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13255482553529225187716711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13255482553529225187716711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G033082F00AtanDown ^ 2)) * q11EdgeS004G033082F00AtanH5)) = q11EdgeS004G033082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082F00AtanDown ^ 2) 4 1 q11EdgeS004G033082F00AtanH5 q11EdgeS004G033082F00AtanH4 q11EdgeS004G033082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_65e65c2e497d9e13 : q11EdgeS004G033082F00AtanH3 = N3.frac (144248417716497498952186885382291208513030473127199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G033082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082F00AtanH3_exact : hsum (-q11EdgeS004G033082F00AtanDown ^ 2) 3 3 = q11EdgeS004G033082F00AtanH3 := by
  have hBridge1 : q11EdgeS004G033082F00AtanDown = N3.frac (-68881107095) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-68881107095 : Int) * (-68881107095 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4744606914632859339025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G033082F00AtanDown * q11EdgeS004G033082F00AtanDown) = N3.frac (4744606914632859339025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082F00AtanDown ^ 2) = (q11EdgeS004G033082F00AtanDown * q11EdgeS004G033082F00AtanDown) := pow_two q11EdgeS004G033082F00AtanDown
  have hBridge8 : (q11EdgeS004G033082F00AtanDown ^ 2) = N3.frac (4744606914632859339025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082F00AtanDown ^ 2)) = N3.frac (-4744606914632859339025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4744606914632859339025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082F00AtanH3 = N3.frac (144248417716497498952186885382291208513030473127199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_65e65c2e497d9e13
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082F00AtanH4 = N3.frac (13255482553529225187716711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e2d9c30b75ed5dab
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4744606914632859339025 : Int) * (13255482553529225187716711 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-62892054180269992853987579517258633272406946775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G033082F00AtanDown ^ 2)) * q11EdgeS004G033082F00AtanH4) = N3.frac (-62892054180269992853987579517258633272406946775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-62892054180269992853987579517258633272406946775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144248417716497498952186885382291208513030473127199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G033082F00AtanDown ^ 2)) * q11EdgeS004G033082F00AtanH4)) = N3.frac (144248417716497498952186885382291208513030473127199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144248417716497498952186885382291208513030473127199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144248417716497498952186885382291208513030473127199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G033082F00AtanDown ^ 2)) * q11EdgeS004G033082F00AtanH4)) = q11EdgeS004G033082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082F00AtanDown ^ 2) 3 2 q11EdgeS004G033082F00AtanH4 q11EdgeS004G033082F00AtanH3 q11EdgeS004G033082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c268fad254f57292 : q11EdgeS004G033082F00AtanH2 = N3.frac (1221003005690807624982806576220693076351278089082045815502388856576337299893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G033082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082F00AtanH2_exact : hsum (-q11EdgeS004G033082F00AtanDown ^ 2) 2 4 = q11EdgeS004G033082F00AtanH2 := by
  have hBridge1 : q11EdgeS004G033082F00AtanDown = N3.frac (-68881107095) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-68881107095 : Int) * (-68881107095 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4744606914632859339025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G033082F00AtanDown * q11EdgeS004G033082F00AtanDown) = N3.frac (4744606914632859339025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082F00AtanDown ^ 2) = (q11EdgeS004G033082F00AtanDown * q11EdgeS004G033082F00AtanDown) := pow_two q11EdgeS004G033082F00AtanDown
  have hBridge8 : (q11EdgeS004G033082F00AtanDown ^ 2) = N3.frac (4744606914632859339025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082F00AtanDown ^ 2)) = N3.frac (-4744606914632859339025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4744606914632859339025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082F00AtanH2 = N3.frac (1221003005690807624982806576220693076351278089082045815502388856576337299893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c268fad254f57292
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082F00AtanH3 = N3.frac (144248417716497498952186885382291208513030473127199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_65e65c2e497d9e13
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4744606914632859339025 : Int) * (144248417716497498952186885382291208513030473127199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-684402040122543083683718358829891023433650290551624495176848183889640975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G033082F00AtanDown ^ 2)) * q11EdgeS004G033082F00AtanH3) = N3.frac (-684402040122543083683718358829891023433650290551624495176848183889640975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-684402040122543083683718358829891023433650290551624495176848183889640975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1221003005690807624982806576220693076351278089082045815502388856576337299893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G033082F00AtanDown ^ 2)) * q11EdgeS004G033082F00AtanH3)) = N3.frac (1221003005690807624982806576220693076351278089082045815502388856576337299893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1221003005690807624982806576220693076351278089082045815502388856576337299893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1221003005690807624982806576220693076351278089082045815502388856576337299893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G033082F00AtanDown ^ 2)) * q11EdgeS004G033082F00AtanH3)) = q11EdgeS004G033082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082F00AtanDown ^ 2) 2 3 q11EdgeS004G033082F00AtanH3 q11EdgeS004G033082F00AtanH2 q11EdgeS004G033082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0bcb8e1e2b0003ad : q11EdgeS004G033082F00AtanH1 = N3.frac (492254369437012606961476740917221254991875813660982300617833045179688306008937997933650694645704191) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G033082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082F00AtanH1_exact : hsum (-q11EdgeS004G033082F00AtanDown ^ 2) 1 5 = q11EdgeS004G033082F00AtanH1 := by
  have hBridge1 : q11EdgeS004G033082F00AtanDown = N3.frac (-68881107095) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-68881107095 : Int) * (-68881107095 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4744606914632859339025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G033082F00AtanDown * q11EdgeS004G033082F00AtanDown) = N3.frac (4744606914632859339025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082F00AtanDown ^ 2) = (q11EdgeS004G033082F00AtanDown * q11EdgeS004G033082F00AtanDown) := pow_two q11EdgeS004G033082F00AtanDown
  have hBridge8 : (q11EdgeS004G033082F00AtanDown ^ 2) = N3.frac (4744606914632859339025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082F00AtanDown ^ 2)) = N3.frac (-4744606914632859339025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4744606914632859339025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082F00AtanH1 = N3.frac (492254369437012606961476740917221254991875813660982300617833045179688306008937997933650694645704191) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0bcb8e1e2b0003ad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082F00AtanH2 = N3.frac (1221003005690807624982806576220693076351278089082045815502388856576337299893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c268fad254f57292
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4744606914632859339025 : Int) * (1221003005690807624982806576220693076351278089082045815502388856576337299893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-1158635860717622071773273207945283481348931003404489239933566227244450646389969121653547436644865 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G033082F00AtanDown ^ 2)) * q11EdgeS004G033082F00AtanH2) = N3.frac (-1158635860717622071773273207945283481348931003404489239933566227244450646389969121653547436644865) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-1158635860717622071773273207945283481348931003404489239933566227244450646389969121653547436644865 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (492254369437012606961476740917221254991875813660982300617833045179688306008937997933650694645704191 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G033082F00AtanDown ^ 2)) * q11EdgeS004G033082F00AtanH2)) = N3.frac (492254369437012606961476740917221254991875813660982300617833045179688306008937997933650694645704191) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (492254369437012606961476740917221254991875813660982300617833045179688306008937997933650694645704191 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (492254369437012606961476740917221254991875813660982300617833045179688306008937997933650694645704191 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G033082F00AtanDown ^ 2)) * q11EdgeS004G033082F00AtanH2)) = q11EdgeS004G033082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082F00AtanDown ^ 2) 1 4 q11EdgeS004G033082F00AtanH2 q11EdgeS004G033082F00AtanH1 q11EdgeS004G033082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b5fb7d5828aedc5e : q11EdgeS004G033082F00AtanH0 = N3.frac (1787163612029238564554183323161668961958489119615652782606925563620610352878515772403854574586944109305644809142242080555793) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G033082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082F00AtanH0_exact : hsum (-q11EdgeS004G033082F00AtanDown ^ 2) 0 6 = q11EdgeS004G033082F00AtanH0 := by
  have hBridge1 : q11EdgeS004G033082F00AtanDown = N3.frac (-68881107095) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-68881107095 : Int) * (-68881107095 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4744606914632859339025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G033082F00AtanDown * q11EdgeS004G033082F00AtanDown) = N3.frac (4744606914632859339025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082F00AtanDown ^ 2) = (q11EdgeS004G033082F00AtanDown * q11EdgeS004G033082F00AtanDown) := pow_two q11EdgeS004G033082F00AtanDown
  have hBridge8 : (q11EdgeS004G033082F00AtanDown ^ 2) = N3.frac (4744606914632859339025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082F00AtanDown ^ 2)) = N3.frac (-4744606914632859339025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4744606914632859339025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082F00AtanH0 = N3.frac (1787163612029238564554183323161668961958489119615652782606925563620610352878515772403854574586944109305644809142242080555793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b5fb7d5828aedc5e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082F00AtanH1 = N3.frac (492254369437012606961476740917221254991875813660982300617833045179688306008937997933650694645704191) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0bcb8e1e2b0003ad
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4744606914632859339025 : Int) * (492254369437012606961476740917221254991875813660982300617833045179688306008937997933650694645704191 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-2335553484989088077368663036418266951996994814999111784721370462058449179155175474489655236191407879436089034871932353775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G033082F00AtanDown ^ 2)) * q11EdgeS004G033082F00AtanH1) = N3.frac (-2335553484989088077368663036418266951996994814999111784721370462058449179155175474489655236191407879436089034871932353775) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-2335553484989088077368663036418266951996994814999111784721370462058449179155175474489655236191407879436089034871932353775 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1787163612029238564554183323161668961958489119615652782606925563620610352878515772403854574586944109305644809142242080555793 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G033082F00AtanDown ^ 2)) * q11EdgeS004G033082F00AtanH1)) = N3.frac (1787163612029238564554183323161668961958489119615652782606925563620610352878515772403854574586944109305644809142242080555793) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1787163612029238564554183323161668961958489119615652782606925563620610352878515772403854574586944109305644809142242080555793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1787163612029238564554183323161668961958489119615652782606925563620610352878515772403854574586944109305644809142242080555793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G033082F00AtanDown ^ 2)) * q11EdgeS004G033082F00AtanH1)) = q11EdgeS004G033082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082F00AtanDown ^ 2) 0 5 q11EdgeS004G033082F00AtanH1 q11EdgeS004G033082F00AtanH0 q11EdgeS004G033082F00AtanH1_exact hBridge33
theorem q11EdgeS004G033082F00AtanP0_exact : (q11EdgeS004G033082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G033082F00AtanP0 := by
  have hBridge1 : q11EdgeS004G033082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G033082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e65d43600bcce1ce : q11EdgeS004G033082F00AtanP1 = N3.frac (4744606914632859339025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G033082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082F00AtanP1_exact : (q11EdgeS004G033082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G033082F00AtanP1 := by
  have hBridge1 : q11EdgeS004G033082F00AtanP1 = N3.frac (4744606914632859339025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e65d43600bcce1ce
  have hBridge2 : q11EdgeS004G033082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G033082F00AtanDown = N3.frac (-68881107095) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-68881107095 : Int) * (-68881107095 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4744606914632859339025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G033082F00AtanDown * q11EdgeS004G033082F00AtanDown) = N3.frac (4744606914632859339025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082F00AtanDown ^ 2) = (q11EdgeS004G033082F00AtanDown * q11EdgeS004G033082F00AtanDown) := pow_two q11EdgeS004G033082F00AtanDown
  have hBridge10 : (q11EdgeS004G033082F00AtanDown ^ 2) = N3.frac (4744606914632859339025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4744606914632859339025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4744606914632859339025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082F00AtanP0 * (q11EdgeS004G033082F00AtanDown ^ 2)) = N3.frac (4744606914632859339025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4744606914632859339025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4744606914632859339025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082F00AtanP0 * (q11EdgeS004G033082F00AtanDown ^ 2)) = q11EdgeS004G033082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082F00AtanDown ^ 2) 0 q11EdgeS004G033082F00AtanP0 q11EdgeS004G033082F00AtanP1 q11EdgeS004G033082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ba02bd9277762da8 : q11EdgeS004G033082F00AtanP2 = N3.frac (22511294774381940987455480980691159887950625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G033082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082F00AtanP2_exact : (q11EdgeS004G033082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G033082F00AtanP2 := by
  have hBridge1 : q11EdgeS004G033082F00AtanP2 = N3.frac (22511294774381940987455480980691159887950625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ba02bd9277762da8
  have hBridge2 : q11EdgeS004G033082F00AtanP1 = N3.frac (4744606914632859339025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e65d43600bcce1ce
  have hBridge3 : q11EdgeS004G033082F00AtanDown = N3.frac (-68881107095) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-68881107095 : Int) * (-68881107095 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4744606914632859339025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G033082F00AtanDown * q11EdgeS004G033082F00AtanDown) = N3.frac (4744606914632859339025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082F00AtanDown ^ 2) = (q11EdgeS004G033082F00AtanDown * q11EdgeS004G033082F00AtanDown) := pow_two q11EdgeS004G033082F00AtanDown
  have hBridge10 : (q11EdgeS004G033082F00AtanDown ^ 2) = N3.frac (4744606914632859339025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4744606914632859339025 : Int) * (4744606914632859339025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (22511294774381940987455480980691159887950625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082F00AtanP1 * (q11EdgeS004G033082F00AtanDown ^ 2)) = N3.frac (22511294774381940987455480980691159887950625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22511294774381940987455480980691159887950625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (22511294774381940987455480980691159887950625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082F00AtanP1 * (q11EdgeS004G033082F00AtanDown ^ 2)) = q11EdgeS004G033082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082F00AtanDown ^ 2) 1 q11EdgeS004G033082F00AtanP1 q11EdgeS004G033082F00AtanP2 q11EdgeS004G033082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5036591311e86854 : q11EdgeS004G033082F00AtanP3 = N3.frac (106807244843871110417333554004400409213103666899970275599335640625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G033082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082F00AtanP3_exact : (q11EdgeS004G033082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G033082F00AtanP3 := by
  have hBridge1 : q11EdgeS004G033082F00AtanP3 = N3.frac (106807244843871110417333554004400409213103666899970275599335640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5036591311e86854
  have hBridge2 : q11EdgeS004G033082F00AtanP2 = N3.frac (22511294774381940987455480980691159887950625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ba02bd9277762da8
  have hBridge3 : q11EdgeS004G033082F00AtanDown = N3.frac (-68881107095) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-68881107095 : Int) * (-68881107095 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4744606914632859339025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G033082F00AtanDown * q11EdgeS004G033082F00AtanDown) = N3.frac (4744606914632859339025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082F00AtanDown ^ 2) = (q11EdgeS004G033082F00AtanDown * q11EdgeS004G033082F00AtanDown) := pow_two q11EdgeS004G033082F00AtanDown
  have hBridge10 : (q11EdgeS004G033082F00AtanDown ^ 2) = N3.frac (4744606914632859339025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22511294774381940987455480980691159887950625 : Int) * (4744606914632859339025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (106807244843871110417333554004400409213103666899970275599335640625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082F00AtanP2 * (q11EdgeS004G033082F00AtanDown ^ 2)) = N3.frac (106807244843871110417333554004400409213103666899970275599335640625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (106807244843871110417333554004400409213103666899970275599335640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (106807244843871110417333554004400409213103666899970275599335640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082F00AtanP2 * (q11EdgeS004G033082F00AtanDown ^ 2)) = q11EdgeS004G033082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082F00AtanDown ^ 2) 2 q11EdgeS004G033082F00AtanP2 q11EdgeS004G033082F00AtanP3 q11EdgeS004G033082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_dfd2e0eabb187d3a : q11EdgeS004G033082F00AtanP4 = N3.frac (506758392419115683385911816034477072867099942288396223006212333723936920505062437890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G033082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082F00AtanP4_exact : (q11EdgeS004G033082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G033082F00AtanP4 := by
  have hBridge1 : q11EdgeS004G033082F00AtanP4 = N3.frac (506758392419115683385911816034477072867099942288396223006212333723936920505062437890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_dfd2e0eabb187d3a
  have hBridge2 : q11EdgeS004G033082F00AtanP3 = N3.frac (106807244843871110417333554004400409213103666899970275599335640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5036591311e86854
  have hBridge3 : q11EdgeS004G033082F00AtanDown = N3.frac (-68881107095) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-68881107095 : Int) * (-68881107095 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4744606914632859339025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G033082F00AtanDown * q11EdgeS004G033082F00AtanDown) = N3.frac (4744606914632859339025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082F00AtanDown ^ 2) = (q11EdgeS004G033082F00AtanDown * q11EdgeS004G033082F00AtanDown) := pow_two q11EdgeS004G033082F00AtanDown
  have hBridge10 : (q11EdgeS004G033082F00AtanDown ^ 2) = N3.frac (4744606914632859339025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (106807244843871110417333554004400409213103666899970275599335640625 : Int) * (4744606914632859339025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (506758392419115683385911816034477072867099942288396223006212333723936920505062437890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082F00AtanP3 * (q11EdgeS004G033082F00AtanDown ^ 2)) = N3.frac (506758392419115683385911816034477072867099942288396223006212333723936920505062437890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (506758392419115683385911816034477072867099942288396223006212333723936920505062437890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (506758392419115683385911816034477072867099942288396223006212333723936920505062437890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082F00AtanP3 * (q11EdgeS004G033082F00AtanDown ^ 2)) = q11EdgeS004G033082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082F00AtanDown ^ 2) 3 q11EdgeS004G033082F00AtanP3 q11EdgeS004G033082F00AtanP4 q11EdgeS004G033082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_223dc5f756eaeb48 : q11EdgeS004G033082F00AtanP5 = N3.frac (2404369372719968238430365254714095308192240746256715332792010983157684516317521051149182734391066052744140625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G033082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082F00AtanP5_exact : (q11EdgeS004G033082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G033082F00AtanP5 := by
  have hBridge1 : q11EdgeS004G033082F00AtanP5 = N3.frac (2404369372719968238430365254714095308192240746256715332792010983157684516317521051149182734391066052744140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_223dc5f756eaeb48
  have hBridge2 : q11EdgeS004G033082F00AtanP4 = N3.frac (506758392419115683385911816034477072867099942288396223006212333723936920505062437890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_dfd2e0eabb187d3a
  have hBridge3 : q11EdgeS004G033082F00AtanDown = N3.frac (-68881107095) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-68881107095 : Int) * (-68881107095 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4744606914632859339025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G033082F00AtanDown * q11EdgeS004G033082F00AtanDown) = N3.frac (4744606914632859339025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082F00AtanDown ^ 2) = (q11EdgeS004G033082F00AtanDown * q11EdgeS004G033082F00AtanDown) := pow_two q11EdgeS004G033082F00AtanDown
  have hBridge10 : (q11EdgeS004G033082F00AtanDown ^ 2) = N3.frac (4744606914632859339025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (506758392419115683385911816034477072867099942288396223006212333723936920505062437890625 : Int) * (4744606914632859339025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2404369372719968238430365254714095308192240746256715332792010983157684516317521051149182734391066052744140625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082F00AtanP4 * (q11EdgeS004G033082F00AtanDown ^ 2)) = N3.frac (2404369372719968238430365254714095308192240746256715332792010983157684516317521051149182734391066052744140625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2404369372719968238430365254714095308192240746256715332792010983157684516317521051149182734391066052744140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2404369372719968238430365254714095308192240746256715332792010983157684516317521051149182734391066052744140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082F00AtanP4 * (q11EdgeS004G033082F00AtanDown ^ 2)) = q11EdgeS004G033082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082F00AtanDown ^ 2) 4 q11EdgeS004G033082F00AtanP4 q11EdgeS004G033082F00AtanP5 q11EdgeS004G033082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_184d544b17ba1aef : q11EdgeS004G033082F00AtanP6 = N3.frac (11407787551138631901908624460853902251091554407935526333204483843132222486952568828969143246498072575636210480368053873379150390625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G033082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082F00AtanP6_exact : (q11EdgeS004G033082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G033082F00AtanP6 := by
  have hBridge1 : q11EdgeS004G033082F00AtanP6 = N3.frac (11407787551138631901908624460853902251091554407935526333204483843132222486952568828969143246498072575636210480368053873379150390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_184d544b17ba1aef
  have hBridge2 : q11EdgeS004G033082F00AtanP5 = N3.frac (2404369372719968238430365254714095308192240746256715332792010983157684516317521051149182734391066052744140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_223dc5f756eaeb48
  have hBridge3 : q11EdgeS004G033082F00AtanDown = N3.frac (-68881107095) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-68881107095 : Int) * (-68881107095 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4744606914632859339025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G033082F00AtanDown * q11EdgeS004G033082F00AtanDown) = N3.frac (4744606914632859339025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082F00AtanDown ^ 2) = (q11EdgeS004G033082F00AtanDown * q11EdgeS004G033082F00AtanDown) := pow_two q11EdgeS004G033082F00AtanDown
  have hBridge10 : (q11EdgeS004G033082F00AtanDown ^ 2) = N3.frac (4744606914632859339025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2404369372719968238430365254714095308192240746256715332792010983157684516317521051149182734391066052744140625 : Int) * (4744606914632859339025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (11407787551138631901908624460853902251091554407935526333204483843132222486952568828969143246498072575636210480368053873379150390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082F00AtanP5 * (q11EdgeS004G033082F00AtanDown ^ 2)) = N3.frac (11407787551138631901908624460853902251091554407935526333204483843132222486952568828969143246498072575636210480368053873379150390625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11407787551138631901908624460853902251091554407935526333204483843132222486952568828969143246498072575636210480368053873379150390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (11407787551138631901908624460853902251091554407935526333204483843132222486952568828969143246498072575636210480368053873379150390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082F00AtanP5 * (q11EdgeS004G033082F00AtanDown ^ 2)) = q11EdgeS004G033082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082F00AtanDown ^ 2) 5 q11EdgeS004G033082F00AtanP5 q11EdgeS004G033082F00AtanP6 q11EdgeS004G033082F00AtanP5_exact hBridge19
def q11EdgeS004G033082F00AtanSeries : QI := ⟨((-1934672406180891268136619959131915342210482091087209044554632338307664034677068089184734302656644826299711084370830993896208179920574233065945415233517979056355 : Rat) / (9009 * 2 ^ 520)), ((-1934672406152766346354307251714178519935301456229733240834233018495112092893924414868619880547053689312152029575059093310037052198976119876115657973324958517021 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS004G033082F00AtanShifted : QI := ⟨((5913954735607083619932256164852811122425080854351838320959845517176584832847812879654327594004966439613476565573129938187472747212172827332548978216451509334723602380403819713 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1182790947124098925544872862731094141459686257445583761019246238437648458135244132152638256435576368088019059290118409992103691646362658300492070009205385195324135960550876531 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS004G033082F00AtanPositive : QI := ⟨((3449483648568000460449720862841985549926200305340801550558310226896874972701696198369082933104401102209316305909452208889942151445583760780928684386517603633372847985878325901 : Rat) / (859165191650390625 * 2 ^ 520)), ((17247418242853413310114437402978928189771724024526887838833736129978037248058026202792223527124445194535558711079133332602187313590822239773859889422718138573804909114373913407 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G033082F00AtanValue : QI := ⟨((1286114096245 : Rat) / 1099511627776), ((1286114096247 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_80cd52df03850992 : q11EdgeS004G033082F00AtanSeries.lo = N3.frac (-1934672406180891268136619959131915342210482091087209044554632338307664034677068089184734302656644826299711084370830993896208179920574233065945415233517979056355) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G033082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_845511b45cb053ca : q11EdgeS004G033082F00AtanSeries.hi = N3.frac (-1934672406152766346354307251714178519935301456229733240834233018495112092893924414868619880547053689312152029575059093310037052198976119876115657973324958517021) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G033082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082F00AtanSeries_exact : atser q11EdgeS004G033082F00AtanRatio = q11EdgeS004G033082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G033082F00AtanRatio q11EdgeS004G033082F00AtanDown q11EdgeS004G033082F00AtanUp q11EdgeS004G033082F00AtanH0 q11EdgeS004G033082F00AtanP6 q11EdgeS004G033082F00AtanSeries
    q11EdgeS004G033082F00AtanDown_exact q11EdgeS004G033082F00AtanUp_exact q11EdgeS004G033082F00AtanH0_exact q11EdgeS004G033082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082F00AtanDown = N3.frac (-68881107095) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G033082F00AtanUp = N3.frac (-34440553547) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G033082F00AtanH0 = N3.frac (1787163612029238564554183323161668961958489119615652782606925563620610352878515772403854574586944109305644809142242080555793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b5fb7d5828aedc5e
  have hBridge7 : q11EdgeS004G033082F00AtanP6 = N3.frac (11407787551138631901908624460853902251091554407935526333204483843132222486952568828969143246498072575636210480368053873379150390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_184d544b17ba1aef
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-68881107095 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68881107094 rfl
  have hBridge11 : q11EdgeS004G033082F00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-68881107095 : Int) * (1787163612029238564554183323161668961958489119615652782606925563620610352878515772403854574586944109305644809142242080555793 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (-123101808156473011836360772412961913767600169992638044557082393036444497665890786443596552542928962581861506186557611839179194755651335 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G033082F00AtanDown * q11EdgeS004G033082F00AtanH0) = N3.frac (-123101808156473011836360772412961913767600169992638044557082393036444497665890786443596552542928962581861506186557611839179194755651335) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G033082F00AtanDown) = N3.frac (68881107095) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-68881107095) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (68881107095 : Int) * (11407787551138631901908624460853902251091554407935526333204483843132222486952568828969143246498072575636210480368053873379150390625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (785781036026987893227151496392214276106098939823026307212650706132987797369147133693582294412429720793480301858193313868958827596751708984375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G033082F00AtanDown) * q11EdgeS004G033082F00AtanP6) = N3.frac (785781036026987893227151496392214276106098939823026307212650706132987797369147133693582294412429720793480301858193313868958827596751708984375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (785781036026987893227151496392214276106098939823026307212650706132987797369147133693582294412429720793480301858193313868958827596751708984375 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (785781036026987893227151496392214276106098939823026307212650706132987797369147133693582294412429720793480301858193313868958827596751708984375 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G033082F00AtanDown) * q11EdgeS004G033082F00AtanP6) / (13 : Rat)) = N3.frac (785781036026987893227151496392214276106098939823026307212650706132987797369147133693582294412429720793480301858193313868958827596751708984375) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-123101808156473011836360772412961913767600169992638044557082393036444497665890786443596552542928962581861506186557611839179194755651335 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (785781036026987893227151496392214276106098939823026307212650706132987797369147133693582294412429720793480301858193313868958827596751708984375 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-1934672406180891268136619959131915342210482091087209044554632338307664034677068089184734302656644826299711084370830993896208179920574233065945415233517979056355 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G033082F00AtanDown * q11EdgeS004G033082F00AtanH0) - (((-q11EdgeS004G033082F00AtanDown) * q11EdgeS004G033082F00AtanP6) / (13 : Rat))) = N3.frac (-1934672406180891268136619959131915342210482091087209044554632338307664034677068089184734302656644826299711084370830993896208179920574233065945415233517979056355) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-123101808156473011836360772412961913767600169992638044557082393036444497665890786443596552542928962581861506186557611839179194755651335 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (785781036026987893227151496392214276106098939823026307212650706132987797369147133693582294412429720793480301858193313868958827596751708984375 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-1934672406180890179044104025726695329378508091478222361501501743593202237943189388863647149018717526994651028743237974132509804464641210689010366135649326712605 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G033082F00AtanDown * q11EdgeS004G033082F00AtanH0) + (((-q11EdgeS004G033082F00AtanDown) * q11EdgeS004G033082F00AtanP6) / (13 : Rat))) = N3.frac (-1934672406180890179044104025726695329378508091478222361501501743593202237943189388863647149018717526994651028743237974132509804464641210689010366135649326712605) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-34440553547 : Int) * 1099511627776 - (-68881107095 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G033082F00AtanUp - q11EdgeS004G033082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-1934672406180890179044104025726695329378508091478222361501501743593202237943189388863647149018717526994651028743237974132509804464641210689010366135649326712605 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-1934672406152766346354307251714178519935301456229733240834233018495112092893924414868619880547053689312152029575059093310037052198976119876115657973324958517021 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G033082F00AtanDown * q11EdgeS004G033082F00AtanH0) + (((-q11EdgeS004G033082F00AtanDown) * q11EdgeS004G033082F00AtanP6) / (13 : Rat))) + (q11EdgeS004G033082F00AtanUp - q11EdgeS004G033082F00AtanDown)) = N3.frac (-1934672406152766346354307251714178519935301456229733240834233018495112092893924414868619880547053689312152029575059093310037052198976119876115657973324958517021) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G033082F00AtanSeries.lo = N3.frac (-1934672406180891268136619959131915342210482091087209044554632338307664034677068089184734302656644826299711084370830993896208179920574233065945415233517979056355) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_80cd52df03850992
  have hBridge53 : q11EdgeS004G033082F00AtanSeries.hi = N3.frac (-1934672406152766346354307251714178519935301456229733240834233018495112092893924414868619880547053689312152029575059093310037052198976119876115657973324958517021) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_845511b45cb053ca
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-1934672406180891268136619959131915342210482091087209044554632338307664034677068089184734302656644826299711084370830993896208179920574233065945415233517979056355 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-1934672406180891268136619959131915342210482091087209044554632338307664034677068089184734302656644826299711084370830993896208179920574233065945415233517979056355 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G033082F00AtanDown * q11EdgeS004G033082F00AtanH0) - (((-q11EdgeS004G033082F00AtanDown) * q11EdgeS004G033082F00AtanP6) / (13 : Rat))) = q11EdgeS004G033082F00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-1934672406152766346354307251714178519935301456229733240834233018495112092893924414868619880547053689312152029575059093310037052198976119876115657973324958517021 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-1934672406152766346354307251714178519935301456229733240834233018495112092893924414868619880547053689312152029575059093310037052198976119876115657973324958517021 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G033082F00AtanDown * q11EdgeS004G033082F00AtanH0) + (((-q11EdgeS004G033082F00AtanDown) * q11EdgeS004G033082F00AtanP6) / (13 : Rat))) + (q11EdgeS004G033082F00AtanUp - q11EdgeS004G033082F00AtanDown)) = q11EdgeS004G033082F00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_3ddedc4ae9f1b87d : q11EdgeS004G033082F00AtanShifted.lo = N3.frac (5913954735607083619932256164852811122425080854351838320959845517176584832847812879654327594004966439613476565573129938187472747212172827332548978216451509334723602380403819713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G033082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2db661e0acaf897c : q11EdgeS004G033082F00AtanShifted.hi = N3.frac (1182790947124098925544872862731094141459686257445583761019246238437648458135244132152638256435576368088019059290118409992103691646362658300492070009205385195324135960550876531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G033082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082F00AtanShifted_exact : atanS q11EdgeS004G033082F00AtanReduced = q11EdgeS004G033082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G033082F00AtanReduced q11EdgeS004G033082F00AtanRatio q11EdgeS004G033082F00AtanIndex q11EdgeS004G033082F00AtanSeries q11EdgeS004G033082F00AtanShifted
    q11EdgeS004G033082F00AtanIndex_exact q11EdgeS004G033082F00AtanRatio_exact q11EdgeS004G033082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G033082F00AtanSeries.lo = N3.frac (-1934672406180891268136619959131915342210482091087209044554632338307664034677068089184734302656644826299711084370830993896208179920574233065945415233517979056355) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_80cd52df03850992
  have hBridge9 : q11EdgeS004G033082F00AtanSeries.hi = N3.frac (-1934672406152766346354307251714178519935301456229733240834233018495112092893924414868619880547053689312152029575059093310037052198976119876115657973324958517021) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_845511b45cb053ca
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-1934672406180891268136619959131915342210482091087209044554632338307664034677068089184734302656644826299711084370830993896208179920574233065945415233517979056355 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (5913954735607083619932256164852811122425080854351838320959845517176584832847812879654327594004966439613476565573129938187472747212172827332548978216451509334723602380403819713 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G033082F00AtanSeries.lo) = N3.frac (5913954735607083619932256164852811122425080854351838320959845517176584832847812879654327594004966439613476565573129938187472747212172827332548978216451509334723602380403819713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-1934672406152766346354307251714178519935301456229733240834233018495112092893924414868619880547053689312152029575059093310037052198976119876115657973324958517021 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1182790947124098925544872862731094141459686257445583761019246238437648458135244132152638256435576368088019059290118409992103691646362658300492070009205385195324135960550876531 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G033082F00AtanSeries.hi) = N3.frac (1182790947124098925544872862731094141459686257445583761019246238437648458135244132152638256435576368088019059290118409992103691646362658300492070009205385195324135960550876531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G033082F00AtanShifted.lo = N3.frac (5913954735607083619932256164852811122425080854351838320959845517176584832847812879654327594004966439613476565573129938187472747212172827332548978216451509334723602380403819713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3ddedc4ae9f1b87d
  have hBridge21 : q11EdgeS004G033082F00AtanShifted.hi = N3.frac (1182790947124098925544872862731094141459686257445583761019246238437648458135244132152638256435576368088019059290118409992103691646362658300492070009205385195324135960550876531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2db661e0acaf897c
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (5913954735607083619932256164852811122425080854351838320959845517176584832847812879654327594004966439613476565573129938187472747212172827332548978216451509334723602380403819713 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (5913954735607083619932256164852811122425080854351838320959845517176584832847812879654327594004966439613476565573129938187472747212172827332548978216451509334723602380403819713 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G033082F00AtanSeries.lo) = q11EdgeS004G033082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1182790947124098925544872862731094141459686257445583761019246238437648458135244132152638256435576368088019059290118409992103691646362658300492070009205385195324135960550876531 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1182790947124098925544872862731094141459686257445583761019246238437648458135244132152638256435576368088019059290118409992103691646362658300492070009205385195324135960550876531 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G033082F00AtanSeries.hi) = q11EdgeS004G033082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G033082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_af9138707b367f65 : q11EdgeS004G033082F00AtanPositive.lo = N3.frac (3449483648568000460449720862841985549926200305340801550558310226896874972701696198369082933104401102209316305909452208889942151445583760780928684386517603633372847985878325901) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G033082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d094100d93d2a92d : q11EdgeS004G033082F00AtanPositive.hi = N3.frac (17247418242853413310114437402978928189771724024526887838833736129978037248058026202792223527124445194535558711079133332602187313590822239773859889422718138573804909114373913407) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G033082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082F00AtanPositive_exact : atanP q11EdgeS004G033082F00AtanMagnitude = q11EdgeS004G033082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G033082F00AtanMagnitude q11EdgeS004G033082F00AtanReduced q11EdgeS004G033082F00AtanShifted q11EdgeS004G033082F00AtanPositive
    q11EdgeS004G033082F00AtanReduced_exact q11EdgeS004G033082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082F00AtanMagnitude = N3.frac (942336738802831999581) (399616412787500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (399616412787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399616412787499999999 rfl
  have hInt7 : (1 : Int) * 399616412787500000000 < (942336738802831999581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 542720326015331999580 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G033082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G033082F00AtanShifted.lo = N3.frac (5913954735607083619932256164852811122425080854351838320959845517176584832847812879654327594004966439613476565573129938187472747212172827332548978216451509334723602380403819713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3ddedc4ae9f1b87d
  have hBridge24 : q11EdgeS004G033082F00AtanShifted.hi = N3.frac (1182790947124098925544872862731094141459686257445583761019246238437648458135244132152638256435576368088019059290118409992103691646362658300492070009205385195324135960550876531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2db661e0acaf897c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) - (1182790947124098925544872862731094141459686257445583761019246238437648458135244132152638256435576368088019059290118409992103691646362658300492070009205385195324135960550876531 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (3449483648568000460449720862841985549926200305340801550558310226896874972701696198369082933104401102209316305909452208889942151445583760780928684386517603633372847985878325901 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G033082F00AtanShifted.hi) = N3.frac (3449483648568000460449720862841985549926200305340801550558310226896874972701696198369082933104401102209316305909452208889942151445583760780928684386517603633372847985878325901) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (5913954735607083619932256164852811122425080854351838320959845517176584832847812879654327594004966439613476565573129938187472747212172827332548978216451509334723602380403819713 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (17247418242853413310114437402978928189771724024526887838833736129978037248058026202792223527124445194535558711079133332602187313590822239773859889422718138573804909114373913407 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G033082F00AtanShifted.lo) = N3.frac (17247418242853413310114437402978928189771724024526887838833736129978037248058026202792223527124445194535558711079133332602187313590822239773859889422718138573804909114373913407) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G033082F00AtanPositive.lo = N3.frac (3449483648568000460449720862841985549926200305340801550558310226896874972701696198369082933104401102209316305909452208889942151445583760780928684386517603633372847985878325901) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_af9138707b367f65
  have hBridge46 : q11EdgeS004G033082F00AtanPositive.hi = N3.frac (17247418242853413310114437402978928189771724024526887838833736129978037248058026202792223527124445194535558711079133332602187313590822239773859889422718138573804909114373913407) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d094100d93d2a92d
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (3449483648568000460449720862841985549926200305340801550558310226896874972701696198369082933104401102209316305909452208889942151445583760780928684386517603633372847985878325901 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (3449483648568000460449720862841985549926200305340801550558310226896874972701696198369082933104401102209316305909452208889942151445583760780928684386517603633372847985878325901 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G033082F00AtanShifted.hi) = q11EdgeS004G033082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (17247418242853413310114437402978928189771724024526887838833736129978037248058026202792223527124445194535558711079133332602187313590822239773859889422718138573804909114373913407 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (17247418242853413310114437402978928189771724024526887838833736129978037248058026202792223527124445194535558711079133332602187313590822239773859889422718138573804909114373913407 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G033082F00AtanShifted.lo) = q11EdgeS004G033082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G033082F00AtanValue_exact : atanI q11EdgeS004G033082F00AtanArgument = q11EdgeS004G033082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G033082F00AtanArgument q11EdgeS004G033082F00AtanMagnitude q11EdgeS004G033082F00AtanPositive q11EdgeS004G033082F00AtanValue
    q11EdgeS004G033082F00AtanMagnitude_exact q11EdgeS004G033082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082F00AtanArgument = N3.frac (942336738802831999581) (399616412787500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (399616412787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399616412787499999999 rfl
  have hInt7 : (0 : Int) * 399616412787500000000 ≤ (942336738802831999581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 942336738802831999581 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G033082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G033082F00AtanPositive.lo = N3.frac (3449483648568000460449720862841985549926200305340801550558310226896874972701696198369082933104401102209316305909452208889942151445583760780928684386517603633372847985878325901) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_af9138707b367f65
  have hBridge10 : q11EdgeS004G033082F00AtanPositive.hi = N3.frac (17247418242853413310114437402978928189771724024526887838833736129978037248058026202792223527124445194535558711079133332602187313590822239773859889422718138573804909114373913407) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d094100d93d2a92d
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1286114096245 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (3449483648568000460449720862841985549926200305340801550558310226896874972701696198369082933104401102209316305909452208889942151445583760780928684386517603633372847985878325901 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2603726021927249099714205067112106953937574659227770600532757195901151681778922464553660129264006737480020404067672970505947176281172993757231709431600198074081172486331826176 rfl
  have hInt13 : (3449483648568000460449720862841985549926200305340801550558310226896874972701696198369082933104401102209316305909452208889942151445583760780928684386517603633372847985878325901 : Int) * 1099511627776 < ((1286114096245 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 345271576726385110980677530759877122294398160052426468312739997616655255402048841940677896912400317697213409662845897466256650141015156844511961073668640325918827513668173823 rfl
  have hBridge14 : (rdn q11EdgeS004G033082F00AtanPositive.lo) = N3.frac (1286114096245) 1099511627776 := root129_rdn_cert (1286114096245 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1286114096247 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (17247418242853413310114437402978928189771724024526887838833736129978037248058026202792223527124445194535558711079133332602187313590822239773859889422718138573804909114373913407 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13019201205046953691822190333786858474467508740435629457396253139768851131620861363536570681261530230943477723160988684923683703360347835554994097313867502205000089241839992831 rfl
  have hInt17 : (17247418242853413310114437402978928189771724024526887838833736129978037248058026202792223527124445194535558711079133332602187313590822239773859889422718138573804909114373913407 : Int) * 1099511627776 ≤ (1286114096247 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1725786788221217361652222655573061906692355355965355886831232827820183554283995168935119449620505044942691345491605654937335428750592917453724255212476689794999910758160007168 rfl
  have hBridge18 : (rup q11EdgeS004G033082F00AtanPositive.hi) = N3.frac (1286114096247) 1099511627776 := root129_rup_cert (1286114096247 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G033082F00AtanValue.lo = N3.frac (1286114096245) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G033082F00AtanValue.hi = N3.frac (1286114096247) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1286114096245 : Int) * 1099511627776 = (1286114096245 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G033082F00AtanPositive.lo) = q11EdgeS004G033082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1286114096247 : Int) * 1099511627776 = (1286114096247 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G033082F00AtanPositive.hi) = q11EdgeS004G033082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G033082F00 : EV := ⟨⟨((64933412623 : Rat) / 68719476736), ((1038934601981 : Rat) / 1099511627776)⟩, ⟨((503039585265 : Rat) / 549755813888), ((2012158341069 : Rat) / 2199023255552)⟩, ⟨((1286114096245 : Rat) / 1099511627776), ((1286114096247 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G033082F00AtU_exact : edge q11EdgeS004G033082F00U q11EdgeS004G033082Y = q11EdgeS004G033082F00 := by
  refine q11Edge082_exact q11EdgeS004G033082F00U q11EdgeS004G033082Y q11EdgeS004G033082F00LogArgument q11EdgeS004G033082F00AtanArgument q11EdgeS004G033082F00LogValue q11EdgeS004G033082F00AtanValue q11EdgeS004G033082F00
    q11EdgeS004G033082F00LogArgument_exact q11EdgeS004G033082F00AtanArgument_exact q11EdgeS004G033082F00LogValue_exact q11EdgeS004G033082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082F00U = N3.frac (942336738802831999581) (409946365931480845000) := rfl
  have hBridge5 : q11EdgeS004G033082Y = N3.frac (79923282557500000) (81989273186296169) := rfl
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
  have hInt17 : 0 < (409946365931480845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 409946365931480844999 rfl
  have hInt18 : (0 : Int) * 409946365931480845000 ≤ (942336738802831999581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 942336738802831999581 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G033082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (81989273186296169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81989273186296168 rfl
  have hInt22 : (0 : Int) * 81989273186296169 ≤ (79923282557500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79923282557500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G033082F00LogValue.lo = N3.frac (503039585265) (274877906944) := rfl
  have hBridge25 : q11EdgeS004G033082F00LogValue.hi = N3.frac (2012158341069) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (503039585265 : Int) * (549755813888 : Int) = (503039585265 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082F00LogValue.lo) = N3.frac (503039585265) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2012158341069 : Int) * (2199023255552 : Int) = (2012158341069 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082F00LogValue.hi) = N3.frac (2012158341069) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G033082F00AtanValue.lo = N3.frac (1286114096245) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G033082F00AtanValue.hi = N3.frac (1286114096247) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((503039585265 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-46716228623 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082F00LogValue.lo) - (1 : Rat)) = N3.frac (-46716228623) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (225370398053089127184056975360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (942336738802831999581 : Int) * (-46716228623 : Int) * (225370398053089127184056975360000 : Int) = (-44022418529765335012286236206963 : Int) * 409946365931480845000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS004G033082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082F00LogValue.lo) - (1 : Rat))) = N3.frac (-44022418529765335012286236206963) (225370398053089127184056975360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (81989273186296169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2817129975663614089800712192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (79923282557500000 : Int) * (1286114096245 : Int) * (2817129975663614089800712192 : Int) = (3212201884855402648330859375 : Int) * 81989273186296169 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G033082Y * q11EdgeS004G033082F00AtanValue.lo) = N3.frac (3212201884855402648330859375) (2817129975663614089800712192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (225370398053089127184056975360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2817129975663614089800712192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (225370398053089127184056975360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-44022418529765335012286236206963 : Int) * 2817129975663614089800712192 + (3212201884855402648330859375 : Int) * 225370398053089127184056975360000) * (225370398053089127184056975360000 : Int) = (212953732258666876854182513793037 : Int) * 225370398053089127184056975360000 * 2817129975663614089800712192 := rfl
  have hBridge57 : ((q11EdgeS004G033082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082F00AtanValue.lo)) = N3.frac (212953732258666876854182513793037) (225370398053089127184056975360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2012158341069 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-186864914483 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082F00LogValue.hi) - (1 : Rat)) = N3.frac (-186864914483) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (901481592212356508736227901440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (942336738802831999581 : Int) * (-186864914483 : Int) * (901481592212356508736227901440000 : Int) = (-176089674110580309399919456831623 : Int) * 409946365931480845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G033082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082F00LogValue.hi) - (1 : Rat))) = N3.frac (-176089674110580309399919456831623) (901481592212356508736227901440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (81989273186296169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2817129975663614089800712192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (79923282557500000 : Int) * (1286114096247 : Int) * (2817129975663614089800712192 : Int) = (3212201884860397853490703125 : Int) * 81989273186296169 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G033082Y * q11EdgeS004G033082F00AtanValue.hi) = N3.frac (3212201884860397853490703125) (2817129975663614089800712192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (901481592212356508736227901440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2817129975663614089800712192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (901481592212356508736227901440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-176089674110580309399919456831623 : Int) * 2817129975663614089800712192 + (3212201884860397853490703125 : Int) * 901481592212356508736227901440000) * (901481592212356508736227901440000 : Int) = (851814929044747003717105543168377 : Int) * 901481592212356508736227901440000 * 2817129975663614089800712192 := rfl
  have hBridge77 : ((q11EdgeS004G033082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082F00AtanValue.hi)) = N3.frac (851814929044747003717105543168377) (901481592212356508736227901440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (225370398053089127184056975360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1038934601968 : Int) * 225370398053089127184056975360000 ≤ (212953732258666876854182513793037 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45424369879591563302100336115712 rfl
  have hInt80 : (212953732258666876854182513793037 : Int) * 1099511627776 < ((1038934601968 : Int)+1) * 225370398053089127184056975360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 179946028173497563881956639244287 rfl
  have hBridge81 : (rdn ((q11EdgeS004G033082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082F00AtanValue.lo))) = N3.frac (1038934601968) 1099511627776 := root129_rdn_cert (1038934601968 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (901481592212356508736227901440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1038934601981 : Int)-1) * 901481592212356508736227901440000 < (851814929044747003717105543168377 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 446441757358110795117762866839551 rfl
  have hInt84 : (851814929044747003717105543168377 : Int) * 1099511627776 ≤ (1038934601981 : Int) * 901481592212356508736227901440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 455039834854245713618465034600448 rfl
  have hBridge85 : (rup ((q11EdgeS004G033082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082F00AtanValue.hi))) = N3.frac (1038934601981) 1099511627776 := root129_rup_cert (1038934601981 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G033082F00.g.lo = N3.frac (64933412623) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1038934601968 : Int) * 68719476736 = (64933412623 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G033082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082F00AtanValue.lo))) = q11EdgeS004G033082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G033082F00.g.hi = N3.frac (1038934601981) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1038934601981 : Int) * 1099511627776 = (1038934601981 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G033082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082F00AtanValue.hi))) = q11EdgeS004G033082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G033082F00.l.lo = N3.frac (503039585265) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (503039585265 : Int) * 549755813888 = (503039585265 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082F00LogValue.lo) = q11EdgeS004G033082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G033082F00.l.hi = N3.frac (2012158341069) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2012158341069 : Int) * 2199023255552 = (2012158341069 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082F00LogValue.hi) = q11EdgeS004G033082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G033082F00.a.lo = N3.frac (1286114096245) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1286114096245 : Int) * 1099511627776 = (1286114096245 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G033082F00AtanValue.lo = q11EdgeS004G033082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G033082F00.a.hi = N3.frac (1286114096247) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1286114096247 : Int) * 1099511627776 = (1286114096247 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G033082F00AtanValue.hi = q11EdgeS004G033082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G033082F00_exact : edge (q11EdgeS004G033082X + frequencyEdge 0) q11EdgeS004G033082Y = q11EdgeS004G033082F00 := by
  rw [q11EdgeS004G033082F00U_exact]
  exact q11EdgeS004G033082F00AtU_exact

end Li2Lean.P0.Q11Data
end
