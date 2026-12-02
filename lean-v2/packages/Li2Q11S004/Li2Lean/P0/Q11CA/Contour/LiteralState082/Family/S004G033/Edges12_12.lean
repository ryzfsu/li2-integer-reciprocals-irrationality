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
def q11EdgeS004G033082F03U : Rat := ((2172175836597274534581 : Rat) / 409946365931480845000)
def q11EdgeS004G033082F03LogArgument : Rat := ((4878041142466219112826882289090950164845561 : Rat) / 168056022940427598817413414601914025000000)
def q11EdgeS004G033082F03AtanArgument : Rat := ((2172175836597274534581 : Rat) / 399616412787500000000)
theorem q11EdgeS004G033082F03U_exact : q11EdgeS004G033082X + frequencyEdge 3 = q11EdgeS004G033082F03U := by
  have hBridge1 : q11EdgeS004G033082X = N3.frac (737363555837091577081) (409946365931480845000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((737363555837091577081 : Int) * 2 + (7 : Int) * 409946365931480845000) * (409946365931480845000 : Int) = (2172175836597274534581 : Int) * 409946365931480845000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G033082X + frequencyEdge 3) = N3.frac (2172175836597274534581) (409946365931480845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G033082F03U = N3.frac (2172175836597274534581) (409946365931480845000) := rfl
  have hInt9 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2172175836597274534581 : Int) * 409946365931480845000 = (2172175836597274534581 : Int) * 409946365931480845000 := rfl
  have hBridge12 : (q11EdgeS004G033082X + frequencyEdge 3) = q11EdgeS004G033082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G033082F03LogArgument_exact : q11EdgeS004G033082F03U ^ 2 + q11EdgeS004G033082Y ^ 2 = q11EdgeS004G033082F03LogArgument := by
  have hBridge1 : q11EdgeS004G033082F03U = N3.frac (2172175836597274534581) (409946365931480845000) := rfl
  have hInt2 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (168056022940427598817413414601914025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2172175836597274534581 : Int) * (2172175836597274534581 : Int) * (168056022940427598817413414601914025000000 : Int) = (4718347865097069519306726039090950164845561 : Int) * 409946365931480845000 * 409946365931480845000 := rfl
  have hBridge6 : (q11EdgeS004G033082F03U * q11EdgeS004G033082F03U) = N3.frac (4718347865097069519306726039090950164845561) (168056022940427598817413414601914025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082F03U ^ 2) = (q11EdgeS004G033082F03U * q11EdgeS004G033082F03U) := pow_two q11EdgeS004G033082F03U
  have hBridge8 : (q11EdgeS004G033082F03U ^ 2) = N3.frac (4718347865097069519306726039090950164845561) (168056022940427598817413414601914025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((4718347865097069519306726039090950164845561 : Int) * 6722240917617103952696536584076561 + (6387731094765983740806250000000000 : Int) * 168056022940427598817413414601914025000000) * (168056022940427598817413414601914025000000 : Int) = (4878041142466219112826882289090950164845561 : Int) * 168056022940427598817413414601914025000000 * 6722240917617103952696536584076561 := rfl
  have hBridge21 : ((q11EdgeS004G033082F03U ^ 2) + (q11EdgeS004G033082Y ^ 2)) = N3.frac (4878041142466219112826882289090950164845561) (168056022940427598817413414601914025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G033082F03LogArgument = N3.frac (4878041142466219112826882289090950164845561) (168056022940427598817413414601914025000000) := rfl
  have hInt23 : (168056022940427598817413414601914025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (168056022940427598817413414601914025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4878041142466219112826882289090950164845561 : Int) * 168056022940427598817413414601914025000000 = (4878041142466219112826882289090950164845561 : Int) * 168056022940427598817413414601914025000000 := rfl
  have hBridge26 : ((q11EdgeS004G033082F03U ^ 2) + (q11EdgeS004G033082Y ^ 2)) = q11EdgeS004G033082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G033082F03AtanArgument_exact : q11EdgeS004G033082F03U / q11EdgeS004G033082Y = q11EdgeS004G033082F03AtanArgument := by
  have hBridge1 : q11EdgeS004G033082F03U = N3.frac (2172175836597274534581) (409946365931480845000) := rfl
  have hBridge2 : q11EdgeS004G033082Y = N3.frac (79923282557500000) (81989273186296169) := rfl
  have hInt3 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (81989273186296169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (399616412787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79923282557500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2172175836597274534581 : Int) * 81989273186296169 * (399616412787500000000 : Int) = (2172175836597274534581 : Int) * 409946365931480845000 * (79923282557500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G033082F03U / q11EdgeS004G033082Y) = N3.frac (2172175836597274534581) (399616412787500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G033082F03AtanArgument = N3.frac (2172175836597274534581) (399616412787500000000) := rfl
  have hInt10 : (399616412787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (399616412787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2172175836597274534581 : Int) * 399616412787500000000 = (2172175836597274534581 : Int) * 399616412787500000000 := rfl
  have hBridge13 : (q11EdgeS004G033082F03U / q11EdgeS004G033082Y) = q11EdgeS004G033082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G033082F03LogK : Int := 5
def q11EdgeS004G033082F03LogDown : Rat := ((498667689711 : Rat) / 549755813888)
def q11EdgeS004G033082F03LogUp : Rat := ((997335379423 : Rat) / 1099511627776)
def q11EdgeS004G033082F03LogY : Rat := ((-51088124177 : Rat) / 1048423503599)
theorem q11EdgeS004G033082F03LogK_exact : logRed q11EdgeS004G033082F03LogArgument = q11EdgeS004G033082F03LogK := by
  have hBridge1 : q11EdgeS004G033082F03LogArgument = N3.frac (4878041142466219112826882289090950164845561) (168056022940427598817413414601914025000000) := rfl
  have hInt2 : (168056022940427598817413414601914025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-75924664231556110786026757264926771387959 : Int) * 4878041142466219112826882289090950164845561 + (2203810547038533327270624544235047854917634 : Int) * 168056022940427598817413414601914025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G033082F03LogArgument.num = (4878041142466219112826882289090950164845561 : Int) ∧ q11EdgeS004G033082F03LogArgument.den = (168056022940427598817413414601914025000000 : Nat) := N3.canonical hInt2 (-75924664231556110786026757264926771387959) (2203810547038533327270624544235047854917634) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4878041142466219112826882289090950164845561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4878041142466219112826882289090950164845561 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4878041142466219112826882289090950164845561 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 168056022940427598817413414601914025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (168056022940427598817413414601914025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 168056022940427598817413414601914025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (168056022940427598817413414601914025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5377792734093683162157229267261248800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4878041142466219112826882289090950164845561 : Int) * 1 * (5377792734093683162157229267261248800000000 : Int) = (4878041142466219112826882289090950164845561 : Int) * 168056022940427598817413414601914025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS004G033082F03LogArgument / pow2z (5 : Int)) = N3.frac (4878041142466219112826882289090950164845561) (5377792734093683162157229267261248800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (5377792734093683162157229267261248800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5377792734093683162157229267261248799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (4878041142466219112826882289090950164845561 : Int) * 3 ≤ (4 : Int) * 5377792734093683162157229267261248800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6877047508976075310148270201772144705463317 rfl
  have hBridge42 : (q11EdgeS004G033082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (5377792734093683162157229267261248800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5377792734093683162157229267261248799999999 rfl
  have hInt45 : (2 : Int) * 5377792734093683162157229267261248800000000 ≤ (4878041142466219112826882289090950164845561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3878537959211291014166188332750352894536683 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G033082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 136 = 5 := rfl
  have he : (Nat.log2 q11EdgeS004G033082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G033082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4878041142466219112826882289090950164845561 : Int) - (Nat.log2 168056022940427598817413414601914025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G033082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS004G033082F03LogDown_exact : rdn (q11EdgeS004G033082F03LogArgument / pow2z q11EdgeS004G033082F03LogK) = q11EdgeS004G033082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G033082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G033082F03LogK]
  have hBridge8 : pow2z q11EdgeS004G033082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082F03LogArgument = N3.frac (4878041142466219112826882289090950164845561) (168056022940427598817413414601914025000000) := rfl
  have hInt10 : (168056022940427598817413414601914025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5377792734093683162157229267261248800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4878041142466219112826882289090950164845561 : Int) * 1 * (5377792734093683162157229267261248800000000 : Int) = (4878041142466219112826882289090950164845561 : Int) * 168056022940427598817413414601914025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082F03LogArgument / pow2z q11EdgeS004G033082F03LogK) = N3.frac (4878041142466219112826882289090950164845561) (5377792734093683162157229267261248800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (5377792734093683162157229267261248800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (997335379422 : Int) * 5377792734093683162157229267261248800000000 ≤ (4878041142466219112826882289090950164845561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1133044013034943285295008314296113157902336 rfl
  have hInt18 : (4878041142466219112826882289090950164845561 : Int) * 1099511627776 < ((997335379422 : Int)+1) * 5377792734093683162157229267261248800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4244748721058739876862220952965135642097663 rfl
  have hBridge19 : (rdn (q11EdgeS004G033082F03LogArgument / pow2z q11EdgeS004G033082F03LogK)) = N3.frac (997335379422) 1099511627776 := root129_rdn_cert (997335379422 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G033082F03LogDown = N3.frac (498667689711) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (997335379422 : Int) * 549755813888 = (498667689711 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G033082F03LogArgument / pow2z q11EdgeS004G033082F03LogK)) = q11EdgeS004G033082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G033082F03LogUp_exact : rup (q11EdgeS004G033082F03LogArgument / pow2z q11EdgeS004G033082F03LogK) = q11EdgeS004G033082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G033082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G033082F03LogK]
  have hBridge8 : pow2z q11EdgeS004G033082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082F03LogArgument = N3.frac (4878041142466219112826882289090950164845561) (168056022940427598817413414601914025000000) := rfl
  have hInt10 : (168056022940427598817413414601914025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5377792734093683162157229267261248800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4878041142466219112826882289090950164845561 : Int) * 1 * (5377792734093683162157229267261248800000000 : Int) = (4878041142466219112826882289090950164845561 : Int) * 168056022940427598817413414601914025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082F03LogArgument / pow2z q11EdgeS004G033082F03LogK) = N3.frac (4878041142466219112826882289090950164845561) (5377792734093683162157229267261248800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (5377792734093683162157229267261248800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((997335379423 : Int)-1) * 5377792734093683162157229267261248800000000 < (4878041142466219112826882289090950164845561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1133044013034943285295008314296113157902335 rfl
  have hInt18 : (4878041142466219112826882289090950164845561 : Int) * 1099511627776 ≤ (997335379423 : Int) * 5377792734093683162157229267261248800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4244748721058739876862220952965135642097664 rfl
  have hBridge19 : (rup (q11EdgeS004G033082F03LogArgument / pow2z q11EdgeS004G033082F03LogK)) = N3.frac (997335379423) 1099511627776 := root129_rup_cert (997335379423 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G033082F03LogUp = N3.frac (997335379423) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (997335379423 : Int) * 1099511627776 = (997335379423 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G033082F03LogArgument / pow2z q11EdgeS004G033082F03LogK)) = q11EdgeS004G033082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G033082F03LogY_exact : logCoordinate q11EdgeS004G033082F03LogDown = q11EdgeS004G033082F03LogY := by
  have hBridge1 : q11EdgeS004G033082F03LogDown = N3.frac (498667689711) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((498667689711 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-51088124177 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G033082F03LogDown - (1 : Rat)) = N3.frac (-51088124177) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((498667689711 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1048423503599 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G033082F03LogDown + (1 : Rat)) = N3.frac (1048423503599) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1048423503599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1048423503599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-51088124177 : Int) * 549755813888 * (1048423503599 : Int) = (-51088124177 : Int) * 549755813888 * (1048423503599 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G033082F03LogDown - (1 : Rat)) / (q11EdgeS004G033082F03LogDown + (1 : Rat))) = N3.frac (-51088124177) (1048423503599) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G033082F03LogDown = ((q11EdgeS004G033082F03LogDown - (1 : Rat)) / (q11EdgeS004G033082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G033082F03LogDown = N3.frac (-51088124177) (1048423503599) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G033082F03LogY = N3.frac (-51088124177) (1048423503599) := rfl
  have hInt23 : (1048423503599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1048423503599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-51088124177 : Int) * 1048423503599 = (-51088124177 : Int) * 1048423503599 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G033082F03LogDown = q11EdgeS004G033082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G033082F03LogH0 : Rat := ((5564354834505074018883486973869125672296284324573064649888412546337828289095331531039689775763062894541268738987016604250348 : Rat) / 5559947913905277818878471892222610664088337560878626538968586031342052183530995854342946968143680417659327886899781588263465)
def q11EdgeS004G033082F03LogH1 : Rat := ((1688477633874236123356625975687220829308116719416721575958395634902564907704700090795163257770781027 : Rat) / 5058214314293412328377913789759829363976743842812225120411114124725101561470958994686074691619411465)
def q11EdgeS004G033082F03LogH2 : Rat := ((921915350917825390884258228267167273453359806030527467761677927617122249568 : Rat) / 4601757506636718464538757815773757548744674241711536615102288036368156159465)
def q11EdgeS004G033082F03LogH3 : Rat := ((119835381485831298318266556775717933554715042378415 : Rat) / 837298336294218936932542804200077109507795903701493)
def q11EdgeS004G033082F03LogH4 : Rat := ((12114600239774147172826772 : Rat) / 108819992446981434229327299)
def q11EdgeS004G033082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G033082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G033082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G033082F03LogP1 : Rat := ((2609996431924571927329 : Rat) / 1099191842898802365952801)
def q11EdgeS004G033082F03LogP2 : Rat := ((6812081374658996622917795974402861657074241 : Rat) / 1208222707495265421259080525541236810256559745601)
def q11EdgeS004G033082F03LogP3 : Rat := ((17779508081839814233546952547378045156736966264207956668609832289 : Rat) / 1328068544483901432767318272950579379147092133250082717201237528533378401)
def q11EdgeS004G033082F03LogP4 : Rat := ((46404452654976005117448715529740889111384142951494860734473515532552071353560185726081 : Rat) / 1459802110907189705159571079295766050209738482774090943841591377987042297682816448682849838851201)
def q11EdgeS004G033082F03LogP5 : Rat := ((121115455854900101975037379471846520860127361639085899835370368154894593322487310338180824319472905431967649 : Rat) / 1604602572555635734164061152156597594253488473558045177191511120156436416603462007025381520387786556323038351197628164001)
def q11EdgeS004G033082F03LogP6 : Rat := ((316110907632207270465479016164931033809802141969591666251797579356007568842395491778455100661979478495401096198090401524706979521 : Rat) / 1763766058847588478743773135718404526790487008080340166172882536059389928515891995090735747426066388455186084234919800312613320096157974653316801)
theorem q11EdgeS004G033082F03LogH6_exact : hsum (q11EdgeS004G033082F03LogY ^ 2) 6 0 = q11EdgeS004G033082F03LogH6 := by
  have hBridge1 : q11EdgeS004G033082F03LogY = N3.frac (-51088124177) (1048423503599) := rfl
  have hInt2 : (1048423503599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1048423503599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1099191842898802365952801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51088124177 : Int) * (-51088124177 : Int) * (1099191842898802365952801 : Int) = (2609996431924571927329 : Int) * 1048423503599 * 1048423503599 := rfl
  have hBridge6 : (q11EdgeS004G033082F03LogY * q11EdgeS004G033082F03LogY) = N3.frac (2609996431924571927329) (1099191842898802365952801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082F03LogY ^ 2) = (q11EdgeS004G033082F03LogY * q11EdgeS004G033082F03LogY) := pow_two q11EdgeS004G033082F03LogY
  have hBridge8 : (q11EdgeS004G033082F03LogY ^ 2) = N3.frac (2609996431924571927329) (1099191842898802365952801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G033082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G033082F03LogH5_exact : hsum (q11EdgeS004G033082F03LogY ^ 2) 5 1 = q11EdgeS004G033082F03LogH5 := by
  have hBridge1 : q11EdgeS004G033082F03LogY = N3.frac (-51088124177) (1048423503599) := rfl
  have hInt2 : (1048423503599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1048423503599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1099191842898802365952801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51088124177 : Int) * (-51088124177 : Int) * (1099191842898802365952801 : Int) = (2609996431924571927329 : Int) * 1048423503599 * 1048423503599 := rfl
  have hBridge6 : (q11EdgeS004G033082F03LogY * q11EdgeS004G033082F03LogY) = N3.frac (2609996431924571927329) (1099191842898802365952801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082F03LogY ^ 2) = (q11EdgeS004G033082F03LogY * q11EdgeS004G033082F03LogY) := pow_two q11EdgeS004G033082F03LogY
  have hBridge8 : (q11EdgeS004G033082F03LogY ^ 2) = N3.frac (2609996431924571927329) (1099191842898802365952801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1099191842898802365952801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2609996431924571927329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1099191842898802365952801 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G033082F03LogY ^ 2) * q11EdgeS004G033082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G033082F03LogY ^ 2) * q11EdgeS004G033082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G033082F03LogY ^ 2) * q11EdgeS004G033082F03LogH6)) = q11EdgeS004G033082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082F03LogY ^ 2) 5 0 q11EdgeS004G033082F03LogH6 q11EdgeS004G033082F03LogH5 q11EdgeS004G033082F03LogH6_exact hBridge32
theorem q11EdgeS004G033082F03LogH4_exact : hsum (q11EdgeS004G033082F03LogY ^ 2) 4 2 = q11EdgeS004G033082F03LogH4 := by
  have hBridge1 : q11EdgeS004G033082F03LogY = N3.frac (-51088124177) (1048423503599) := rfl
  have hInt2 : (1048423503599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1048423503599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1099191842898802365952801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51088124177 : Int) * (-51088124177 : Int) * (1099191842898802365952801 : Int) = (2609996431924571927329 : Int) * 1048423503599 * 1048423503599 := rfl
  have hBridge6 : (q11EdgeS004G033082F03LogY * q11EdgeS004G033082F03LogY) = N3.frac (2609996431924571927329) (1099191842898802365952801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082F03LogY ^ 2) = (q11EdgeS004G033082F03LogY * q11EdgeS004G033082F03LogY) := pow_two q11EdgeS004G033082F03LogY
  have hBridge8 : (q11EdgeS004G033082F03LogY ^ 2) = N3.frac (2609996431924571927329) (1099191842898802365952801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082F03LogH4 = N3.frac (12114600239774147172826772) (108819992446981434229327299) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1099191842898802365952801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12091110271886826025480811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2609996431924571927329 : Int) * (1 : Int) * (12091110271886826025480811 : Int) = (2609996431924571927329 : Int) * 1099191842898802365952801 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G033082F03LogY ^ 2) * q11EdgeS004G033082F03LogH5) = N3.frac (2609996431924571927329) (12091110271886826025480811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12091110271886826025480811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (108819992446981434229327299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12091110271886826025480811 + (2609996431924571927329 : Int) * 9) * (108819992446981434229327299 : Int) = (12114600239774147172826772 : Int) * 9 * 12091110271886826025480811 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G033082F03LogY ^ 2) * q11EdgeS004G033082F03LogH5)) = N3.frac (12114600239774147172826772) (108819992446981434229327299) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (108819992446981434229327299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (108819992446981434229327299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12114600239774147172826772 : Int) * 108819992446981434229327299 = (12114600239774147172826772 : Int) * 108819992446981434229327299 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G033082F03LogY ^ 2) * q11EdgeS004G033082F03LogH5)) = q11EdgeS004G033082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082F03LogY ^ 2) 4 1 q11EdgeS004G033082F03LogH5 q11EdgeS004G033082F03LogH4 q11EdgeS004G033082F03LogH5_exact hBridge32
theorem q11EdgeS004G033082F03LogH3_exact : hsum (q11EdgeS004G033082F03LogY ^ 2) 3 3 = q11EdgeS004G033082F03LogH3 := by
  have hBridge1 : q11EdgeS004G033082F03LogY = N3.frac (-51088124177) (1048423503599) := rfl
  have hInt2 : (1048423503599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1048423503599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1099191842898802365952801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51088124177 : Int) * (-51088124177 : Int) * (1099191842898802365952801 : Int) = (2609996431924571927329 : Int) * 1048423503599 * 1048423503599 := rfl
  have hBridge6 : (q11EdgeS004G033082F03LogY * q11EdgeS004G033082F03LogY) = N3.frac (2609996431924571927329) (1099191842898802365952801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082F03LogY ^ 2) = (q11EdgeS004G033082F03LogY * q11EdgeS004G033082F03LogY) := pow_two q11EdgeS004G033082F03LogY
  have hBridge8 : (q11EdgeS004G033082F03LogY ^ 2) = N3.frac (2609996431924571927329) (1099191842898802365952801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082F03LogH3 = N3.frac (119835381485831298318266556775717933554715042378415) (837298336294218936932542804200077109507795903701493) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082F03LogH4 = N3.frac (12114600239774147172826772) (108819992446981434229327299) := rfl
  have hInt19 : (1099191842898802365952801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (108819992446981434229327299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (119614048042031276704648972028582444215399414814499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2609996431924571927329 : Int) * (12114600239774147172826772 : Int) * (119614048042031276704648972028582444215399414814499 : Int) = (31619063400003087659654963876498477045089651988 : Int) * 1099191842898802365952801 * 108819992446981434229327299 := rfl
  have hBridge23 : ((q11EdgeS004G033082F03LogY ^ 2) * q11EdgeS004G033082F03LogH4) = N3.frac (31619063400003087659654963876498477045089651988) (119614048042031276704648972028582444215399414814499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (119614048042031276704648972028582444215399414814499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (837298336294218936932542804200077109507795903701493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 119614048042031276704648972028582444215399414814499 + (31619063400003087659654963876498477045089651988 : Int) * 7) * (837298336294218936932542804200077109507795903701493 : Int) = (119835381485831298318266556775717933554715042378415 : Int) * 7 * 119614048042031276704648972028582444215399414814499 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G033082F03LogY ^ 2) * q11EdgeS004G033082F03LogH4)) = N3.frac (119835381485831298318266556775717933554715042378415) (837298336294218936932542804200077109507795903701493) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (837298336294218936932542804200077109507795903701493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (837298336294218936932542804200077109507795903701493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (119835381485831298318266556775717933554715042378415 : Int) * 837298336294218936932542804200077109507795903701493 = (119835381485831298318266556775717933554715042378415 : Int) * 837298336294218936932542804200077109507795903701493 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G033082F03LogY ^ 2) * q11EdgeS004G033082F03LogH4)) = q11EdgeS004G033082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082F03LogY ^ 2) 3 2 q11EdgeS004G033082F03LogH4 q11EdgeS004G033082F03LogH3 q11EdgeS004G033082F03LogH4_exact hBridge32
theorem q11EdgeS004G033082F03LogH2_exact : hsum (q11EdgeS004G033082F03LogY ^ 2) 2 4 = q11EdgeS004G033082F03LogH2 := by
  have hBridge1 : q11EdgeS004G033082F03LogY = N3.frac (-51088124177) (1048423503599) := rfl
  have hInt2 : (1048423503599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1048423503599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1099191842898802365952801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51088124177 : Int) * (-51088124177 : Int) * (1099191842898802365952801 : Int) = (2609996431924571927329 : Int) * 1048423503599 * 1048423503599 := rfl
  have hBridge6 : (q11EdgeS004G033082F03LogY * q11EdgeS004G033082F03LogY) = N3.frac (2609996431924571927329) (1099191842898802365952801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082F03LogY ^ 2) = (q11EdgeS004G033082F03LogY * q11EdgeS004G033082F03LogY) := pow_two q11EdgeS004G033082F03LogY
  have hBridge8 : (q11EdgeS004G033082F03LogY ^ 2) = N3.frac (2609996431924571927329) (1099191842898802365952801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082F03LogH2 = N3.frac (921915350917825390884258228267167273453359806030527467761677927617122249568) (4601757506636718464538757815773757548744674241711536615102288036368156159465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082F03LogH3 = N3.frac (119835381485831298318266556775717933554715042378415) (837298336294218936932542804200077109507795903701493) := rfl
  have hInt19 : (1099191842898802365952801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (837298336294218936932542804200077109507795903701493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (920351501327343692907751563154751509748934848342307323020457607273631231893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2609996431924571927329 : Int) * (119835381485831298318266556775717933554715042378415 : Int) * (920351501327343692907751563154751509748934848342307323020457607273631231893 : Int) = (312769918096339595301333022483152740884991537644028948244064068698203535 : Int) * 1099191842898802365952801 * 837298336294218936932542804200077109507795903701493 := rfl
  have hBridge23 : ((q11EdgeS004G033082F03LogY ^ 2) * q11EdgeS004G033082F03LogH3) = N3.frac (312769918096339595301333022483152740884991537644028948244064068698203535) (920351501327343692907751563154751509748934848342307323020457607273631231893) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (920351501327343692907751563154751509748934848342307323020457607273631231893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4601757506636718464538757815773757548744674241711536615102288036368156159465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 920351501327343692907751563154751509748934848342307323020457607273631231893 + (312769918096339595301333022483152740884991537644028948244064068698203535 : Int) * 5) * (4601757506636718464538757815773757548744674241711536615102288036368156159465 : Int) = (921915350917825390884258228267167273453359806030527467761677927617122249568 : Int) * 5 * 920351501327343692907751563154751509748934848342307323020457607273631231893 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G033082F03LogY ^ 2) * q11EdgeS004G033082F03LogH3)) = N3.frac (921915350917825390884258228267167273453359806030527467761677927617122249568) (4601757506636718464538757815773757548744674241711536615102288036368156159465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4601757506636718464538757815773757548744674241711536615102288036368156159465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4601757506636718464538757815773757548744674241711536615102288036368156159465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (921915350917825390884258228267167273453359806030527467761677927617122249568 : Int) * 4601757506636718464538757815773757548744674241711536615102288036368156159465 = (921915350917825390884258228267167273453359806030527467761677927617122249568 : Int) * 4601757506636718464538757815773757548744674241711536615102288036368156159465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G033082F03LogY ^ 2) * q11EdgeS004G033082F03LogH3)) = q11EdgeS004G033082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082F03LogY ^ 2) 2 3 q11EdgeS004G033082F03LogH3 q11EdgeS004G033082F03LogH2 q11EdgeS004G033082F03LogH3_exact hBridge32
theorem q11EdgeS004G033082F03LogH1_exact : hsum (q11EdgeS004G033082F03LogY ^ 2) 1 5 = q11EdgeS004G033082F03LogH1 := by
  have hBridge1 : q11EdgeS004G033082F03LogY = N3.frac (-51088124177) (1048423503599) := rfl
  have hInt2 : (1048423503599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1048423503599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1099191842898802365952801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51088124177 : Int) * (-51088124177 : Int) * (1099191842898802365952801 : Int) = (2609996431924571927329 : Int) * 1048423503599 * 1048423503599 := rfl
  have hBridge6 : (q11EdgeS004G033082F03LogY * q11EdgeS004G033082F03LogY) = N3.frac (2609996431924571927329) (1099191842898802365952801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082F03LogY ^ 2) = (q11EdgeS004G033082F03LogY * q11EdgeS004G033082F03LogY) := pow_two q11EdgeS004G033082F03LogY
  have hBridge8 : (q11EdgeS004G033082F03LogY ^ 2) = N3.frac (2609996431924571927329) (1099191842898802365952801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082F03LogH1 = N3.frac (1688477633874236123356625975687220829308116719416721575958395634902564907704700090795163257770781027) (5058214314293412328377913789759829363976743842812225120411114124725101561470958994686074691619411465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082F03LogH2 = N3.frac (921915350917825390884258228267167273453359806030527467761677927617122249568) (4601757506636718464538757815773757548744674241711536615102288036368156159465) := rfl
  have hInt19 : (1099191842898802365952801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4601757506636718464538757815773757548744674241711536615102288036368156159465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5058214314293412328377913789759829363976743842812225120411114124725101561470958994686074691619411465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2609996431924571927329 : Int) * (921915350917825390884258228267167273453359806030527467761677927617122249568 : Int) * (5058214314293412328377913789759829363976743842812225120411114124725101561470958994686074691619411465 : Int) = (2406195776432013897321379100611041315868771812646535821357593327531053881047092566471693897643872 : Int) * 1099191842898802365952801 * 4601757506636718464538757815773757548744674241711536615102288036368156159465 := rfl
  have hBridge23 : ((q11EdgeS004G033082F03LogY ^ 2) * q11EdgeS004G033082F03LogH2) = N3.frac (2406195776432013897321379100611041315868771812646535821357593327531053881047092566471693897643872) (5058214314293412328377913789759829363976743842812225120411114124725101561470958994686074691619411465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5058214314293412328377913789759829363976743842812225120411114124725101561470958994686074691619411465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5058214314293412328377913789759829363976743842812225120411114124725101561470958994686074691619411465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5058214314293412328377913789759829363976743842812225120411114124725101561470958994686074691619411465 + (2406195776432013897321379100611041315868771812646535821357593327531053881047092566471693897643872 : Int) * 3) * (5058214314293412328377913789759829363976743842812225120411114124725101561470958994686074691619411465 : Int) = (1688477633874236123356625975687220829308116719416721575958395634902564907704700090795163257770781027 : Int) * 3 * 5058214314293412328377913789759829363976743842812225120411114124725101561470958994686074691619411465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G033082F03LogY ^ 2) * q11EdgeS004G033082F03LogH2)) = N3.frac (1688477633874236123356625975687220829308116719416721575958395634902564907704700090795163257770781027) (5058214314293412328377913789759829363976743842812225120411114124725101561470958994686074691619411465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5058214314293412328377913789759829363976743842812225120411114124725101561470958994686074691619411465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5058214314293412328377913789759829363976743842812225120411114124725101561470958994686074691619411465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1688477633874236123356625975687220829308116719416721575958395634902564907704700090795163257770781027 : Int) * 5058214314293412328377913789759829363976743842812225120411114124725101561470958994686074691619411465 = (1688477633874236123356625975687220829308116719416721575958395634902564907704700090795163257770781027 : Int) * 5058214314293412328377913789759829363976743842812225120411114124725101561470958994686074691619411465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G033082F03LogY ^ 2) * q11EdgeS004G033082F03LogH2)) = q11EdgeS004G033082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082F03LogY ^ 2) 1 4 q11EdgeS004G033082F03LogH2 q11EdgeS004G033082F03LogH1 q11EdgeS004G033082F03LogH2_exact hBridge32
theorem q11EdgeS004G033082F03LogH0_exact : hsum (q11EdgeS004G033082F03LogY ^ 2) 0 6 = q11EdgeS004G033082F03LogH0 := by
  have hBridge1 : q11EdgeS004G033082F03LogY = N3.frac (-51088124177) (1048423503599) := rfl
  have hInt2 : (1048423503599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1048423503599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1099191842898802365952801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51088124177 : Int) * (-51088124177 : Int) * (1099191842898802365952801 : Int) = (2609996431924571927329 : Int) * 1048423503599 * 1048423503599 := rfl
  have hBridge6 : (q11EdgeS004G033082F03LogY * q11EdgeS004G033082F03LogY) = N3.frac (2609996431924571927329) (1099191842898802365952801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082F03LogY ^ 2) = (q11EdgeS004G033082F03LogY * q11EdgeS004G033082F03LogY) := pow_two q11EdgeS004G033082F03LogY
  have hBridge8 : (q11EdgeS004G033082F03LogY ^ 2) = N3.frac (2609996431924571927329) (1099191842898802365952801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082F03LogH0 = N3.frac (5564354834505074018883486973869125672296284324573064649888412546337828289095331531039689775763062894541268738987016604250348) (5559947913905277818878471892222610664088337560878626538968586031342052183530995854342946968143680417659327886899781588263465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082F03LogH1 = N3.frac (1688477633874236123356625975687220829308116719416721575958395634902564907704700090795163257770781027) (5058214314293412328377913789759829363976743842812225120411114124725101561470958994686074691619411465) := rfl
  have hInt19 : (1099191842898802365952801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5058214314293412328377913789759829363976743842812225120411114124725101561470958994686074691619411465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5559947913905277818878471892222610664088337560878626538968586031342052183530995854342946968143680417659327886899781588263465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2609996431924571927329 : Int) * (1688477633874236123356625975687220829308116719416721575958395634902564907704700090795163257770781027 : Int) * (5559947913905277818878471892222610664088337560878626538968586031342052183530995854342946968143680417659327886899781588263465 : Int) = (4406920599796200005015081646515008207946763694438110919826514995776105564335676696742807619382476881940852087235015986883 : Int) * 1099191842898802365952801 * 5058214314293412328377913789759829363976743842812225120411114124725101561470958994686074691619411465 := rfl
  have hBridge23 : ((q11EdgeS004G033082F03LogY ^ 2) * q11EdgeS004G033082F03LogH1) = N3.frac (4406920599796200005015081646515008207946763694438110919826514995776105564335676696742807619382476881940852087235015986883) (5559947913905277818878471892222610664088337560878626538968586031342052183530995854342946968143680417659327886899781588263465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5559947913905277818878471892222610664088337560878626538968586031342052183530995854342946968143680417659327886899781588263465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5559947913905277818878471892222610664088337560878626538968586031342052183530995854342946968143680417659327886899781588263465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5559947913905277818878471892222610664088337560878626538968586031342052183530995854342946968143680417659327886899781588263465 + (4406920599796200005015081646515008207946763694438110919826514995776105564335676696742807619382476881940852087235015986883 : Int) * 1) * (5559947913905277818878471892222610664088337560878626538968586031342052183530995854342946968143680417659327886899781588263465 : Int) = (5564354834505074018883486973869125672296284324573064649888412546337828289095331531039689775763062894541268738987016604250348 : Int) * 1 * 5559947913905277818878471892222610664088337560878626538968586031342052183530995854342946968143680417659327886899781588263465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G033082F03LogY ^ 2) * q11EdgeS004G033082F03LogH1)) = N3.frac (5564354834505074018883486973869125672296284324573064649888412546337828289095331531039689775763062894541268738987016604250348) (5559947913905277818878471892222610664088337560878626538968586031342052183530995854342946968143680417659327886899781588263465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5559947913905277818878471892222610664088337560878626538968586031342052183530995854342946968143680417659327886899781588263465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5559947913905277818878471892222610664088337560878626538968586031342052183530995854342946968143680417659327886899781588263465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5564354834505074018883486973869125672296284324573064649888412546337828289095331531039689775763062894541268738987016604250348 : Int) * 5559947913905277818878471892222610664088337560878626538968586031342052183530995854342946968143680417659327886899781588263465 = (5564354834505074018883486973869125672296284324573064649888412546337828289095331531039689775763062894541268738987016604250348 : Int) * 5559947913905277818878471892222610664088337560878626538968586031342052183530995854342946968143680417659327886899781588263465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G033082F03LogY ^ 2) * q11EdgeS004G033082F03LogH1)) = q11EdgeS004G033082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082F03LogY ^ 2) 0 5 q11EdgeS004G033082F03LogH1 q11EdgeS004G033082F03LogH0 q11EdgeS004G033082F03LogH1_exact hBridge32
theorem q11EdgeS004G033082F03LogP0_exact : (q11EdgeS004G033082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G033082F03LogP0 := by
  have hBridge1 : q11EdgeS004G033082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G033082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G033082F03LogP1_exact : (q11EdgeS004G033082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G033082F03LogP1 := by
  have hBridge1 : q11EdgeS004G033082F03LogP1 = N3.frac (2609996431924571927329) (1099191842898802365952801) := rfl
  have hBridge2 : q11EdgeS004G033082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G033082F03LogY = N3.frac (-51088124177) (1048423503599) := rfl
  have hInt4 : (1048423503599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1048423503599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1099191842898802365952801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51088124177 : Int) * (-51088124177 : Int) * (1099191842898802365952801 : Int) = (2609996431924571927329 : Int) * 1048423503599 * 1048423503599 := rfl
  have hBridge8 : (q11EdgeS004G033082F03LogY * q11EdgeS004G033082F03LogY) = N3.frac (2609996431924571927329) (1099191842898802365952801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082F03LogY ^ 2) = (q11EdgeS004G033082F03LogY * q11EdgeS004G033082F03LogY) := pow_two q11EdgeS004G033082F03LogY
  have hBridge10 : (q11EdgeS004G033082F03LogY ^ 2) = N3.frac (2609996431924571927329) (1099191842898802365952801) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1099191842898802365952801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1099191842898802365952801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2609996431924571927329 : Int) * (1099191842898802365952801 : Int) = (2609996431924571927329 : Int) * 1 * 1099191842898802365952801 := rfl
  have hBridge15 : (q11EdgeS004G033082F03LogP0 * (q11EdgeS004G033082F03LogY ^ 2)) = N3.frac (2609996431924571927329) (1099191842898802365952801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1099191842898802365952801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1099191842898802365952801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2609996431924571927329 : Int) * 1099191842898802365952801 = (2609996431924571927329 : Int) * 1099191842898802365952801 := rfl
  have hBridge19 : (q11EdgeS004G033082F03LogP0 * (q11EdgeS004G033082F03LogY ^ 2)) = q11EdgeS004G033082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082F03LogY ^ 2) 0 q11EdgeS004G033082F03LogP0 q11EdgeS004G033082F03LogP1 q11EdgeS004G033082F03LogP0_exact hBridge19
theorem q11EdgeS004G033082F03LogP2_exact : (q11EdgeS004G033082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G033082F03LogP2 := by
  have hBridge1 : q11EdgeS004G033082F03LogP2 = N3.frac (6812081374658996622917795974402861657074241) (1208222707495265421259080525541236810256559745601) := rfl
  have hBridge2 : q11EdgeS004G033082F03LogP1 = N3.frac (2609996431924571927329) (1099191842898802365952801) := rfl
  have hBridge3 : q11EdgeS004G033082F03LogY = N3.frac (-51088124177) (1048423503599) := rfl
  have hInt4 : (1048423503599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1048423503599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1099191842898802365952801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51088124177 : Int) * (-51088124177 : Int) * (1099191842898802365952801 : Int) = (2609996431924571927329 : Int) * 1048423503599 * 1048423503599 := rfl
  have hBridge8 : (q11EdgeS004G033082F03LogY * q11EdgeS004G033082F03LogY) = N3.frac (2609996431924571927329) (1099191842898802365952801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082F03LogY ^ 2) = (q11EdgeS004G033082F03LogY * q11EdgeS004G033082F03LogY) := pow_two q11EdgeS004G033082F03LogY
  have hBridge10 : (q11EdgeS004G033082F03LogY ^ 2) = N3.frac (2609996431924571927329) (1099191842898802365952801) := hBridge9.trans hBridge8
  have hInt11 : (1099191842898802365952801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1099191842898802365952801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1208222707495265421259080525541236810256559745601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2609996431924571927329 : Int) * (2609996431924571927329 : Int) * (1208222707495265421259080525541236810256559745601 : Int) = (6812081374658996622917795974402861657074241 : Int) * 1099191842898802365952801 * 1099191842898802365952801 := rfl
  have hBridge15 : (q11EdgeS004G033082F03LogP1 * (q11EdgeS004G033082F03LogY ^ 2)) = N3.frac (6812081374658996622917795974402861657074241) (1208222707495265421259080525541236810256559745601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1208222707495265421259080525541236810256559745601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1208222707495265421259080525541236810256559745601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6812081374658996622917795974402861657074241 : Int) * 1208222707495265421259080525541236810256559745601 = (6812081374658996622917795974402861657074241 : Int) * 1208222707495265421259080525541236810256559745601 := rfl
  have hBridge19 : (q11EdgeS004G033082F03LogP1 * (q11EdgeS004G033082F03LogY ^ 2)) = q11EdgeS004G033082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082F03LogY ^ 2) 1 q11EdgeS004G033082F03LogP1 q11EdgeS004G033082F03LogP2 q11EdgeS004G033082F03LogP1_exact hBridge19
theorem q11EdgeS004G033082F03LogP3_exact : (q11EdgeS004G033082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G033082F03LogP3 := by
  have hBridge1 : q11EdgeS004G033082F03LogP3 = N3.frac (17779508081839814233546952547378045156736966264207956668609832289) (1328068544483901432767318272950579379147092133250082717201237528533378401) := rfl
  have hBridge2 : q11EdgeS004G033082F03LogP2 = N3.frac (6812081374658996622917795974402861657074241) (1208222707495265421259080525541236810256559745601) := rfl
  have hBridge3 : q11EdgeS004G033082F03LogY = N3.frac (-51088124177) (1048423503599) := rfl
  have hInt4 : (1048423503599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1048423503599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1099191842898802365952801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51088124177 : Int) * (-51088124177 : Int) * (1099191842898802365952801 : Int) = (2609996431924571927329 : Int) * 1048423503599 * 1048423503599 := rfl
  have hBridge8 : (q11EdgeS004G033082F03LogY * q11EdgeS004G033082F03LogY) = N3.frac (2609996431924571927329) (1099191842898802365952801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082F03LogY ^ 2) = (q11EdgeS004G033082F03LogY * q11EdgeS004G033082F03LogY) := pow_two q11EdgeS004G033082F03LogY
  have hBridge10 : (q11EdgeS004G033082F03LogY ^ 2) = N3.frac (2609996431924571927329) (1099191842898802365952801) := hBridge9.trans hBridge8
  have hInt11 : (1208222707495265421259080525541236810256559745601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1099191842898802365952801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1328068544483901432767318272950579379147092133250082717201237528533378401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6812081374658996622917795974402861657074241 : Int) * (2609996431924571927329 : Int) * (1328068544483901432767318272950579379147092133250082717201237528533378401 : Int) = (17779508081839814233546952547378045156736966264207956668609832289 : Int) * 1208222707495265421259080525541236810256559745601 * 1099191842898802365952801 := rfl
  have hBridge15 : (q11EdgeS004G033082F03LogP2 * (q11EdgeS004G033082F03LogY ^ 2)) = N3.frac (17779508081839814233546952547378045156736966264207956668609832289) (1328068544483901432767318272950579379147092133250082717201237528533378401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1328068544483901432767318272950579379147092133250082717201237528533378401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1328068544483901432767318272950579379147092133250082717201237528533378401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17779508081839814233546952547378045156736966264207956668609832289 : Int) * 1328068544483901432767318272950579379147092133250082717201237528533378401 = (17779508081839814233546952547378045156736966264207956668609832289 : Int) * 1328068544483901432767318272950579379147092133250082717201237528533378401 := rfl
  have hBridge19 : (q11EdgeS004G033082F03LogP2 * (q11EdgeS004G033082F03LogY ^ 2)) = q11EdgeS004G033082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082F03LogY ^ 2) 2 q11EdgeS004G033082F03LogP2 q11EdgeS004G033082F03LogP3 q11EdgeS004G033082F03LogP2_exact hBridge19
theorem q11EdgeS004G033082F03LogP4_exact : (q11EdgeS004G033082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G033082F03LogP4 := by
  have hBridge1 : q11EdgeS004G033082F03LogP4 = N3.frac (46404452654976005117448715529740889111384142951494860734473515532552071353560185726081) (1459802110907189705159571079295766050209738482774090943841591377987042297682816448682849838851201) := rfl
  have hBridge2 : q11EdgeS004G033082F03LogP3 = N3.frac (17779508081839814233546952547378045156736966264207956668609832289) (1328068544483901432767318272950579379147092133250082717201237528533378401) := rfl
  have hBridge3 : q11EdgeS004G033082F03LogY = N3.frac (-51088124177) (1048423503599) := rfl
  have hInt4 : (1048423503599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1048423503599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1099191842898802365952801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51088124177 : Int) * (-51088124177 : Int) * (1099191842898802365952801 : Int) = (2609996431924571927329 : Int) * 1048423503599 * 1048423503599 := rfl
  have hBridge8 : (q11EdgeS004G033082F03LogY * q11EdgeS004G033082F03LogY) = N3.frac (2609996431924571927329) (1099191842898802365952801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082F03LogY ^ 2) = (q11EdgeS004G033082F03LogY * q11EdgeS004G033082F03LogY) := pow_two q11EdgeS004G033082F03LogY
  have hBridge10 : (q11EdgeS004G033082F03LogY ^ 2) = N3.frac (2609996431924571927329) (1099191842898802365952801) := hBridge9.trans hBridge8
  have hInt11 : (1328068544483901432767318272950579379147092133250082717201237528533378401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1099191842898802365952801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1459802110907189705159571079295766050209738482774090943841591377987042297682816448682849838851201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17779508081839814233546952547378045156736966264207956668609832289 : Int) * (2609996431924571927329 : Int) * (1459802110907189705159571079295766050209738482774090943841591377987042297682816448682849838851201 : Int) = (46404452654976005117448715529740889111384142951494860734473515532552071353560185726081 : Int) * 1328068544483901432767318272950579379147092133250082717201237528533378401 * 1099191842898802365952801 := rfl
  have hBridge15 : (q11EdgeS004G033082F03LogP3 * (q11EdgeS004G033082F03LogY ^ 2)) = N3.frac (46404452654976005117448715529740889111384142951494860734473515532552071353560185726081) (1459802110907189705159571079295766050209738482774090943841591377987042297682816448682849838851201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1459802110907189705159571079295766050209738482774090943841591377987042297682816448682849838851201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1459802110907189705159571079295766050209738482774090943841591377987042297682816448682849838851201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (46404452654976005117448715529740889111384142951494860734473515532552071353560185726081 : Int) * 1459802110907189705159571079295766050209738482774090943841591377987042297682816448682849838851201 = (46404452654976005117448715529740889111384142951494860734473515532552071353560185726081 : Int) * 1459802110907189705159571079295766050209738482774090943841591377987042297682816448682849838851201 := rfl
  have hBridge19 : (q11EdgeS004G033082F03LogP3 * (q11EdgeS004G033082F03LogY ^ 2)) = q11EdgeS004G033082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082F03LogY ^ 2) 3 q11EdgeS004G033082F03LogP3 q11EdgeS004G033082F03LogP4 q11EdgeS004G033082F03LogP3_exact hBridge19
theorem q11EdgeS004G033082F03LogP5_exact : (q11EdgeS004G033082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G033082F03LogP5 := by
  have hBridge1 : q11EdgeS004G033082F03LogP5 = N3.frac (121115455854900101975037379471846520860127361639085899835370368154894593322487310338180824319472905431967649) (1604602572555635734164061152156597594253488473558045177191511120156436416603462007025381520387786556323038351197628164001) := rfl
  have hBridge2 : q11EdgeS004G033082F03LogP4 = N3.frac (46404452654976005117448715529740889111384142951494860734473515532552071353560185726081) (1459802110907189705159571079295766050209738482774090943841591377987042297682816448682849838851201) := rfl
  have hBridge3 : q11EdgeS004G033082F03LogY = N3.frac (-51088124177) (1048423503599) := rfl
  have hInt4 : (1048423503599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1048423503599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1099191842898802365952801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51088124177 : Int) * (-51088124177 : Int) * (1099191842898802365952801 : Int) = (2609996431924571927329 : Int) * 1048423503599 * 1048423503599 := rfl
  have hBridge8 : (q11EdgeS004G033082F03LogY * q11EdgeS004G033082F03LogY) = N3.frac (2609996431924571927329) (1099191842898802365952801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082F03LogY ^ 2) = (q11EdgeS004G033082F03LogY * q11EdgeS004G033082F03LogY) := pow_two q11EdgeS004G033082F03LogY
  have hBridge10 : (q11EdgeS004G033082F03LogY ^ 2) = N3.frac (2609996431924571927329) (1099191842898802365952801) := hBridge9.trans hBridge8
  have hInt11 : (1459802110907189705159571079295766050209738482774090943841591377987042297682816448682849838851201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1099191842898802365952801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1604602572555635734164061152156597594253488473558045177191511120156436416603462007025381520387786556323038351197628164001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (46404452654976005117448715529740889111384142951494860734473515532552071353560185726081 : Int) * (2609996431924571927329 : Int) * (1604602572555635734164061152156597594253488473558045177191511120156436416603462007025381520387786556323038351197628164001 : Int) = (121115455854900101975037379471846520860127361639085899835370368154894593322487310338180824319472905431967649 : Int) * 1459802110907189705159571079295766050209738482774090943841591377987042297682816448682849838851201 * 1099191842898802365952801 := rfl
  have hBridge15 : (q11EdgeS004G033082F03LogP4 * (q11EdgeS004G033082F03LogY ^ 2)) = N3.frac (121115455854900101975037379471846520860127361639085899835370368154894593322487310338180824319472905431967649) (1604602572555635734164061152156597594253488473558045177191511120156436416603462007025381520387786556323038351197628164001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1604602572555635734164061152156597594253488473558045177191511120156436416603462007025381520387786556323038351197628164001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1604602572555635734164061152156597594253488473558045177191511120156436416603462007025381520387786556323038351197628164001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (121115455854900101975037379471846520860127361639085899835370368154894593322487310338180824319472905431967649 : Int) * 1604602572555635734164061152156597594253488473558045177191511120156436416603462007025381520387786556323038351197628164001 = (121115455854900101975037379471846520860127361639085899835370368154894593322487310338180824319472905431967649 : Int) * 1604602572555635734164061152156597594253488473558045177191511120156436416603462007025381520387786556323038351197628164001 := rfl
  have hBridge19 : (q11EdgeS004G033082F03LogP4 * (q11EdgeS004G033082F03LogY ^ 2)) = q11EdgeS004G033082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082F03LogY ^ 2) 4 q11EdgeS004G033082F03LogP4 q11EdgeS004G033082F03LogP5 q11EdgeS004G033082F03LogP4_exact hBridge19
theorem q11EdgeS004G033082F03LogP6_exact : (q11EdgeS004G033082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G033082F03LogP6 := by
  have hBridge1 : q11EdgeS004G033082F03LogP6 = N3.frac (316110907632207270465479016164931033809802141969591666251797579356007568842395491778455100661979478495401096198090401524706979521) (1763766058847588478743773135718404526790487008080340166172882536059389928515891995090735747426066388455186084234919800312613320096157974653316801) := rfl
  have hBridge2 : q11EdgeS004G033082F03LogP5 = N3.frac (121115455854900101975037379471846520860127361639085899835370368154894593322487310338180824319472905431967649) (1604602572555635734164061152156597594253488473558045177191511120156436416603462007025381520387786556323038351197628164001) := rfl
  have hBridge3 : q11EdgeS004G033082F03LogY = N3.frac (-51088124177) (1048423503599) := rfl
  have hInt4 : (1048423503599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1048423503599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1099191842898802365952801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51088124177 : Int) * (-51088124177 : Int) * (1099191842898802365952801 : Int) = (2609996431924571927329 : Int) * 1048423503599 * 1048423503599 := rfl
  have hBridge8 : (q11EdgeS004G033082F03LogY * q11EdgeS004G033082F03LogY) = N3.frac (2609996431924571927329) (1099191842898802365952801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082F03LogY ^ 2) = (q11EdgeS004G033082F03LogY * q11EdgeS004G033082F03LogY) := pow_two q11EdgeS004G033082F03LogY
  have hBridge10 : (q11EdgeS004G033082F03LogY ^ 2) = N3.frac (2609996431924571927329) (1099191842898802365952801) := hBridge9.trans hBridge8
  have hInt11 : (1604602572555635734164061152156597594253488473558045177191511120156436416603462007025381520387786556323038351197628164001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1099191842898802365952801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1763766058847588478743773135718404526790487008080340166172882536059389928515891995090735747426066388455186084234919800312613320096157974653316801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (121115455854900101975037379471846520860127361639085899835370368154894593322487310338180824319472905431967649 : Int) * (2609996431924571927329 : Int) * (1763766058847588478743773135718404526790487008080340166172882536059389928515891995090735747426066388455186084234919800312613320096157974653316801 : Int) = (316110907632207270465479016164931033809802141969591666251797579356007568842395491778455100661979478495401096198090401524706979521 : Int) * 1604602572555635734164061152156597594253488473558045177191511120156436416603462007025381520387786556323038351197628164001 * 1099191842898802365952801 := rfl
  have hBridge15 : (q11EdgeS004G033082F03LogP5 * (q11EdgeS004G033082F03LogY ^ 2)) = N3.frac (316110907632207270465479016164931033809802141969591666251797579356007568842395491778455100661979478495401096198090401524706979521) (1763766058847588478743773135718404526790487008080340166172882536059389928515891995090735747426066388455186084234919800312613320096157974653316801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1763766058847588478743773135718404526790487008080340166172882536059389928515891995090735747426066388455186084234919800312613320096157974653316801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1763766058847588478743773135718404526790487008080340166172882536059389928515891995090735747426066388455186084234919800312613320096157974653316801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (316110907632207270465479016164931033809802141969591666251797579356007568842395491778455100661979478495401096198090401524706979521 : Int) * 1763766058847588478743773135718404526790487008080340166172882536059389928515891995090735747426066388455186084234919800312613320096157974653316801 = (316110907632207270465479016164931033809802141969591666251797579356007568842395491778455100661979478495401096198090401524706979521 : Int) * 1763766058847588478743773135718404526790487008080340166172882536059389928515891995090735747426066388455186084234919800312613320096157974653316801 := rfl
  have hBridge19 : (q11EdgeS004G033082F03LogP5 * (q11EdgeS004G033082F03LogY ^ 2)) = q11EdgeS004G033082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082F03LogY ^ 2) 5 q11EdgeS004G033082F03LogP5 q11EdgeS004G033082F03LogP6 q11EdgeS004G033082F03LogP5_exact hBridge19
def q11EdgeS004G033082F03LogPositive : QI := ⟨((3703376845149 : Rat) / 1099511627776), ((3703376845151 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G033082F03LogPositive_exact : logPos q11EdgeS004G033082F03LogArgument q11EdgeS004G033082F03LogK = q11EdgeS004G033082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G033082F03LogArgument q11EdgeS004G033082F03LogK q11EdgeS004G033082F03LogDown q11EdgeS004G033082F03LogUp q11EdgeS004G033082F03LogY q11EdgeS004G033082F03LogH0 q11EdgeS004G033082F03LogP6 q11EdgeS004G033082F03LogPositive
    q11EdgeS004G033082F03LogDown_exact q11EdgeS004G033082F03LogUp_exact q11EdgeS004G033082F03LogY_exact q11EdgeS004G033082F03LogH0_exact q11EdgeS004G033082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082F03LogDown = N3.frac (498667689711) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G033082F03LogUp = N3.frac (997335379423) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G033082F03LogY = N3.frac (-51088124177) (1048423503599) := rfl
  have hBridge7 : q11EdgeS004G033082F03LogH0 = N3.frac (5564354834505074018883486973869125672296284324573064649888412546337828289095331531039689775763062894541268738987016604250348) (5559947913905277818878471892222610664088337560878626538968586031342052183530995854342946968143680417659327886899781588263465) := rfl
  have hBridge8 : q11EdgeS004G033082F03LogP6 = N3.frac (316110907632207270465479016164931033809802141969591666251797579356007568842395491778455100661979478495401096198090401524706979521) (1763766058847588478743773135718404526790487008080340166172882536059389928515891995090735747426066388455186084234919800312613320096157974653316801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (498667689711 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 498667689710 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G033082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1048423503599 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1048423503598 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-51088124177 : Int) * 1 < (0 : Int) * 1048423503599 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51088124176 rfl
  have hBridge16 : q11EdgeS004G033082F03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G033082F03LogY) = N3.frac (51088124177) (1048423503599) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-51088124177) (1048423503599))
  have hInt18 : (1048423503599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5559947913905277818878471892222610664088337560878626538968586031342052183530995854342946968143680417659327886899781588263465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5829180071724522581486028446039272591689994954811759592780508270778685174240254840623776740435852064712960173986994226955054833587710535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-51088124177 : Int) * (5564354834505074018883486973869125672296284324573064649888412546337828289095331531039689775763062894541268738987016604250348 : Int) * (5829180071724522581486028446039272591689994954811759592780508270778685174240254840623776740435852064712960173986994226955054833587710535 : Int) = (-284272450750085505813296025415787846492691182309487299342948249360711738225805752248739201179740642086185392788496905468702644619463596 : Int) * 1048423503599 * 5559947913905277818878471892222610664088337560878626538968586031342052183530995854342946968143680417659327886899781588263465 := rfl
  have hBridge22 : (q11EdgeS004G033082F03LogY * q11EdgeS004G033082F03LogH0) = N3.frac (-284272450750085505813296025415787846492691182309487299342948249360711738225805752248739201179740642086185392788496905468702644619463596) (5829180071724522581486028446039272591689994954811759592780508270778685174240254840623776740435852064712960173986994226955054833587710535) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5829180071724522581486028446039272591689994954811759592780508270778685174240254840623776740435852064712960173986994226955054833587710535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5829180071724522581486028446039272591689994954811759592780508270778685174240254840623776740435852064712960173986994226955054833587710535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-284272450750085505813296025415787846492691182309487299342948249360711738225805752248739201179740642086185392788496905468702644619463596 : Int) * (5829180071724522581486028446039272591689994954811759592780508270778685174240254840623776740435852064712960173986994226955054833587710535 : Int) = (-568544901500171011626592050831575692985382364618974598685896498721423476451611504497478402359481284172370785576993810937405289238927192 : Int) * 1 * 5829180071724522581486028446039272591689994954811759592780508270778685174240254840623776740435852064712960173986994226955054833587710535 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G033082F03LogY * q11EdgeS004G033082F03LogH0)) = N3.frac (-568544901500171011626592050831575692985382364618974598685896498721423476451611504497478402359481284172370785576993810937405289238927192) (5829180071724522581486028446039272591689994954811759592780508270778685174240254840623776740435852064712960173986994226955054833587710535) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1048423503599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1763766058847588478743773135718404526790487008080340166172882536059389928515891995090735747426066388455186084234919800312613320096157974653316801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1849173790945988725236693169154704203844064047635081260290699371600466043997125643843707280223110469202958719635084156424527512526929619365014237890510666799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (51088124177 : Int) * (316110907632207270465479016164931033809802141969591666251797579356007568842395491778455100661979478495401096198090401524706979521 : Int) * (1849173790945988725236693169154704203844064047635081260290699371600466043997125643843707280223110469202958719635084156424527512526929619365014237890510666799 : Int) = (16149513302818382078142616569621786967916157228743082403456174883607726367972177026122696755838242499998752325989965023366020303307443979217 : Int) * 1048423503599 * 1763766058847588478743773135718404526790487008080340166172882536059389928515891995090735747426066388455186084234919800312613320096157974653316801 := rfl
  have hBridge32 : ((-q11EdgeS004G033082F03LogY) * q11EdgeS004G033082F03LogP6) = N3.frac (16149513302818382078142616569621786967916157228743082403456174883607726367972177026122696755838242499998752325989965023366020303307443979217) (1849173790945988725236693169154704203844064047635081260290699371600466043997125643843707280223110469202958719635084156424527512526929619365014237890510666799) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1048423503599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1048423503599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1099191842898802365952801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-51088124177 : Int) * (-51088124177 : Int) * (1099191842898802365952801 : Int) = (2609996431924571927329 : Int) * 1048423503599 * 1048423503599 := rfl
  have hBridge37 : (q11EdgeS004G033082F03LogY * q11EdgeS004G033082F03LogY) = N3.frac (2609996431924571927329) (1099191842898802365952801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G033082F03LogY ^ 2) = (q11EdgeS004G033082F03LogY * q11EdgeS004G033082F03LogY) := pow_two q11EdgeS004G033082F03LogY
  have hBridge39 : (q11EdgeS004G033082F03LogY ^ 2) = N3.frac (2609996431924571927329) (1099191842898802365952801) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099191842898802365952801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099191842898802365952801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1099191842898802365952801 - (2609996431924571927329 : Int) * 1) * (1099191842898802365952801 : Int) = (1096581846466877794025472 : Int) * 1 * 1099191842898802365952801 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G033082F03LogY ^ 2)) = N3.frac (1096581846466877794025472) (1099191842898802365952801) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1849173790945988725236693169154704203844064047635081260290699371600466043997125643843707280223110469202958719635084156424527512526929619365014237890510666799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1099191842898802365952801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1844782985985455731237697619018933959306289947713871816620095119138073770224652988076400393727419261624652057526999544709665096499319617947305675847765065728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1096581846466877794025472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (16149513302818382078142616569621786967916157228743082403456174883607726367972177026122696755838242499998752325989965023366020303307443979217 : Int) * 1099191842898802365952801 * (1844782985985455731237697619018933959306289947713871816620095119138073770224652988076400393727419261624652057526999544709665096499319617947305675847765065728 : Int) = (16149513302818382078142616569621786967916157228743082403456174883607726367972177026122696755838242499998752325989965023366020303307443979217 : Int) * 1849173790945988725236693169154704203844064047635081260290699371600466043997125643843707280223110469202958719635084156424527512526929619365014237890510666799 * (1096581846466877794025472 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G033082F03LogY) * q11EdgeS004G033082F03LogP6) / ((1 : Rat) - (q11EdgeS004G033082F03LogY ^ 2))) = N3.frac (16149513302818382078142616569621786967916157228743082403456174883607726367972177026122696755838242499998752325989965023366020303307443979217) (1844782985985455731237697619018933959306289947713871816620095119138073770224652988076400393727419261624652057526999544709665096499319617947305675847765065728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1844782985985455731237697619018933959306289947713871816620095119138073770224652988076400393727419261624652057526999544709665096499319617947305675847765065728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (922391492992727865618848809509466979653144973856935908310047559569036885112326494038200196863709630812326028763499772354832548249659808973652837923882532864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (16149513302818382078142616569621786967916157228743082403456174883607726367972177026122696755838242499998752325989965023366020303307443979217 : Int) * (922391492992727865618848809509466979653144973856935908310047559569036885112326494038200196863709630812326028763499772354832548249659808973652837923882532864 : Int) = (16149513302818382078142616569621786967916157228743082403456174883607726367972177026122696755838242499998752325989965023366020303307443979217 : Int) * 1 * 1844782985985455731237697619018933959306289947713871816620095119138073770224652988076400393727419261624652057526999544709665096499319617947305675847765065728 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G033082F03LogY) * q11EdgeS004G033082F03LogP6) / ((1 : Rat) - (q11EdgeS004G033082F03LogY ^ 2)))) = N3.frac (16149513302818382078142616569621786967916157228743082403456174883607726367972177026122696755838242499998752325989965023366020303307443979217) (922391492992727865618848809509466979653144973856935908310047559569036885112326494038200196863709630812326028763499772354832548249659808973652837923882532864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS004G033082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS004G033082F03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G033082F03LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G033082F03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((997335379423 : Int) * 549755813888 - (498667689711 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G033082F03LogUp - q11EdgeS004G033082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (997335379422 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (498667689711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (997335379422 : Int) = (1 : Int) * 1099511627776 * (498667689711 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G033082F03LogUp - q11EdgeS004G033082F03LogDown) / q11EdgeS004G033082F03LogDown) = N3.frac (1) (997335379422) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (5829180071724522581486028446039272591689994954811759592780508270778685174240254840623776740435852064712960173986994226955054833587710535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (922391492992727865618848809509466979653144973856935908310047559569036885112326494038200196863709630812326028763499772354832548249659808973652837923882532864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (355120724802200228263256791661144787166460814934920324699368310434079200768245700204707075792528207862745521073947412356610531076119026454856342600694775152640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-568544901500171011626592050831575692985382364618974598685896498721423476451611504497478402359481284172370785576993810937405289238927192 : Int) * 922391492992727865618848809509466979653144973856935908310047559569036885112326494038200196863709630812326028763499772354832548249659808973652837923882532864 - (16149513302818382078142616569621786967916157228743082403456174883607726367972177026122696755838242499998752325989965023366020303307443979217 : Int) * 5829180071724522581486028446039272591689994954811759592780508270778685174240254840623776740435852064712960173986994226955054833587710535) * (355120724802200228263256791661144787166460814934920324699368310434079200768245700204707075792528207862745521073947412356610531076119026454856342600694775152640 : Int) = (-34636445438132599921007337254621495248294841649584579355810740149473190484413710306622073589369820918293124611505270483907834327031687059193165987536398744913 : Int) * 5829180071724522581486028446039272591689994954811759592780508270778685174240254840623776740435852064712960173986994226955054833587710535 * 922391492992727865618848809509466979653144973856935908310047559569036885112326494038200196863709630812326028763499772354832548249659808973652837923882532864 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G033082F03LogY * q11EdgeS004G033082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G033082F03LogY) * q11EdgeS004G033082F03LogP6) / ((1 : Rat) - (q11EdgeS004G033082F03LogY ^ 2))))) = N3.frac (-34636445438132599921007337254621495248294841649584579355810740149473190484413710306622073589369820918293124611505270483907834327031687059193165987536398744913) (355120724802200228263256791661144787166460814934920324699368310434079200768245700204707075792528207862745521073947412356610531076119026454856342600694775152640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G033082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (355120724802200228263256791661144787166460814934920324699368310434079200768245700204707075792528207862745521073947412356610531076119026454856342600694775152640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (6773390289348606648697982629034896605805603312204748624789587219888290419926561359495297923899234921698484822730015036709032651445751694771887638105292800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-34636445438132599921007337254621495248294841649584579355810740149473190484413710306622073589369820918293124611505270483907834327031687059193165987536398744913 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 355120724802200228263256791661144787166460814934920324699368310434079200768245700204707075792528207862745521073947412356610531076119026454856342600694775152640) * (6773390289348606648697982629034896605805603312204748624789587219888290419926561359495297923899234921698484822730015036709032651445751694771887638105292800000000000000000000 : Int) = (22814144140951424614104136299333865974931713045986700289004257207954581442140158294520675688092017360816358367551965647829299455444021614882335684686995795119750967714333363 : Int) * 355120724802200228263256791661144787166460814934920324699368310434079200768245700204707075792528207862745521073947412356610531076119026454856342600694775152640 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G033082F03LogY * q11EdgeS004G033082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G033082F03LogY) * q11EdgeS004G033082F03LogP6) / ((1 : Rat) - (q11EdgeS004G033082F03LogY ^ 2))))) + ((q11EdgeS004G033082F03LogK : Rat) * L2.lo)) = N3.frac (22814144140951424614104136299333865974931713045986700289004257207954581442140158294520675688092017360816358367551965647829299455444021614882335684686995795119750967714333363) (6773390289348606648697982629034896605805603312204748624789587219888290419926561359495297923899234921698484822730015036709032651445751694771887638105292800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (5829180071724522581486028446039272591689994954811759592780508270778685174240254840623776740435852064712960173986994226955054833587710535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (922391492992727865618848809509466979653144973856935908310047559569036885112326494038200196863709630812326028763499772354832548249659808973652837923882532864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (355120724802200228263256791661144787166460814934920324699368310434079200768245700204707075792528207862745521073947412356610531076119026454856342600694775152640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-568544901500171011626592050831575692985382364618974598685896498721423476451611504497478402359481284172370785576993810937405289238927192 : Int) * 922391492992727865618848809509466979653144973856935908310047559569036885112326494038200196863709630812326028763499772354832548249659808973652837923882532864 + (16149513302818382078142616569621786967916157228743082403456174883607726367972177026122696755838242499998752325989965023366020303307443979217 : Int) * 5829180071724522581486028446039272591689994954811759592780508270778685174240254840623776740435852064712960173986994226955054833587710535) * (355120724802200228263256791661144787166460814934920324699368310434079200768245700204707075792528207862745521073947412356610531076119026454856342600694775152640 : Int) = (-34636445438132587485882094084467295078480083040808614060369674017299739823159049928672770250793510803816622616058545484868543314758619067357532440804534747823 : Int) * 5829180071724522581486028446039272591689994954811759592780508270778685174240254840623776740435852064712960173986994226955054833587710535 * 922391492992727865618848809509466979653144973856935908310047559569036885112326494038200196863709630812326028763499772354832548249659808973652837923882532864 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G033082F03LogY * q11EdgeS004G033082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G033082F03LogY) * q11EdgeS004G033082F03LogP6) / ((1 : Rat) - (q11EdgeS004G033082F03LogY ^ 2))))) = N3.frac (-34636445438132587485882094084467295078480083040808614060369674017299739823159049928672770250793510803816622616058545484868543314758619067357532440804534747823) (355120724802200228263256791661144787166460814934920324699368310434079200768245700204707075792528207862745521073947412356610531076119026454856342600694775152640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (355120724802200228263256791661144787166460814934920324699368310434079200768245700204707075792528207862745521073947412356610531076119026454856342600694775152640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (997335379422 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (13152619437118526972713214505968325450609659812404456470346974460521451880305396303878039844167711402323908187923978235430019669485889868698383059284991672320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-34636445438132587485882094084467295078480083040808614060369674017299739823159049928672770250793510803816622616058545484868543314758619067357532440804534747823 : Int) * 997335379422 + (1 : Int) * 355120724802200228263256791661144787166460814934920324699368310434079200768245700204707075792528207862745521073947412356610531076119026454856342600694775152640) * (13152619437118526972713214505968325450609659812404456470346974460521451880305396303878039844167711402323908187923978235430019669485889868698383059284991672320 : Int) = (-1282831312510241406330486508776512631018385626228895071035217750942120241296655134989991612613917453196736164497266957606028558582967646288819389971347060989 : Int) * 355120724802200228263256791661144787166460814934920324699368310434079200768245700204707075792528207862745521073947412356610531076119026454856342600694775152640 * 997335379422 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G033082F03LogY * q11EdgeS004G033082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G033082F03LogY) * q11EdgeS004G033082F03LogP6) / ((1 : Rat) - (q11EdgeS004G033082F03LogY ^ 2))))) + ((q11EdgeS004G033082F03LogUp - q11EdgeS004G033082F03LogDown) / q11EdgeS004G033082F03LogDown)) = N3.frac (-1282831312510241406330486508776512631018385626228895071035217750942120241296655134989991612613917453196736164497266957606028558582967646288819389971347060989) (13152619437118526972713214505968325450609659812404456470346974460521451880305396303878039844167711402323908187923978235430019669485889868698383059284991672320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G033082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (13152619437118526972713214505968325450609659812404456470346974460521451880305396303878039844167711402323908187923978235430019669485889868698383059284991672320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (250866307012911357359184541816107281696503826377953652769984711847714459997280050351677700885156848951795734175185742100334542646138951658218060670566400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1282831312510241406330486508776512631018385626228895071035217750942120241296655134989991612613917453196736164497266957606028558582967646288819389971347060989 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 13152619437118526972713214505968325450609659812404456470346974460521451880305396303878039844167711402323908187923978235430019669485889868698383059284991672320) * (250866307012911357359184541816107281696503826377953652769984711847714459997280050351677700885156848951795734175185742100334542646138951658218060670566400000000000000000000 : Int) = (844968301516970975494245420634080426095054422057213711551976073408564606494606014114541158018093842393220599937262499932728213656563100541800814211109435733977905025556151 : Int) * 13152619437118526972713214505968325450609659812404456470346974460521451880305396303878039844167711402323908187923978235430019669485889868698383059284991672320 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G033082F03LogY * q11EdgeS004G033082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G033082F03LogY) * q11EdgeS004G033082F03LogP6) / ((1 : Rat) - (q11EdgeS004G033082F03LogY ^ 2))))) + ((q11EdgeS004G033082F03LogUp - q11EdgeS004G033082F03LogDown) / q11EdgeS004G033082F03LogDown)) + ((q11EdgeS004G033082F03LogK : Rat) * L2.hi)) = N3.frac (844968301516970975494245420634080426095054422057213711551976073408564606494606014114541158018093842393220599937262499932728213656563100541800814211109435733977905025556151) (250866307012911357359184541816107281696503826377953652769984711847714459997280050351677700885156848951795734175185742100334542646138951658218060670566400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (6773390289348606648697982629034896605805603312204748624789587219888290419926561359495297923899234921698484822730015036709032651445751694771887638105292800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3703376845149 : Int) * 6773390289348606648697982629034896605805603312204748624789587219888290419926561359495297923899234921698484822730015036709032651445751694771887638105292800000000000000000000 ≤ (22814144140951424614104136299333865974931713045986700289004257207954581442140158294520675688092017360816358367551965647829299455444021614882335684686995795119750967714333363 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3078909885690893219087563944425549697565129200262624576056053369577795751071287191644755168302941500278237676398641058208125523871856957157938208480156159337898118834290688 rfl
  have hInt115 : (22814144140951424614104136299333865974931713045986700289004257207954581442140158294520675688092017360816358367551965647829299455444021614882335684686995795119750967714333363 : Int) * 1099511627776 < ((3703376845149 : Int)+1) * 6773390289348606648697982629034896605805603312204748624789587219888290419926561359495297923899234921698484822730015036709032651445751694771887638105292800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3694480403657713429610418684609346908240474111942124048733533850310494668855274167850542755596293421420247146331373978500907127573894737613949429625136640662101881165709311 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G033082F03LogY * q11EdgeS004G033082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G033082F03LogY) * q11EdgeS004G033082F03LogP6) / ((1 : Rat) - (q11EdgeS004G033082F03LogY ^ 2))))) + ((q11EdgeS004G033082F03LogK : Rat) * L2.lo))) = N3.frac (3703376845149) 1099511627776 := root129_rdn_cert (3703376845149 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (250866307012911357359184541816107281696503826377953652769984711847714459997280050351677700885156848951795734175185742100334542646138951658218060670566400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3703376845151 : Int)-1) * 250866307012911357359184541816107281696503826377953652769984711847714459997280050351677700885156848951795734175185742100334542646138951658218060670566400000000000000000000 < (844968301516970975494245420634080426095054422057213711551976073408564606494606014114541158018093842393220599937262499932728213656563100541800814211109435733977905025556151 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 139744421163304714627951013532274582944616483395206926535135083782289490449068050144860976476006847147363783638615389702204081832998166705601091145947666267574465699250175 rfl
  have hInt119 : (844968301516970975494245420634080426095054422057213711551976073408564606494606014114541158018093842393220599937262499932728213656563100541800814211109435733977905025556151 : Int) * 1099511627776 ≤ (3703376845151 : Int) * 250866307012911357359184541816107281696503826377953652769984711847714459997280050351677700885156848951795734175185742100334542646138951658218060670566400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 111121885849606642731233528283832698751887342982746726234849628065424969548212000206816724409150001804431950536570352398130460813140784952616969524618733732425534300749824 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G033082F03LogY * q11EdgeS004G033082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G033082F03LogY) * q11EdgeS004G033082F03LogP6) / ((1 : Rat) - (q11EdgeS004G033082F03LogY ^ 2))))) + ((q11EdgeS004G033082F03LogUp - q11EdgeS004G033082F03LogDown) / q11EdgeS004G033082F03LogDown)) + ((q11EdgeS004G033082F03LogK : Rat) * L2.hi))) = N3.frac (3703376845151) 1099511627776 := root129_rup_cert (3703376845151 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G033082F03LogPositive.lo = N3.frac (3703376845149) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G033082F03LogPositive.hi = N3.frac (3703376845151) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3703376845149 : Int) * 1099511627776 = (3703376845149 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G033082F03LogY * q11EdgeS004G033082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G033082F03LogY) * q11EdgeS004G033082F03LogP6) / ((1 : Rat) - (q11EdgeS004G033082F03LogY ^ 2))))) + ((q11EdgeS004G033082F03LogK : Rat) * L2.lo))) = q11EdgeS004G033082F03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3703376845151 : Int) * 1099511627776 = (3703376845151 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G033082F03LogY * q11EdgeS004G033082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G033082F03LogY) * q11EdgeS004G033082F03LogP6) / ((1 : Rat) - (q11EdgeS004G033082F03LogY ^ 2))))) + ((q11EdgeS004G033082F03LogUp - q11EdgeS004G033082F03LogDown) / q11EdgeS004G033082F03LogDown)) + ((q11EdgeS004G033082F03LogK : Rat) * L2.hi))) = q11EdgeS004G033082F03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G033082F03LogValue : QI := ⟨((3703376845149 : Rat) / 1099511627776), ((3703376845151 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G033082F03LogValue_exact : logI q11EdgeS004G033082F03LogArgument = q11EdgeS004G033082F03LogValue := by
  refine q11LogI082_exact q11EdgeS004G033082F03LogArgument q11EdgeS004G033082F03LogK q11EdgeS004G033082F03LogPositive q11EdgeS004G033082F03LogValue q11EdgeS004G033082F03LogK_exact q11EdgeS004G033082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082F03LogArgument = N3.frac (4878041142466219112826882289090950164845561) (168056022940427598817413414601914025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (168056022940427598817413414601914025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 168056022940427598817413414601914024999999 rfl
  have hInt7 : (0 : Int) * 168056022940427598817413414601914025000000 < (4878041142466219112826882289090950164845561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4878041142466219112826882289090950164845560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G033082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G033082F03LogPositive.lo = N3.frac (3703376845149) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G033082F03LogPositive.hi = N3.frac (3703376845151) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G033082F03LogValue.lo = N3.frac (3703376845149) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G033082F03LogValue.hi = N3.frac (3703376845151) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3703376845149 : Int) * 1099511627776 = (3703376845149 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G033082F03LogPositive.lo = q11EdgeS004G033082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3703376845151 : Int) * 1099511627776 = (3703376845151 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G033082F03LogPositive.hi = q11EdgeS004G033082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G033082F03AtanMagnitude : Rat := ((2172175836597274534581 : Rat) / 399616412787500000000)
def q11EdgeS004G033082F03AtanReduced : Rat := ((399616412787500000000 : Rat) / 2172175836597274534581)
def q11EdgeS004G033082F03AtanRatio : Rat := ((-573710185447274534581 : Rat) / 9088319759176598138324)
def q11EdgeS004G033082F03AtanDown : Rat := ((-34703940695 : Rat) / 549755813888)
def q11EdgeS004G033082F03AtanUp : Rat := ((-69407881389 : Rat) / 1099511627776)
def q11EdgeS004G033082F03AtanIndex : Nat := 1
theorem q11EdgeS004G033082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G033082F03AtanArgument = q11EdgeS004G033082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS004G033082F03AtanArgument = N3.frac (2172175836597274534581) (399616412787500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (399616412787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399616412787499999999 rfl
  have hInt5 : (0 : Int) * 399616412787500000000 ≤ (2172175836597274534581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2172175836597274534581 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G033082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G033082F03AtanMagnitude = N3.frac (2172175836597274534581) (399616412787500000000) := rfl
  have hInt8 : (399616412787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (399616412787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2172175836597274534581 : Int) * 399616412787500000000 = (2172175836597274534581 : Int) * 399616412787500000000 := rfl
  have hBridge11 : q11EdgeS004G033082F03AtanArgument = q11EdgeS004G033082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G033082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS004G033082F03AtanMagnitude = q11EdgeS004G033082F03AtanReduced := by
  have hBridge1 : q11EdgeS004G033082F03AtanMagnitude = N3.frac (2172175836597274534581) (399616412787500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (399616412787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399616412787499999999 rfl
  have hInt5 : (1 : Int) * 399616412787500000000 < (2172175836597274534581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1772559423809774534580 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G033082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (399616412787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2172175836597274534581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2172175836597274534581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 399616412787500000000 * (2172175836597274534581 : Int) = (399616412787500000000 : Int) * 1 * (2172175836597274534581 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G033082F03AtanMagnitude) = N3.frac (399616412787500000000) (2172175836597274534581) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G033082F03AtanReduced = N3.frac (399616412787500000000) (2172175836597274534581) := rfl
  have hInt14 : (2172175836597274534581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2172175836597274534581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (399616412787500000000 : Int) * 2172175836597274534581 = (399616412787500000000 : Int) * 2172175836597274534581 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G033082F03AtanMagnitude) = q11EdgeS004G033082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G033082F03AtanIndex_exact : atIdx q11EdgeS004G033082F03AtanReduced = q11EdgeS004G033082F03AtanIndex := by
  have hBridge1 : q11EdgeS004G033082F03AtanReduced = N3.frac (399616412787500000000) (2172175836597274534581) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2172175836597274534581 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2172175836597274534580 rfl
  have hInt12 : (1 : Int) * 2172175836597274534581 ≤ (399616412787500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1024755465702725465419 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G033082F03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (2172175836597274534581 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2172175836597274534580 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (399616412787500000000 : Int) * 8 < (3 : Int) * 2172175836597274534581 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3319596207491823603742 rfl
  have hBridge25 : q11EdgeS004G033082F03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G033082F03AtanIndex]
theorem q11EdgeS004G033082F03AtanRatio_exact : (q11EdgeS004G033082F03AtanReduced - (q11EdgeS004G033082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS004G033082F03AtanReduced * ((q11EdgeS004G033082F03AtanIndex : Rat) / 4)) = q11EdgeS004G033082F03AtanRatio := by
  have hBridge1 : q11EdgeS004G033082F03AtanReduced = N3.frac (399616412787500000000) (2172175836597274534581) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G033082F03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G033082F03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G033082F03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G033082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2172175836597274534581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8688703346389098138324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((399616412787500000000 : Int) * 4 - (1 : Int) * 2172175836597274534581) * (8688703346389098138324 : Int) = (-573710185447274534581 : Int) * 2172175836597274534581 * 4 := rfl
  have hBridge16 : (q11EdgeS004G033082F03AtanReduced - ((q11EdgeS004G033082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-573710185447274534581) (8688703346389098138324) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2172175836597274534581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2172175836597274534581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (399616412787500000000 : Int) * (1 : Int) * (2172175836597274534581 : Int) = (99904103196875000000 : Int) * 2172175836597274534581 * 4 := rfl
  have hBridge22 : (q11EdgeS004G033082F03AtanReduced * ((q11EdgeS004G033082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (99904103196875000000) (2172175836597274534581) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2172175836597274534581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2172175836597274534581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2172175836597274534581 + (99904103196875000000 : Int) * 1) * (2172175836597274534581 : Int) = (2272079939794149534581 : Int) * 1 * 2172175836597274534581 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G033082F03AtanReduced * ((q11EdgeS004G033082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2272079939794149534581) (2172175836597274534581) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8688703346389098138324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2172175836597274534581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9088319759176598138324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2272079939794149534581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-573710185447274534581 : Int) * 2172175836597274534581 * (9088319759176598138324 : Int) = (-573710185447274534581 : Int) * 8688703346389098138324 * (2272079939794149534581 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G033082F03AtanReduced - ((q11EdgeS004G033082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G033082F03AtanReduced * ((q11EdgeS004G033082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-573710185447274534581) (9088319759176598138324) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G033082F03AtanRatio = N3.frac (-573710185447274534581) (9088319759176598138324) := rfl
  have hInt35 : (9088319759176598138324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9088319759176598138324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-573710185447274534581 : Int) * 9088319759176598138324 = (-573710185447274534581 : Int) * 9088319759176598138324 := rfl
  have hBridge38 : ((q11EdgeS004G033082F03AtanReduced - ((q11EdgeS004G033082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G033082F03AtanReduced * ((q11EdgeS004G033082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G033082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G033082F03AtanDown_exact : rdn q11EdgeS004G033082F03AtanRatio = q11EdgeS004G033082F03AtanDown := by
  have hBridge1 : q11EdgeS004G033082F03AtanRatio = N3.frac (-573710185447274534581) (9088319759176598138324) := rfl
  have hInt2 : 0 < (9088319759176598138324 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-69407881390 : Int) * 9088319759176598138324 ≤ (-573710185447274534581 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6519037508578893268504 rfl
  have hInt4 : (-573710185447274534581 : Int) * 1099511627776 < ((-69407881390 : Int)+1) * 9088319759176598138324 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2569282250597704869819 rfl
  have hBridge5 : (rdn q11EdgeS004G033082F03AtanRatio) = N3.frac (-69407881390) 1099511627776 := root129_rdn_cert (-69407881390 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G033082F03AtanDown = N3.frac (-34703940695) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-69407881390 : Int) * 549755813888 = (-34703940695 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G033082F03AtanRatio) = q11EdgeS004G033082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G033082F03AtanUp_exact : rup q11EdgeS004G033082F03AtanRatio = q11EdgeS004G033082F03AtanUp := by
  have hBridge1 : q11EdgeS004G033082F03AtanRatio = N3.frac (-573710185447274534581) (9088319759176598138324) := rfl
  have hInt2 : 0 < (9088319759176598138324 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-69407881389 : Int)-1) * 9088319759176598138324 < (-573710185447274534581 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6519037508578893268503 rfl
  have hInt4 : (-573710185447274534581 : Int) * 1099511627776 ≤ (-69407881389 : Int) * 9088319759176598138324 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2569282250597704869820 rfl
  have hBridge5 : (rup q11EdgeS004G033082F03AtanRatio) = N3.frac (-69407881389) 1099511627776 := root129_rup_cert (-69407881389 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G033082F03AtanUp = N3.frac (-69407881389) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-69407881389 : Int) * 1099511627776 = (-69407881389 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G033082F03AtanRatio) = q11EdgeS004G033082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G033082F03AtanH0 : Rat := ((1745242029482090503571065738286881999903878017417732118947796059894392864974427129998713224404589271233565502607836205457 : Rat) / (693 * 2 ^ 390))
def q11EdgeS004G033082F03AtanH1 : Rat := ((1922799338285257299193039681084637564621610840237856247120840702868447856779058317947922795041791 : Rat) / (693 * 2 ^ 312))
def q11EdgeS004G033082F03AtanH2 : Rat := ((19077353556086662744838631380904684300817990449158712026329381369872483637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS004G033082F03AtanH3 : Rat := ((9015105028922675646862138048080405596301405047839 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G033082F03AtanH4 : Rat := ((3313706732442371536694759 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G033082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G033082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G033082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G033082F03AtanP1 : Rat := ((1204363499762077083025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G033082F03AtanP2 : Rat := ((1450491439559158646020166489421892743150625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G033082F03AtanP3 : Rat := ((1746918946522401609628926850644954234927085549311518848205640625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G033082F03AtanP4 : Rat := ((2103925416234400379502824219941384816072259325329011810013347295534409237851437890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G033082F03AtanP5 : Rat := ((2533890977534447189331020078782017073272509255000001513988086004132755377893816180632741502864458994140625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G033082F03AtanP6 : Rat := ((3051725805718937454836240131822459423430123892886946612364705754400878044063582019010865593474504500237025215246288066650390625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G033082F03AtanH6_exact : hsum (-q11EdgeS004G033082F03AtanDown ^ 2) 6 0 = q11EdgeS004G033082F03AtanH6 := by
  have hBridge1 : q11EdgeS004G033082F03AtanDown = N3.frac (-34703940695) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-34703940695 : Int) * (-34703940695 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1204363499762077083025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G033082F03AtanDown * q11EdgeS004G033082F03AtanDown) = N3.frac (1204363499762077083025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082F03AtanDown ^ 2) = (q11EdgeS004G033082F03AtanDown * q11EdgeS004G033082F03AtanDown) := pow_two q11EdgeS004G033082F03AtanDown
  have hBridge8 : (q11EdgeS004G033082F03AtanDown ^ 2) = N3.frac (1204363499762077083025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082F03AtanDown ^ 2)) = N3.frac (-1204363499762077083025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1204363499762077083025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G033082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G033082F03AtanH5_exact : hsum (-q11EdgeS004G033082F03AtanDown ^ 2) 5 1 = q11EdgeS004G033082F03AtanH5 := by
  have hBridge1 : q11EdgeS004G033082F03AtanDown = N3.frac (-34703940695) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-34703940695 : Int) * (-34703940695 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1204363499762077083025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G033082F03AtanDown * q11EdgeS004G033082F03AtanDown) = N3.frac (1204363499762077083025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082F03AtanDown ^ 2) = (q11EdgeS004G033082F03AtanDown * q11EdgeS004G033082F03AtanDown) := pow_two q11EdgeS004G033082F03AtanDown
  have hBridge8 : (q11EdgeS004G033082F03AtanDown ^ 2) = N3.frac (1204363499762077083025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082F03AtanDown ^ 2)) = N3.frac (-1204363499762077083025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1204363499762077083025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1204363499762077083025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G033082F03AtanDown ^ 2)) * q11EdgeS004G033082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G033082F03AtanDown ^ 2)) * q11EdgeS004G033082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G033082F03AtanDown ^ 2)) * q11EdgeS004G033082F03AtanH6)) = q11EdgeS004G033082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082F03AtanDown ^ 2) 5 0 q11EdgeS004G033082F03AtanH6 q11EdgeS004G033082F03AtanH5 q11EdgeS004G033082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_71889752b603aa47 : q11EdgeS004G033082F03AtanH4 = N3.frac (3313706732442371536694759) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G033082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082F03AtanH4_exact : hsum (-q11EdgeS004G033082F03AtanDown ^ 2) 4 2 = q11EdgeS004G033082F03AtanH4 := by
  have hBridge1 : q11EdgeS004G033082F03AtanDown = N3.frac (-34703940695) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-34703940695 : Int) * (-34703940695 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1204363499762077083025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G033082F03AtanDown * q11EdgeS004G033082F03AtanDown) = N3.frac (1204363499762077083025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082F03AtanDown ^ 2) = (q11EdgeS004G033082F03AtanDown * q11EdgeS004G033082F03AtanDown) := pow_two q11EdgeS004G033082F03AtanDown
  have hBridge8 : (q11EdgeS004G033082F03AtanDown ^ 2) = N3.frac (1204363499762077083025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082F03AtanDown ^ 2)) = N3.frac (-1204363499762077083025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1204363499762077083025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082F03AtanH4 = N3.frac (3313706732442371536694759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_71889752b603aa47
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1204363499762077083025 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1204363499762077083025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G033082F03AtanDown ^ 2)) * q11EdgeS004G033082F03AtanH5) = N3.frac (-1204363499762077083025) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1204363499762077083025 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3313706732442371536694759 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G033082F03AtanDown ^ 2)) * q11EdgeS004G033082F03AtanH5)) = N3.frac (3313706732442371536694759) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3313706732442371536694759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3313706732442371536694759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G033082F03AtanDown ^ 2)) * q11EdgeS004G033082F03AtanH5)) = q11EdgeS004G033082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082F03AtanDown ^ 2) 4 1 q11EdgeS004G033082F03AtanH5 q11EdgeS004G033082F03AtanH4 q11EdgeS004G033082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_85c271a8d955b133 : q11EdgeS004G033082F03AtanH3 = N3.frac (9015105028922675646862138048080405596301405047839) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G033082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082F03AtanH3_exact : hsum (-q11EdgeS004G033082F03AtanDown ^ 2) 3 3 = q11EdgeS004G033082F03AtanH3 := by
  have hBridge1 : q11EdgeS004G033082F03AtanDown = N3.frac (-34703940695) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-34703940695 : Int) * (-34703940695 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1204363499762077083025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G033082F03AtanDown * q11EdgeS004G033082F03AtanDown) = N3.frac (1204363499762077083025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082F03AtanDown ^ 2) = (q11EdgeS004G033082F03AtanDown * q11EdgeS004G033082F03AtanDown) := pow_two q11EdgeS004G033082F03AtanDown
  have hBridge8 : (q11EdgeS004G033082F03AtanDown ^ 2) = N3.frac (1204363499762077083025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082F03AtanDown ^ 2)) = N3.frac (-1204363499762077083025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1204363499762077083025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082F03AtanH3 = N3.frac (9015105028922675646862138048080405596301405047839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_85c271a8d955b133
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082F03AtanH4 = N3.frac (3313706732442371536694759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_71889752b603aa47
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1204363499762077083025 : Int) * (3313706732442371536694759 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-3990907437469451360451693478799369688525365975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G033082F03AtanDown ^ 2)) * q11EdgeS004G033082F03AtanH4) = N3.frac (-3990907437469451360451693478799369688525365975) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-3990907437469451360451693478799369688525365975 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9015105028922675646862138048080405596301405047839 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G033082F03AtanDown ^ 2)) * q11EdgeS004G033082F03AtanH4)) = N3.frac (9015105028922675646862138048080405596301405047839) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9015105028922675646862138048080405596301405047839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9015105028922675646862138048080405596301405047839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G033082F03AtanDown ^ 2)) * q11EdgeS004G033082F03AtanH4)) = q11EdgeS004G033082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082F03AtanDown ^ 2) 3 2 q11EdgeS004G033082F03AtanH4 q11EdgeS004G033082F03AtanH3 q11EdgeS004G033082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f67c1d9c4374ee84 : q11EdgeS004G033082F03AtanH2 = N3.frac (19077353556086662744838631380904684300817990449158712026329381369872483637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G033082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082F03AtanH2_exact : hsum (-q11EdgeS004G033082F03AtanDown ^ 2) 2 4 = q11EdgeS004G033082F03AtanH2 := by
  have hBridge1 : q11EdgeS004G033082F03AtanDown = N3.frac (-34703940695) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-34703940695 : Int) * (-34703940695 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1204363499762077083025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G033082F03AtanDown * q11EdgeS004G033082F03AtanDown) = N3.frac (1204363499762077083025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082F03AtanDown ^ 2) = (q11EdgeS004G033082F03AtanDown * q11EdgeS004G033082F03AtanDown) := pow_two q11EdgeS004G033082F03AtanDown
  have hBridge8 : (q11EdgeS004G033082F03AtanDown ^ 2) = N3.frac (1204363499762077083025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082F03AtanDown ^ 2)) = N3.frac (-1204363499762077083025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1204363499762077083025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082F03AtanH2 = N3.frac (19077353556086662744838631380904684300817990449158712026329381369872483637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f67c1d9c4374ee84
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082F03AtanH3 = N3.frac (9015105028922675646862138048080405596301405047839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_85c271a8d955b133
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1204363499762077083025 : Int) * (9015105028922675646862138048080405596301405047839 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-10857463443356014786102373865446050675296724339519900916227155699832975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G033082F03AtanDown ^ 2)) * q11EdgeS004G033082F03AtanH3) = N3.frac (-10857463443356014786102373865446050675296724339519900916227155699832975) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-10857463443356014786102373865446050675296724339519900916227155699832975 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19077353556086662744838631380904684300817990449158712026329381369872483637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G033082F03AtanDown ^ 2)) * q11EdgeS004G033082F03AtanH3)) = N3.frac (19077353556086662744838631380904684300817990449158712026329381369872483637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19077353556086662744838631380904684300817990449158712026329381369872483637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19077353556086662744838631380904684300817990449158712026329381369872483637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G033082F03AtanDown ^ 2)) * q11EdgeS004G033082F03AtanH3)) = q11EdgeS004G033082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082F03AtanDown ^ 2) 2 3 q11EdgeS004G033082F03AtanH3 q11EdgeS004G033082F03AtanH2 q11EdgeS004G033082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_28d9b6b862ca8324 : q11EdgeS004G033082F03AtanH1 = N3.frac (1922799338285257299193039681084637564621610840237856247120840702868447856779058317947922795041791) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G033082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082F03AtanH1_exact : hsum (-q11EdgeS004G033082F03AtanDown ^ 2) 1 5 = q11EdgeS004G033082F03AtanH1 := by
  have hBridge1 : q11EdgeS004G033082F03AtanDown = N3.frac (-34703940695) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-34703940695 : Int) * (-34703940695 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1204363499762077083025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G033082F03AtanDown * q11EdgeS004G033082F03AtanDown) = N3.frac (1204363499762077083025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082F03AtanDown ^ 2) = (q11EdgeS004G033082F03AtanDown * q11EdgeS004G033082F03AtanDown) := pow_two q11EdgeS004G033082F03AtanDown
  have hBridge8 : (q11EdgeS004G033082F03AtanDown ^ 2) = N3.frac (1204363499762077083025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082F03AtanDown ^ 2)) = N3.frac (-1204363499762077083025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1204363499762077083025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082F03AtanH1 = N3.frac (1922799338285257299193039681084637564621610840237856247120840702868447856779058317947922795041791) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_28d9b6b862ca8324
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082F03AtanH2 = N3.frac (19077353556086662744838631380904684300817990449158712026329381369872483637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f67c1d9c4374ee84
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1204363499762077083025 : Int) * (19077353556086662744838631380904684300817990449158712026329381369872483637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-4595213659001407968093186591794226289423318607404650761060122939883223905816553361859400592385 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G033082F03AtanDown ^ 2)) * q11EdgeS004G033082F03AtanH2) = N3.frac (-4595213659001407968093186591794226289423318607404650761060122939883223905816553361859400592385) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-4595213659001407968093186591794226289423318607404650761060122939883223905816553361859400592385 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1922799338285257299193039681084637564621610840237856247120840702868447856779058317947922795041791 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G033082F03AtanDown ^ 2)) * q11EdgeS004G033082F03AtanH2)) = N3.frac (1922799338285257299193039681084637564621610840237856247120840702868447856779058317947922795041791) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1922799338285257299193039681084637564621610840237856247120840702868447856779058317947922795041791 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1922799338285257299193039681084637564621610840237856247120840702868447856779058317947922795041791 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G033082F03AtanDown ^ 2)) * q11EdgeS004G033082F03AtanH2)) = q11EdgeS004G033082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082F03AtanDown ^ 2) 1 4 q11EdgeS004G033082F03AtanH2 q11EdgeS004G033082F03AtanH1 q11EdgeS004G033082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6edc7439a75b2a80 : q11EdgeS004G033082F03AtanH0 = N3.frac (1745242029482090503571065738286881999903878017417732118947796059894392864974427129998713224404589271233565502607836205457) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G033082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082F03AtanH0_exact : hsum (-q11EdgeS004G033082F03AtanDown ^ 2) 0 6 = q11EdgeS004G033082F03AtanH0 := by
  have hBridge1 : q11EdgeS004G033082F03AtanDown = N3.frac (-34703940695) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-34703940695 : Int) * (-34703940695 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1204363499762077083025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G033082F03AtanDown * q11EdgeS004G033082F03AtanDown) = N3.frac (1204363499762077083025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082F03AtanDown ^ 2) = (q11EdgeS004G033082F03AtanDown * q11EdgeS004G033082F03AtanDown) := pow_two q11EdgeS004G033082F03AtanDown
  have hBridge8 : (q11EdgeS004G033082F03AtanDown ^ 2) = N3.frac (1204363499762077083025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082F03AtanDown ^ 2)) = N3.frac (-1204363499762077083025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1204363499762077083025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082F03AtanH0 = N3.frac (1745242029482090503571065738286881999903878017417732118947796059894392864974427129998713224404589271233565502607836205457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6edc7439a75b2a80
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082F03AtanH1 = N3.frac (1922799338285257299193039681084637564621610840237856247120840702868447856779058317947922795041791) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_28d9b6b862ca8324
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1204363499762077083025 : Int) * (1922799338285257299193039681084637564621610840237856247120840702868447856779058317947922795041791 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-2315749340397438451934248234687559579018578705951371669046649170713387035017155038732312532066507267490062018251697775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G033082F03AtanDown ^ 2)) * q11EdgeS004G033082F03AtanH1) = N3.frac (-2315749340397438451934248234687559579018578705951371669046649170713387035017155038732312532066507267490062018251697775) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-2315749340397438451934248234687559579018578705951371669046649170713387035017155038732312532066507267490062018251697775 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1745242029482090503571065738286881999903878017417732118947796059894392864974427129998713224404589271233565502607836205457 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G033082F03AtanDown ^ 2)) * q11EdgeS004G033082F03AtanH1)) = N3.frac (1745242029482090503571065738286881999903878017417732118947796059894392864974427129998713224404589271233565502607836205457) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1745242029482090503571065738286881999903878017417732118947796059894392864974427129998713224404589271233565502607836205457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1745242029482090503571065738286881999903878017417732118947796059894392864974427129998713224404589271233565502607836205457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G033082F03AtanDown ^ 2)) * q11EdgeS004G033082F03AtanH1)) = q11EdgeS004G033082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082F03AtanDown ^ 2) 0 5 q11EdgeS004G033082F03AtanH1 q11EdgeS004G033082F03AtanH0 q11EdgeS004G033082F03AtanH1_exact hBridge33
theorem q11EdgeS004G033082F03AtanP0_exact : (q11EdgeS004G033082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G033082F03AtanP0 := by
  have hBridge1 : q11EdgeS004G033082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G033082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_44eff64246ae66b1 : q11EdgeS004G033082F03AtanP1 = N3.frac (1204363499762077083025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G033082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082F03AtanP1_exact : (q11EdgeS004G033082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G033082F03AtanP1 := by
  have hBridge1 : q11EdgeS004G033082F03AtanP1 = N3.frac (1204363499762077083025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_44eff64246ae66b1
  have hBridge2 : q11EdgeS004G033082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G033082F03AtanDown = N3.frac (-34703940695) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-34703940695 : Int) * (-34703940695 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1204363499762077083025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G033082F03AtanDown * q11EdgeS004G033082F03AtanDown) = N3.frac (1204363499762077083025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082F03AtanDown ^ 2) = (q11EdgeS004G033082F03AtanDown * q11EdgeS004G033082F03AtanDown) := pow_two q11EdgeS004G033082F03AtanDown
  have hBridge10 : (q11EdgeS004G033082F03AtanDown ^ 2) = N3.frac (1204363499762077083025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1204363499762077083025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1204363499762077083025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082F03AtanP0 * (q11EdgeS004G033082F03AtanDown ^ 2)) = N3.frac (1204363499762077083025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1204363499762077083025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1204363499762077083025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082F03AtanP0 * (q11EdgeS004G033082F03AtanDown ^ 2)) = q11EdgeS004G033082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082F03AtanDown ^ 2) 0 q11EdgeS004G033082F03AtanP0 q11EdgeS004G033082F03AtanP1 q11EdgeS004G033082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_776fb54146b2b6eb : q11EdgeS004G033082F03AtanP2 = N3.frac (1450491439559158646020166489421892743150625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G033082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082F03AtanP2_exact : (q11EdgeS004G033082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G033082F03AtanP2 := by
  have hBridge1 : q11EdgeS004G033082F03AtanP2 = N3.frac (1450491439559158646020166489421892743150625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_776fb54146b2b6eb
  have hBridge2 : q11EdgeS004G033082F03AtanP1 = N3.frac (1204363499762077083025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_44eff64246ae66b1
  have hBridge3 : q11EdgeS004G033082F03AtanDown = N3.frac (-34703940695) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-34703940695 : Int) * (-34703940695 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1204363499762077083025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G033082F03AtanDown * q11EdgeS004G033082F03AtanDown) = N3.frac (1204363499762077083025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082F03AtanDown ^ 2) = (q11EdgeS004G033082F03AtanDown * q11EdgeS004G033082F03AtanDown) := pow_two q11EdgeS004G033082F03AtanDown
  have hBridge10 : (q11EdgeS004G033082F03AtanDown ^ 2) = N3.frac (1204363499762077083025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1204363499762077083025 : Int) * (1204363499762077083025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1450491439559158646020166489421892743150625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082F03AtanP1 * (q11EdgeS004G033082F03AtanDown ^ 2)) = N3.frac (1450491439559158646020166489421892743150625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1450491439559158646020166489421892743150625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1450491439559158646020166489421892743150625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082F03AtanP1 * (q11EdgeS004G033082F03AtanDown ^ 2)) = q11EdgeS004G033082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082F03AtanDown ^ 2) 1 q11EdgeS004G033082F03AtanP1 q11EdgeS004G033082F03AtanP2 q11EdgeS004G033082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e5ab4cf0f7c5a359 : q11EdgeS004G033082F03AtanP3 = N3.frac (1746918946522401609628926850644954234927085549311518848205640625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G033082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082F03AtanP3_exact : (q11EdgeS004G033082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G033082F03AtanP3 := by
  have hBridge1 : q11EdgeS004G033082F03AtanP3 = N3.frac (1746918946522401609628926850644954234927085549311518848205640625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e5ab4cf0f7c5a359
  have hBridge2 : q11EdgeS004G033082F03AtanP2 = N3.frac (1450491439559158646020166489421892743150625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_776fb54146b2b6eb
  have hBridge3 : q11EdgeS004G033082F03AtanDown = N3.frac (-34703940695) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-34703940695 : Int) * (-34703940695 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1204363499762077083025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G033082F03AtanDown * q11EdgeS004G033082F03AtanDown) = N3.frac (1204363499762077083025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082F03AtanDown ^ 2) = (q11EdgeS004G033082F03AtanDown * q11EdgeS004G033082F03AtanDown) := pow_two q11EdgeS004G033082F03AtanDown
  have hBridge10 : (q11EdgeS004G033082F03AtanDown ^ 2) = N3.frac (1204363499762077083025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1450491439559158646020166489421892743150625 : Int) * (1204363499762077083025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (1746918946522401609628926850644954234927085549311518848205640625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082F03AtanP2 * (q11EdgeS004G033082F03AtanDown ^ 2)) = N3.frac (1746918946522401609628926850644954234927085549311518848205640625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1746918946522401609628926850644954234927085549311518848205640625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (1746918946522401609628926850644954234927085549311518848205640625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082F03AtanP2 * (q11EdgeS004G033082F03AtanDown ^ 2)) = q11EdgeS004G033082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082F03AtanDown ^ 2) 2 q11EdgeS004G033082F03AtanP2 q11EdgeS004G033082F03AtanP3 q11EdgeS004G033082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e91250b21196b09e : q11EdgeS004G033082F03AtanP4 = N3.frac (2103925416234400379502824219941384816072259325329011810013347295534409237851437890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G033082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082F03AtanP4_exact : (q11EdgeS004G033082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G033082F03AtanP4 := by
  have hBridge1 : q11EdgeS004G033082F03AtanP4 = N3.frac (2103925416234400379502824219941384816072259325329011810013347295534409237851437890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e91250b21196b09e
  have hBridge2 : q11EdgeS004G033082F03AtanP3 = N3.frac (1746918946522401609628926850644954234927085549311518848205640625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e5ab4cf0f7c5a359
  have hBridge3 : q11EdgeS004G033082F03AtanDown = N3.frac (-34703940695) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-34703940695 : Int) * (-34703940695 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1204363499762077083025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G033082F03AtanDown * q11EdgeS004G033082F03AtanDown) = N3.frac (1204363499762077083025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082F03AtanDown ^ 2) = (q11EdgeS004G033082F03AtanDown * q11EdgeS004G033082F03AtanDown) := pow_two q11EdgeS004G033082F03AtanDown
  have hBridge10 : (q11EdgeS004G033082F03AtanDown ^ 2) = N3.frac (1204363499762077083025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1746918946522401609628926850644954234927085549311518848205640625 : Int) * (1204363499762077083025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (2103925416234400379502824219941384816072259325329011810013347295534409237851437890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082F03AtanP3 * (q11EdgeS004G033082F03AtanDown ^ 2)) = N3.frac (2103925416234400379502824219941384816072259325329011810013347295534409237851437890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2103925416234400379502824219941384816072259325329011810013347295534409237851437890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (2103925416234400379502824219941384816072259325329011810013347295534409237851437890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082F03AtanP3 * (q11EdgeS004G033082F03AtanDown ^ 2)) = q11EdgeS004G033082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082F03AtanDown ^ 2) 3 q11EdgeS004G033082F03AtanP3 q11EdgeS004G033082F03AtanP4 q11EdgeS004G033082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_106a1be9be595312 : q11EdgeS004G033082F03AtanP5 = N3.frac (2533890977534447189331020078782017073272509255000001513988086004132755377893816180632741502864458994140625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G033082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082F03AtanP5_exact : (q11EdgeS004G033082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G033082F03AtanP5 := by
  have hBridge1 : q11EdgeS004G033082F03AtanP5 = N3.frac (2533890977534447189331020078782017073272509255000001513988086004132755377893816180632741502864458994140625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_106a1be9be595312
  have hBridge2 : q11EdgeS004G033082F03AtanP4 = N3.frac (2103925416234400379502824219941384816072259325329011810013347295534409237851437890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e91250b21196b09e
  have hBridge3 : q11EdgeS004G033082F03AtanDown = N3.frac (-34703940695) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-34703940695 : Int) * (-34703940695 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1204363499762077083025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G033082F03AtanDown * q11EdgeS004G033082F03AtanDown) = N3.frac (1204363499762077083025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082F03AtanDown ^ 2) = (q11EdgeS004G033082F03AtanDown * q11EdgeS004G033082F03AtanDown) := pow_two q11EdgeS004G033082F03AtanDown
  have hBridge10 : (q11EdgeS004G033082F03AtanDown ^ 2) = N3.frac (1204363499762077083025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2103925416234400379502824219941384816072259325329011810013347295534409237851437890625 : Int) * (1204363499762077083025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (2533890977534447189331020078782017073272509255000001513988086004132755377893816180632741502864458994140625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082F03AtanP4 * (q11EdgeS004G033082F03AtanDown ^ 2)) = N3.frac (2533890977534447189331020078782017073272509255000001513988086004132755377893816180632741502864458994140625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2533890977534447189331020078782017073272509255000001513988086004132755377893816180632741502864458994140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (2533890977534447189331020078782017073272509255000001513988086004132755377893816180632741502864458994140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082F03AtanP4 * (q11EdgeS004G033082F03AtanDown ^ 2)) = q11EdgeS004G033082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082F03AtanDown ^ 2) 4 q11EdgeS004G033082F03AtanP4 q11EdgeS004G033082F03AtanP5 q11EdgeS004G033082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_024c90d0859e7c0b : q11EdgeS004G033082F03AtanP6 = N3.frac (3051725805718937454836240131822459423430123892886946612364705754400878044063582019010865593474504500237025215246288066650390625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G033082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082F03AtanP6_exact : (q11EdgeS004G033082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G033082F03AtanP6 := by
  have hBridge1 : q11EdgeS004G033082F03AtanP6 = N3.frac (3051725805718937454836240131822459423430123892886946612364705754400878044063582019010865593474504500237025215246288066650390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_024c90d0859e7c0b
  have hBridge2 : q11EdgeS004G033082F03AtanP5 = N3.frac (2533890977534447189331020078782017073272509255000001513988086004132755377893816180632741502864458994140625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_106a1be9be595312
  have hBridge3 : q11EdgeS004G033082F03AtanDown = N3.frac (-34703940695) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-34703940695 : Int) * (-34703940695 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1204363499762077083025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G033082F03AtanDown * q11EdgeS004G033082F03AtanDown) = N3.frac (1204363499762077083025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082F03AtanDown ^ 2) = (q11EdgeS004G033082F03AtanDown * q11EdgeS004G033082F03AtanDown) := pow_two q11EdgeS004G033082F03AtanDown
  have hBridge10 : (q11EdgeS004G033082F03AtanDown ^ 2) = N3.frac (1204363499762077083025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2533890977534447189331020078782017073272509255000001513988086004132755377893816180632741502864458994140625 : Int) * (1204363499762077083025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (3051725805718937454836240131822459423430123892886946612364705754400878044063582019010865593474504500237025215246288066650390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082F03AtanP5 * (q11EdgeS004G033082F03AtanDown ^ 2)) = N3.frac (3051725805718937454836240131822459423430123892886946612364705754400878044063582019010865593474504500237025215246288066650390625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3051725805718937454836240131822459423430123892886946612364705754400878044063582019010865593474504500237025215246288066650390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (3051725805718937454836240131822459423430123892886946612364705754400878044063582019010865593474504500237025215246288066650390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082F03AtanP5 * (q11EdgeS004G033082F03AtanDown ^ 2)) = q11EdgeS004G033082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082F03AtanDown ^ 2) 5 q11EdgeS004G033082F03AtanP5 q11EdgeS004G033082F03AtanP6 q11EdgeS004G033082F03AtanP5_exact hBridge19
def q11EdgeS004G033082F03AtanSeries : QI := ⟨((-237967402347062276522849534124003965334640244676127853207014584547834133730547130509047416415797906866153154956473885040322360270951373346477089692947925155 : Rat) / (9009 * 2 ^ 507)), ((-237967402343629044690729154966263341817554858147050128822913388175570857432852561609486704912776489733582452801593174361860447185414387575596275300574345053 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS004G033082F03AtanShifted : QI := ⟨((327471591918248041688274457622043654408436495930786386453360062786136991694437116883551462121410554186907770833362691170625150590021695243991325833745661344273012849783297 : Rat) / (4295825958251953125 * 2 ^ 507)), ((327471591919885134202155098133696566117489671847281711360307697859617874717670073633928305222055955033959490261373780848300222138811250828369404384091264222624445553036799 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G033082F03AtanPositive : QI := ⟨((2499844445489843494944935798822528831456903982197142917288103230689285586486517139819270663003027950176816489474692270715448461388988077224255567781267005326140803437703681 : Rat) / (4295825958251953125 * 2 ^ 507)), ((2499844445491480587467816065794916710849962537135464365474567384376292461541138942985412297782082076934800636961103040126940774800968913533646475391738914816436033963544063 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G033082F03AtanValue : QI := ⟨((1527067844115 : Rat) / 1099511627776), ((1527067844117 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_e4c39a5854417839 : q11EdgeS004G033082F03AtanSeries.lo = N3.frac (-237967402347062276522849534124003965334640244676127853207014584547834133730547130509047416415797906866153154956473885040322360270951373346477089692947925155) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G033082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a2b0e37c98753a49 : q11EdgeS004G033082F03AtanSeries.hi = N3.frac (-237967402343629044690729154966263341817554858147050128822913388175570857432852561609486704912776489733582452801593174361860447185414387575596275300574345053) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G033082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082F03AtanSeries_exact : atser q11EdgeS004G033082F03AtanRatio = q11EdgeS004G033082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G033082F03AtanRatio q11EdgeS004G033082F03AtanDown q11EdgeS004G033082F03AtanUp q11EdgeS004G033082F03AtanH0 q11EdgeS004G033082F03AtanP6 q11EdgeS004G033082F03AtanSeries
    q11EdgeS004G033082F03AtanDown_exact q11EdgeS004G033082F03AtanUp_exact q11EdgeS004G033082F03AtanH0_exact q11EdgeS004G033082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082F03AtanDown = N3.frac (-34703940695) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G033082F03AtanUp = N3.frac (-69407881389) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G033082F03AtanH0 = N3.frac (1745242029482090503571065738286881999903878017417732118947796059894392864974427129998713224404589271233565502607836205457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6edc7439a75b2a80
  have hBridge7 : q11EdgeS004G033082F03AtanP6 = N3.frac (3051725805718937454836240131822459423430123892886946612364705754400878044063582019010865593474504500237025215246288066650390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_024c90d0859e7c0b
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-34703940695 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34703940694 rfl
  have hBridge11 : q11EdgeS004G033082F03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-34703940695 : Int) * (1745242029482090503571065738286881999903878017417732118947796059894392864974427129998713224404589271233565502607836205457 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (-60566775889567910400552951099454343821127178416979152497361000263529677949103661811074399166049092754722926695900215516453563372615 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G033082F03AtanDown * q11EdgeS004G033082F03AtanH0) = N3.frac (-60566775889567910400552951099454343821127178416979152497361000263529677949103661811074399166049092754722926695900215516453563372615) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G033082F03AtanDown) = N3.frac (34703940695) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-34703940695) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (34703940695 : Int) * (3051725805718937454836240131822459423430123892886946612364705754400878044063582019010865593474504500237025215246288066650390625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (105906911379071097271051118471545614099762913055251127575135902211853306897110147197021442116555183170736336513126790883921363548583984375 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G033082F03AtanDown) * q11EdgeS004G033082F03AtanP6) = N3.frac (105906911379071097271051118471545614099762913055251127575135902211853306897110147197021442116555183170736336513126790883921363548583984375) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (105906911379071097271051118471545614099762913055251127575135902211853306897110147197021442116555183170736336513126790883921363548583984375 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (105906911379071097271051118471545614099762913055251127575135902211853306897110147197021442116555183170736336513126790883921363548583984375 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G033082F03AtanDown) * q11EdgeS004G033082F03AtanP6) / (13 : Rat)) = N3.frac (105906911379071097271051118471545614099762913055251127575135902211853306897110147197021442116555183170736336513126790883921363548583984375) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-60566775889567910400552951099454343821127178416979152497361000263529677949103661811074399166049092754722926695900215516453563372615 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (105906911379071097271051118471545614099762913055251127575135902211853306897110147197021442116555183170736336513126790883921363548583984375 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (-237967402347062276522849534124003965334640244676127853207014584547834133730547130509047416415797906866153154956473885040322360270951373346477089692947925155 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G033082F03AtanDown * q11EdgeS004G033082F03AtanH0) - (((-q11EdgeS004G033082F03AtanDown) * q11EdgeS004G033082F03AtanP6) / (13 : Rat))) = N3.frac (-237967402347062276522849534124003965334640244676127853207014584547834133730547130509047416415797906866153154956473885040322360270951373346477089692947925155) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-60566775889567910400552951099454343821127178416979152497361000263529677949103661811074399166049092754722926695900215516453563372615 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (105906911379071097271051118471545614099762913055251127575135902211853306897110147197021442116555183170736336513126790883921363548583984375 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (-237967402347062129735870362731463147657790043113906710935617089969771314592186664880364057021133891794434381410990010399759953077219208231467211355545581405 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G033082F03AtanDown * q11EdgeS004G033082F03AtanH0) + (((-q11EdgeS004G033082F03AtanDown) * q11EdgeS004G033082F03AtanP6) / (13 : Rat))) = N3.frac (-237967402347062129735870362731463147657790043113906710935617089969771314592186664880364057021133891794434381410990010399759953077219208231467211355545581405) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-69407881389 : Int) * 549755813888 - (-34703940695 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS004G033082F03AtanUp - q11EdgeS004G033082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-237967402347062129735870362731463147657790043113906710935617089969771314592186664880364057021133891794434381410990010399759953077219208231467211355545581405 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 507 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (-237967402343629044690729154966263341817554858147050128822913388175570857432852561609486704912776489733582452801593174361860447185414387575596275300574345053 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G033082F03AtanDown * q11EdgeS004G033082F03AtanH0) + (((-q11EdgeS004G033082F03AtanDown) * q11EdgeS004G033082F03AtanP6) / (13 : Rat))) + (q11EdgeS004G033082F03AtanUp - q11EdgeS004G033082F03AtanDown)) = N3.frac (-237967402343629044690729154966263341817554858147050128822913388175570857432852561609486704912776489733582452801593174361860447185414387575596275300574345053) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G033082F03AtanSeries.lo = N3.frac (-237967402347062276522849534124003965334640244676127853207014584547834133730547130509047416415797906866153154956473885040322360270951373346477089692947925155) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e4c39a5854417839
  have hBridge53 : q11EdgeS004G033082F03AtanSeries.hi = N3.frac (-237967402343629044690729154966263341817554858147050128822913388175570857432852561609486704912776489733582452801593174361860447185414387575596275300574345053) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a2b0e37c98753a49
  have hInt54 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-237967402347062276522849534124003965334640244676127853207014584547834133730547130509047416415797906866153154956473885040322360270951373346477089692947925155 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (-237967402347062276522849534124003965334640244676127853207014584547834133730547130509047416415797906866153154956473885040322360270951373346477089692947925155 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G033082F03AtanDown * q11EdgeS004G033082F03AtanH0) - (((-q11EdgeS004G033082F03AtanDown) * q11EdgeS004G033082F03AtanP6) / (13 : Rat))) = q11EdgeS004G033082F03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-237967402343629044690729154966263341817554858147050128822913388175570857432852561609486704912776489733582452801593174361860447185414387575596275300574345053 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (-237967402343629044690729154966263341817554858147050128822913388175570857432852561609486704912776489733582452801593174361860447185414387575596275300574345053 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G033082F03AtanDown * q11EdgeS004G033082F03AtanH0) + (((-q11EdgeS004G033082F03AtanDown) * q11EdgeS004G033082F03AtanP6) / (13 : Rat))) + (q11EdgeS004G033082F03AtanUp - q11EdgeS004G033082F03AtanDown)) = q11EdgeS004G033082F03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_5d735732d064cee8 : q11EdgeS004G033082F03AtanShifted.lo = N3.frac (327471591918248041688274457622043654408436495930786386453360062786136991694437116883551462121410554186907770833362691170625150590021695243991325833745661344273012849783297) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G033082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_36261d11ef31075b : q11EdgeS004G033082F03AtanShifted.hi = N3.frac (327471591919885134202155098133696566117489671847281711360307697859617874717670073633928305222055955033959490261373780848300222138811250828369404384091264222624445553036799) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G033082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082F03AtanShifted_exact : atanS q11EdgeS004G033082F03AtanReduced = q11EdgeS004G033082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G033082F03AtanReduced q11EdgeS004G033082F03AtanRatio q11EdgeS004G033082F03AtanIndex q11EdgeS004G033082F03AtanSeries q11EdgeS004G033082F03AtanShifted
    q11EdgeS004G033082F03AtanIndex_exact q11EdgeS004G033082F03AtanRatio_exact q11EdgeS004G033082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G033082F03AtanSeries.lo = N3.frac (-237967402347062276522849534124003965334640244676127853207014584547834133730547130509047416415797906866153154956473885040322360270951373346477089692947925155) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e4c39a5854417839
  have hBridge9 : q11EdgeS004G033082F03AtanSeries.hi = N3.frac (-237967402343629044690729154966263341817554858147050128822913388175570857432852561609486704912776489733582452801593174361860447185414387575596275300574345053) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a2b0e37c98753a49
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (-237967402347062276522849534124003965334640244676127853207014584547834133730547130509047416415797906866153154956473885040322360270951373346477089692947925155 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (327471591918248041688274457622043654408436495930786386453360062786136991694437116883551462121410554186907770833362691170625150590021695243991325833745661344273012849783297 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G033082F03AtanSeries.lo) = N3.frac (327471591918248041688274457622043654408436495930786386453360062786136991694437116883551462121410554186907770833362691170625150590021695243991325833745661344273012849783297) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (-237967402343629044690729154966263341817554858147050128822913388175570857432852561609486704912776489733582452801593174361860447185414387575596275300574345053 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (327471591919885134202155098133696566117489671847281711360307697859617874717670073633928305222055955033959490261373780848300222138811250828369404384091264222624445553036799 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G033082F03AtanSeries.hi) = N3.frac (327471591919885134202155098133696566117489671847281711360307697859617874717670073633928305222055955033959490261373780848300222138811250828369404384091264222624445553036799) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G033082F03AtanShifted.lo = N3.frac (327471591918248041688274457622043654408436495930786386453360062786136991694437116883551462121410554186907770833362691170625150590021695243991325833745661344273012849783297) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5d735732d064cee8
  have hBridge21 : q11EdgeS004G033082F03AtanShifted.hi = N3.frac (327471591919885134202155098133696566117489671847281711360307697859617874717670073633928305222055955033959490261373780848300222138811250828369404384091264222624445553036799) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_36261d11ef31075b
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (327471591918248041688274457622043654408436495930786386453360062786136991694437116883551462121410554186907770833362691170625150590021695243991325833745661344273012849783297 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (327471591918248041688274457622043654408436495930786386453360062786136991694437116883551462121410554186907770833362691170625150590021695243991325833745661344273012849783297 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G033082F03AtanSeries.lo) = q11EdgeS004G033082F03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (327471591919885134202155098133696566117489671847281711360307697859617874717670073633928305222055955033959490261373780848300222138811250828369404384091264222624445553036799 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (327471591919885134202155098133696566117489671847281711360307697859617874717670073633928305222055955033959490261373780848300222138811250828369404384091264222624445553036799 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G033082F03AtanSeries.hi) = q11EdgeS004G033082F03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G033082F03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_4e7f85bcc80f94f5 : q11EdgeS004G033082F03AtanPositive.lo = N3.frac (2499844445489843494944935798822528831456903982197142917288103230689285586486517139819270663003027950176816489474692270715448461388988077224255567781267005326140803437703681) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G033082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c00cd64e0797c85a : q11EdgeS004G033082F03AtanPositive.hi = N3.frac (2499844445491480587467816065794916710849962537135464365474567384376292461541138942985412297782082076934800636961103040126940774800968913533646475391738914816436033963544063) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G033082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082F03AtanPositive_exact : atanP q11EdgeS004G033082F03AtanMagnitude = q11EdgeS004G033082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G033082F03AtanMagnitude q11EdgeS004G033082F03AtanReduced q11EdgeS004G033082F03AtanShifted q11EdgeS004G033082F03AtanPositive
    q11EdgeS004G033082F03AtanReduced_exact q11EdgeS004G033082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082F03AtanMagnitude = N3.frac (2172175836597274534581) (399616412787500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (399616412787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399616412787499999999 rfl
  have hInt7 : (1 : Int) * 399616412787500000000 < (2172175836597274534581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1772559423809774534580 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G033082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G033082F03AtanShifted.lo = N3.frac (327471591918248041688274457622043654408436495930786386453360062786136991694437116883551462121410554186907770833362691170625150590021695243991325833745661344273012849783297) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5d735732d064cee8
  have hBridge24 : q11EdgeS004G033082F03AtanShifted.hi = N3.frac (327471591919885134202155098133696566117489671847281711360307697859617874717670073633928305222055955033959490261373780848300222138811250828369404384091264222624445553036799) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_36261d11ef31075b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (327471591919885134202155098133696566117489671847281711360307697859617874717670073633928305222055955033959490261373780848300222138811250828369404384091264222624445553036799 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2499844445489843494944935798822528831456903982197142917288103230689285586486517139819270663003027950176816489474692270715448461388988077224255567781267005326140803437703681 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G033082F03AtanShifted.hi) = N3.frac (2499844445489843494944935798822528831456903982197142917288103230689285586486517139819270663003027950176816489474692270715448461388988077224255567781267005326140803437703681) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (327471591918248041688274457622043654408436495930786386453360062786136991694437116883551462121410554186907770833362691170625150590021695243991325833745661344273012849783297 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2499844445491480587467816065794916710849962537135464365474567384376292461541138942985412297782082076934800636961103040126940774800968913533646475391738914816436033963544063 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G033082F03AtanShifted.lo) = N3.frac (2499844445491480587467816065794916710849962537135464365474567384376292461541138942985412297782082076934800636961103040126940774800968913533646475391738914816436033963544063) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G033082F03AtanPositive.lo = N3.frac (2499844445489843494944935798822528831456903982197142917288103230689285586486517139819270663003027950176816489474692270715448461388988077224255567781267005326140803437703681) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4e7f85bcc80f94f5
  have hBridge46 : q11EdgeS004G033082F03AtanPositive.hi = N3.frac (2499844445491480587467816065794916710849962537135464365474567384376292461541138942985412297782082076934800636961103040126940774800968913533646475391738914816436033963544063) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c00cd64e0797c85a
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (2499844445489843494944935798822528831456903982197142917288103230689285586486517139819270663003027950176816489474692270715448461388988077224255567781267005326140803437703681 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2499844445489843494944935798822528831456903982197142917288103230689285586486517139819270663003027950176816489474692270715448461388988077224255567781267005326140803437703681 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G033082F03AtanShifted.hi) = q11EdgeS004G033082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2499844445491480587467816065794916710849962537135464365474567384376292461541138942985412297782082076934800636961103040126940774800968913533646475391738914816436033963544063 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2499844445491480587467816065794916710849962537135464365474567384376292461541138942985412297782082076934800636961103040126940774800968913533646475391738914816436033963544063 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G033082F03AtanShifted.lo) = q11EdgeS004G033082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G033082F03AtanValue_exact : atanI q11EdgeS004G033082F03AtanArgument = q11EdgeS004G033082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G033082F03AtanArgument q11EdgeS004G033082F03AtanMagnitude q11EdgeS004G033082F03AtanPositive q11EdgeS004G033082F03AtanValue
    q11EdgeS004G033082F03AtanMagnitude_exact q11EdgeS004G033082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082F03AtanArgument = N3.frac (2172175836597274534581) (399616412787500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (399616412787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399616412787499999999 rfl
  have hInt7 : (0 : Int) * 399616412787500000000 ≤ (2172175836597274534581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2172175836597274534581 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G033082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G033082F03AtanPositive.lo = N3.frac (2499844445489843494944935798822528831456903982197142917288103230689285586486517139819270663003027950176816489474692270715448461388988077224255567781267005326140803437703681) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4e7f85bcc80f94f5
  have hBridge10 : q11EdgeS004G033082F03AtanPositive.hi = N3.frac (2499844445491480587467816065794916710849962537135464365474567384376292461541138942985412297782082076934800636961103040126940774800968913533646475391738914816436033963544063) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c00cd64e0797c85a
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1527067844115 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (2499844445489843494944935798822528831456903982197142917288103230689285586486517139819270663003027950176816489474692270715448461388988077224255567781267005326140803437703681 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 358962880733445466480418247970927321436027946024693658943758226384194957305588215035152290385607072149903608809388178820817210600581024376366968983696551962030907857043456 rfl
  have hInt13 : (2499844445489843494944935798822528831456903982197142917288103230689285586486517139819270663003027950176816489474692270715448461388988077224255567781267005326140803437703681 : Int) * 1099511627776 < ((1527067844115 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1440962411413548070320657556394297334467275776680504747334011056768763378376156967151333321294328874613544763828867966181748601424680298012392595533679448037969092142956543 rfl
  have hBridge14 : (rdn q11EdgeS004G033082F03AtanPositive.lo) = N3.frac (1527067844115) 1099511627776 := root129_rdn_cert (1527067844115 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1527067844117 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2499844445491480587467816065794916710849962537135464365474567384376292461541138942985412297782082076934800636961103040126940774800968913533646475391738914816436033963544063 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 359039853238452792438990960720281321048862999952340042941150155841504332888502458132163699987058732573619151577635114737257229631520883871603151663771942237953751030693887 rfl
  have hInt17 : (2499844445491480587467816065794916710849962537135464365474567384376292461541138942985412297782082076934800636961103040126940774800968913533646475391738914816436033963544063 : Int) * 1099511627776 ≤ (1527067844117 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1440885438908540744362084843644943334854440722752858363336619127311454002793242724054321911692877214189829221060621030265308582393740438517156412853604057762046248969306112 rfl
  have hBridge18 : (rup q11EdgeS004G033082F03AtanPositive.hi) = N3.frac (1527067844117) 1099511627776 := root129_rup_cert (1527067844117 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G033082F03AtanValue.lo = N3.frac (1527067844115) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G033082F03AtanValue.hi = N3.frac (1527067844117) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1527067844115 : Int) * 1099511627776 = (1527067844115 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G033082F03AtanPositive.lo) = q11EdgeS004G033082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1527067844117 : Int) * 1099511627776 = (1527067844117 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G033082F03AtanPositive.hi) = q11EdgeS004G033082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G033082F03 : EV := ⟨⟨((5474134713597 : Rat) / 1099511627776), ((2737067356803 : Rat) / 549755813888)⟩, ⟨((3703376845149 : Rat) / 2199023255552), ((3703376845151 : Rat) / 2199023255552)⟩, ⟨((1527067844115 : Rat) / 1099511627776), ((1527067844117 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G033082F03AtU_exact : edge q11EdgeS004G033082F03U q11EdgeS004G033082Y = q11EdgeS004G033082F03 := by
  refine q11Edge082_exact q11EdgeS004G033082F03U q11EdgeS004G033082Y q11EdgeS004G033082F03LogArgument q11EdgeS004G033082F03AtanArgument q11EdgeS004G033082F03LogValue q11EdgeS004G033082F03AtanValue q11EdgeS004G033082F03
    q11EdgeS004G033082F03LogArgument_exact q11EdgeS004G033082F03AtanArgument_exact q11EdgeS004G033082F03LogValue_exact q11EdgeS004G033082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082F03U = N3.frac (2172175836597274534581) (409946365931480845000) := rfl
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
  have hInt18 : (0 : Int) * 409946365931480845000 ≤ (2172175836597274534581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2172175836597274534581 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G033082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (81989273186296169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81989273186296168 rfl
  have hInt22 : (0 : Int) * 81989273186296169 ≤ (79923282557500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79923282557500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G033082F03LogValue.lo = N3.frac (3703376845149) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G033082F03LogValue.hi = N3.frac (3703376845151) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3703376845149 : Int) * (2199023255552 : Int) = (3703376845149 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082F03LogValue.lo) = N3.frac (3703376845149) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3703376845151 : Int) * (2199023255552 : Int) = (3703376845151 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082F03LogValue.hi) = N3.frac (3703376845151) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G033082F03AtanValue.lo = N3.frac (1527067844115) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G033082F03AtanValue.hi = N3.frac (1527067844117) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3703376845149 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1504353589597 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082F03LogValue.lo) - (1 : Rat)) = N3.frac (1504353589597) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (901481592212356508736227901440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2172175836597274534581 : Int) * (1504353589597 : Int) * (901481592212356508736227901440000 : Int) = (3267720517020976468163804858353857 : Int) * 409946365931480845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G033082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082F03LogValue.lo) - (1 : Rat))) = N3.frac (3267720517020976468163804858353857) (901481592212356508736227901440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (81989273186296169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2817129975663614089800712192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (79923282557500000 : Int) * (1527067844115 : Int) * (2817129975663614089800712192 : Int) = (3814008587177359641378515625 : Int) * 81989273186296169 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G033082Y * q11EdgeS004G033082F03AtanValue.lo) = N3.frac (3814008587177359641378515625) (2817129975663614089800712192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (901481592212356508736227901440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2817129975663614089800712192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (901481592212356508736227901440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((3267720517020976468163804858353857 : Int) * 2817129975663614089800712192 + (3814008587177359641378515625 : Int) * 901481592212356508736227901440000) * (901481592212356508736227901440000 : Int) = (4488203264917731553404929858353857 : Int) * 901481592212356508736227901440000 * 2817129975663614089800712192 := rfl
  have hBridge57 : ((q11EdgeS004G033082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082F03AtanValue.lo)) = N3.frac (4488203264917731553404929858353857) (901481592212356508736227901440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3703376845151 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1504353589599 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082F03LogValue.hi) - (1 : Rat)) = N3.frac (1504353589599) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (901481592212356508736227901440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2172175836597274534581 : Int) * (1504353589599 : Int) * (901481592212356508736227901440000 : Int) = (3267720517025320819836999407423019 : Int) * 409946365931480845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G033082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082F03LogValue.hi) - (1 : Rat))) = N3.frac (3267720517025320819836999407423019) (901481592212356508736227901440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (81989273186296169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2817129975663614089800712192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (79923282557500000 : Int) * (1527067844117 : Int) * (2817129975663614089800712192 : Int) = (3814008587182354846538359375 : Int) * 81989273186296169 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G033082Y * q11EdgeS004G033082F03AtanValue.hi) = N3.frac (3814008587182354846538359375) (2817129975663614089800712192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (901481592212356508736227901440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2817129975663614089800712192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (901481592212356508736227901440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((3267720517025320819836999407423019 : Int) * 2817129975663614089800712192 + (3814008587182354846538359375 : Int) * 901481592212356508736227901440000) * (901481592212356508736227901440000 : Int) = (4488203264923674370729274407423019 : Int) * 901481592212356508736227901440000 * 2817129975663614089800712192 := rfl
  have hBridge77 : ((q11EdgeS004G033082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082F03AtanValue.hi)) = N3.frac (4488203264923674370729274407423019) (901481592212356508736227901440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (901481592212356508736227901440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5474134713597 : Int) * 901481592212356508736227901440000 ≤ (4488203264917731553404929858353857 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 897032454401752154379677998252032 rfl
  have hInt80 : (4488203264917731553404929858353857 : Int) * 1099511627776 < ((5474134713597 : Int)+1) * 901481592212356508736227901440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4449137810604354356549903187967 rfl
  have hBridge81 : (rdn ((q11EdgeS004G033082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082F03AtanValue.lo))) = N3.frac (5474134713597) 1099511627776 := root129_rdn_cert (5474134713597 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (901481592212356508736227901440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5474134713606 : Int)-1) * 901481592212356508736227901440000 < (4488203264923674370729274407423019 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 219376466568388183796871010975743 rfl
  have hInt84 : (4488203264923674370729274407423019 : Int) * 1099511627776 ≤ (5474134713606 : Int) * 901481592212356508736227901440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 682105125643968324939356890464256 rfl
  have hBridge85 : (rup ((q11EdgeS004G033082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082F03AtanValue.hi))) = N3.frac (5474134713606) 1099511627776 := root129_rup_cert (5474134713606 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G033082F03.g.lo = N3.frac (5474134713597) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5474134713597 : Int) * 1099511627776 = (5474134713597 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G033082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082F03AtanValue.lo))) = q11EdgeS004G033082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G033082F03.g.hi = N3.frac (2737067356803) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5474134713606 : Int) * 549755813888 = (2737067356803 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G033082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082F03AtanValue.hi))) = q11EdgeS004G033082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G033082F03.l.lo = N3.frac (3703376845149) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3703376845149 : Int) * 2199023255552 = (3703376845149 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082F03LogValue.lo) = q11EdgeS004G033082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G033082F03.l.hi = N3.frac (3703376845151) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3703376845151 : Int) * 2199023255552 = (3703376845151 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082F03LogValue.hi) = q11EdgeS004G033082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G033082F03.a.lo = N3.frac (1527067844115) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1527067844115 : Int) * 1099511627776 = (1527067844115 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G033082F03AtanValue.lo = q11EdgeS004G033082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G033082F03.a.hi = N3.frac (1527067844117) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1527067844117 : Int) * 1099511627776 = (1527067844117 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G033082F03AtanValue.hi = q11EdgeS004G033082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G033082F03_exact : edge (q11EdgeS004G033082X + frequencyEdge 3) q11EdgeS004G033082Y = q11EdgeS004G033082F03 := by
  rw [q11EdgeS004G033082F03U_exact]
  exact q11EdgeS004G033082F03AtU_exact

end Li2Lean.P0.Q11Data
end
